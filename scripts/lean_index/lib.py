"""Shared query and formatting helpers for the Lean API index.

The database is read-only at query time.  Everything here uses the Python standard library.
"""
from __future__ import annotations

import hashlib
import json
import os
import re
import sqlite3
import textwrap
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Iterable, Optional

ROOT = Path(__file__).resolve().parents[2]
DEFAULT_DB = ROOT / "docs" / "lean_index" / "index.sqlite"
DEFAULT_MANIFEST = ROOT / "docs" / "lean_index" / "manifest.json"

KIND_ORDER = {
    "theorem": 0,
    "lemma": 1,
    "def": 2,
    "abbrev": 3,
    "instance": 4,
    "inductive": 5,
    "structure": 6,
    "class": 7,
    "constructor": 8,
    "recursor": 9,
    "axiom": 10,
    "opaque": 11,
    "quot": 12,
}

DECL_COLUMNS = (
    "d.id,d.name,d.kind,d.signature,d.doc,d.file,d.line,d.col,d.end_line,d.end_col,"
    "d.is_simp,d.is_instance,d.is_deprecated,d.is_unsafe,d.is_partial,d.is_axiom,d.is_sorry,"
    "m.name AS module"
)


def connect(db: Path | str = DEFAULT_DB, readonly: bool = True) -> sqlite3.Connection:
    db = Path(db)
    if not db.exists():
        raise SystemExit(f"index database not found: {db}\nRun scripts/lean_index/build.sh first.")
    if readonly:
        conn = sqlite3.connect(f"file:{db}?mode=ro", uri=True)
    else:
        conn = sqlite3.connect(db)
    conn.row_factory = sqlite3.Row
    return conn


def rows(conn: sqlite3.Connection, sql: str, params: Iterable[Any] = ()) -> list[dict[str, Any]]:
    return [dict(r) for r in conn.execute(sql, tuple(params)).fetchall()]


def one(conn: sqlite3.Connection, sql: str, params: Iterable[Any] = ()) -> Optional[dict[str, Any]]:
    r = conn.execute(sql, tuple(params)).fetchone()
    return dict(r) if r else None


def escape_like(s: str) -> str:
    return s.replace("\\", "\\\\").replace("%", "\\%").replace("_", "\\_")


def module_filter(module: str) -> tuple[str, list[Any]]:
    return "(m.name = ? OR m.name LIKE ?)", [module, module + ".%"]


def kind_priority_sql(alias: str = "d") -> str:
    whens = " ".join(f"WHEN '{k}' THEN {v}" for k, v in KIND_ORDER.items())
    return f"CASE {alias}.kind {whens} ELSE 99 END"


def resolve_const(conn: sqlite3.Connection, name: str) -> tuple[Optional[str], list[str]]:
    """Resolve a possibly-unqualified constant name.

    Returns (resolved, candidates).  If several suffix matches exist, resolved is None and
    the candidates are returned for the caller to display.
    """
    if one(conn, "SELECT 1 FROM decls WHERE name = ? LIMIT 1", (name,)):
        return name, []
    candidates = [r["name"] for r in conn.execute(
        "SELECT DISTINCT name FROM decls WHERE name LIKE ? ESCAPE '\\' ORDER BY length(name), name LIMIT 20",
        ("%." + escape_like(name),),
    )]
    if len(candidates) == 1:
        return candidates[0], []
    if not candidates:
        if one(conn, "SELECT 1 FROM uses_type WHERE const_name = ? LIMIT 1", (name,)):
            return name, []
        candidates = [r["const_name"] for r in conn.execute(
            "SELECT DISTINCT const_name FROM uses_type WHERE const_name LIKE ? ESCAPE '\\' "
            "ORDER BY length(const_name), const_name LIMIT 20",
            ("%." + escape_like(name),),
        )]
    if len(candidates) == 1:
        return candidates[0], []
    if candidates:
        return None, candidates
    return name, []


def resolve_decl(conn: sqlite3.Connection, name: str) -> tuple[Optional[str], list[str]]:
    if one(conn, "SELECT 1 FROM decls WHERE name = ? LIMIT 1", (name,)):
        return name, []
    candidates = [r["name"] for r in conn.execute(
        "SELECT name FROM decls WHERE name LIKE ? ESCAPE '\\' ORDER BY length(name), name LIMIT 20",
        ("%." + escape_like(name),),
    )]
    if len(candidates) == 1:
        return candidates[0], []
    return (None, candidates)


def search_decls(
    conn: sqlite3.Connection,
    query: str,
    *,
    kind: Optional[str] = None,
    module: Optional[str] = None,
    limit: int = 20,
    mode: str = "auto",
    regex: bool = False,
    search_type: bool = False,
    simp: bool = False,
    instance: bool = False,
    axiom: bool = False,
    sorry: bool = False,
) -> list[dict[str, Any]]:
    base = f"SELECT {DECL_COLUMNS} FROM decls d JOIN modules m ON m.id = d.module_id"
    where: list[str] = []
    params: list[Any] = []
    if kind:
        where.append("d.kind = ?")
        params.append(kind)
    if module:
        f, p = module_filter(module)
        where.append(f)
        params.extend(p)
    if simp:
        where.append("d.is_simp = 1")
    if instance:
        where.append("d.is_instance = 1")
    if axiom:
        where.append("d.is_axiom = 1")
    if sorry:
        where.append("d.is_sorry = 1")

    def run(extra: str, extra_params: list[Any], order: str) -> list[dict[str, Any]]:
        w = " AND ".join(where + ([extra] if extra else []))
        sql = base + (" WHERE " + w if w else "") + " ORDER BY " + order + " LIMIT ?"
        return rows(conn, sql, params + extra_params + [limit])

    q = query.strip()
    if not q:
        return run("", [], f"{kind_priority_sql()}, length(d.name), d.name")

    if regex:
        conn.create_function("regexp", 2, lambda pat, val: bool(re.search(pat, val or "")))
        where.append("d.name REGEXP ?")
        params.append(q)
        sql = base + (" WHERE " + " AND ".join(where) if where else "")
        sql += f" ORDER BY {kind_priority_sql()}, length(d.name), d.name LIMIT ?"
        return rows(conn, sql, params + [limit])

    if mode in ("auto", "name"):
        exact = run("d.name = ?", [q], f"{kind_priority_sql()}, length(d.name), d.name")
        if exact:
            return exact
        pref = run("d.name LIKE ? ESCAPE '\\'", [escape_like(q) + "%"],
                   f"{kind_priority_sql()}, length(d.name), d.name")
        if pref:
            return pref
        if mode == "name":
            sub = run("d.name LIKE ? ESCAPE '\\'", ["%" + escape_like(q) + "%"],
                      f"{kind_priority_sql()}, length(d.name), d.name")
            return sub

    if search_type or mode == "type":
        return run("d.signature LIKE ? ESCAPE '\\'", ["%" + escape_like(q) + "%"],
                   f"{kind_priority_sql()}, length(d.name), d.name")

    tokens = re.findall(r"[A-Za-z0-9_]+", q)
    if not tokens:
        return []
    fts = " AND ".join('"' + t.replace('"', '""') + '"' for t in tokens)
    sql = (
        "SELECT " + DECL_COLUMNS + ", bm25(decl_fts) AS rank "
        "FROM decl_fts JOIN decls d ON d.id = decl_fts.rowid "
        "JOIN modules m ON m.id = d.module_id "
        "WHERE decl_fts MATCH ?"
    )
    p2 = [fts]
    for clause, value in (("d.kind = ?", kind),):
        if value:
            sql += " AND " + clause
            p2.append(value)
    if module:
        f, p = module_filter(module)
        sql += " AND " + f
        p2.extend(p)
    if simp:
        sql += " AND d.is_simp = 1"
    if instance:
        sql += " AND d.is_instance = 1"
    if axiom:
        sql += " AND d.is_axiom = 1"
    if sorry:
        sql += " AND d.is_sorry = 1"
    sql += " ORDER BY rank, length(d.name), d.name LIMIT ?"
    p2.append(limit)
    try:
        return rows(conn, sql, p2)
    except sqlite3.OperationalError:
        return []


def search_modules(conn: sqlite3.Connection, query: str, limit: int = 20) -> list[dict[str, Any]]:
    q = query.strip()
    if not q:
        return []
    pat = "%" + escape_like(q) + "%"
    pref = escape_like(q) + "%"
    sql = (
        "SELECT name,root,decl_count,substr(doc,1,400) AS doc FROM modules "
        "WHERE name LIKE ? ESCAPE '\\' OR doc LIKE ? ESCAPE '\\' "
        "ORDER BY CASE WHEN name = ? THEN 0 WHEN name LIKE ? ESCAPE '\\' THEN 1 ELSE 2 END, "
        "length(name), name LIMIT ?"
    )
    return rows(conn, sql, (pat, pat, q, pref, limit))


def about(
    conn: sqlite3.Connection,
    const: str,
    *,
    kind: Optional[str] = None,
    module: Optional[str] = None,
    limit: int = 30,
) -> tuple[Optional[str], list[str], list[dict[str, Any]]]:
    resolved, candidates = resolve_const(conn, const)
    if resolved is None:
        return None, candidates, []
    sql = (
        "SELECT " + DECL_COLUMNS + " FROM uses_type u "
        "JOIN decls d ON d.id = u.decl_id JOIN modules m ON m.id = d.module_id "
        "WHERE u.const_name = ?"
    )
    params: list[Any] = [resolved]
    if kind:
        sql += " AND d.kind = ?"
        params.append(kind)
    if module:
        f, p = module_filter(module)
        sql += " AND " + f
        params.extend(p)
    sql += f" ORDER BY {kind_priority_sql()}, length(d.name), d.name LIMIT ?"
    params.append(limit)
    return resolved, [], rows(conn, sql, params)


def uses(
    conn: sqlite3.Connection,
    decl: str,
    *,
    kind: Optional[str] = None,
    module: Optional[str] = None,
    limit: int = 100,
) -> tuple[Optional[str], list[str], list[dict[str, Any]]]:
    resolved, candidates = resolve_decl(conn, decl)
    if resolved is None:
        return None, candidates, []
    row = one(conn, "SELECT id FROM decls WHERE name = ?", (resolved,))
    if not row:
        return resolved, [], []
    sql = (
        "SELECT DISTINCT " + DECL_COLUMNS + " FROM ("
        " SELECT const_name FROM uses_type WHERE decl_id = ?"
        " UNION SELECT const_name FROM uses_value WHERE decl_id = ?"
        ") u JOIN decls d ON d.name = u.const_name JOIN modules m ON m.id = d.module_id"
    )
    params: list[Any] = [row["id"], row["id"]]
    if kind:
        sql += " WHERE d.kind = ?"
        params.append(kind)
    if module:
        # This branch applies to the joined module alias.
        sql += (" WHERE " if not kind else " AND ") + "(m.name = ? OR m.name LIKE ?)"
        params.extend([module, module + ".%"])
    sql += (" ORDER BY CASE WHEN m.name LIKE 'SteinGate.%' THEN 0 "
            "WHEN m.name LIKE 'Mathlib.%' THEN 1 ELSE 2 END, "
            f"{kind_priority_sql()}, length(d.name), d.name LIMIT ?")
    params.append(limit)
    return resolved, [], rows(conn, sql, params)


def used_by(
    conn: sqlite3.Connection,
    const: str,
    *,
    kind: Optional[str] = None,
    module: Optional[str] = None,
    limit: int = 100,
) -> tuple[Optional[str], list[str], list[dict[str, Any]]]:
    resolved, candidates = resolve_const(conn, const)
    if resolved is None:
        return None, candidates, []
    sql = (
        "SELECT DISTINCT " + DECL_COLUMNS + " FROM ("
        " SELECT decl_id FROM uses_type WHERE const_name = ?"
        " UNION SELECT decl_id FROM uses_value WHERE const_name = ?"
        ") u JOIN decls d ON d.id = u.decl_id JOIN modules m ON m.id = d.module_id"
    )
    params: list[Any] = [resolved, resolved]
    if kind:
        sql += " WHERE d.kind = ?"
        params.append(kind)
    if module:
        sql += (" WHERE " if not kind else " AND ") + "(m.name = ? OR m.name LIKE ?)"
        params.extend([module, module + ".%"])
    sql += (" ORDER BY CASE WHEN m.name LIKE 'SteinGate.%' THEN 0 "
            "WHEN m.name LIKE 'Mathlib.%' THEN 1 ELSE 2 END, "
            f"{kind_priority_sql()}, length(d.name), d.name LIMIT ?")
    params.append(limit)
    return resolved, [], rows(conn, sql, params)


def get_decl(conn: sqlite3.Connection, name: str) -> Optional[dict[str, Any]]:
    return one(conn, f"SELECT {DECL_COLUMNS} FROM decls d JOIN modules m ON m.id = d.module_id WHERE d.name = ?", (name,))


def source_snippet(row: dict[str, Any], context: int = 1) -> str:
    file = row.get("file") or ""
    line = int(row.get("line") or 0)
    end = int(row.get("end_line") or 0)
    if not file or line <= 0:
        return ""
    p = Path(file)
    if not p.is_absolute():
        p = ROOT / p
    try:
        lines = p.read_text(encoding="utf-8", errors="replace").splitlines()
    except OSError:
        return ""
    start = max(1, line - context)
    stop = min(len(lines), (end if end >= line else line) + context)
    return "\n".join(f"{i:>6}  {lines[i-1]}" for i in range(start, stop + 1))


def show(conn: sqlite3.Connection, name: str) -> tuple[Optional[str], list[str], Optional[dict[str, Any]]]:
    resolved, candidates = resolve_decl(conn, name)
    if resolved is None:
        return None, candidates, None
    row = get_decl(conn, resolved)
    if row is None:
        return resolved, [], None
    row["uses_count"] = conn.execute(
        "SELECT COUNT(*) FROM (SELECT const_name FROM uses_type WHERE decl_id = ? "
        "UNION SELECT const_name FROM uses_value WHERE decl_id = ?)",
        (row["id"], row["id"]),
    ).fetchone()[0]
    row["used_by_count"] = conn.execute(
        "SELECT COUNT(*) FROM (SELECT decl_id FROM uses_type WHERE const_name = ? "
        "UNION SELECT decl_id FROM uses_value WHERE const_name = ?)",
        (resolved, resolved),
    ).fetchone()[0]
    row["audit"] = one(conn, "SELECT * FROM audit WHERE decl_name = ?", (resolved,))
    row["papers"] = rows(conn, "SELECT * FROM paper_results WHERE decl_name = ?", (resolved,))
    row["source"] = source_snippet(row)
    return resolved, [], row


def module_info(conn: sqlite3.Connection, name: str, *, limit: int = 2000) -> Optional[dict[str, Any]]:
    m = one(conn, "SELECT * FROM modules WHERE name = ?", (name,))
    if m is None:
        return None
    m["imports"] = [r["name"] for r in conn.execute(
        "SELECT m2.name FROM imports i JOIN modules m2 ON m2.id = i.dst "
        "WHERE i.src = ? ORDER BY m2.name LIMIT ?", (m["id"], limit))]
    m["imported_by"] = [r["name"] for r in conn.execute(
        "SELECT m2.name FROM imports i JOIN modules m2 ON m2.id = i.src "
        "WHERE i.dst = ? ORDER BY m2.name LIMIT ?", (m["id"], limit))]
    m["decls"] = rows(conn, f"SELECT {DECL_COLUMNS} FROM decls d JOIN modules m ON m.id = d.module_id "
                            "WHERE d.module_id = ? ORDER BY d.line, d.name LIMIT ?", (m["id"], limit))
    return m


def import_path(conn: sqlite3.Connection, src: str, dst: str, max_depth: int = 12) -> Optional[list[str]]:
    ids = {r["name"]: r["id"] for r in conn.execute("SELECT id,name FROM modules")}
    if src not in ids or dst not in ids:
        return None
    adj: dict[int, list[int]] = {}
    for r in conn.execute("SELECT src,dst FROM imports"):
        adj.setdefault(r["src"], []).append(r["dst"])
    target = ids[dst]
    start = ids[src]
    if start == target:
        return [src]
    prev: dict[int, int] = {start: -1}
    queue = [start]
    for node in queue:
        if len(queue) > 500000:
            break
        for nxt in adj.get(node, []):
            if nxt in prev:
                continue
            prev[nxt] = node
            if nxt == target:
                path = [nxt]
                while path[-1] != start:
                    path.append(prev[path[-1]])
                names = {v: k for k, v in ids.items()}
                return [names[x] for x in reversed(path)]
            queue.append(nxt)
        if len(queue) > max_depth * 100000:
            break
    return None


def impact(conn: sqlite3.Connection, module: str, *, limit: int = 200) -> list[str]:
    ids = {r["name"]: r["id"] for r in conn.execute("SELECT id,name FROM modules")}
    if module not in ids:
        return []
    rev: dict[int, list[int]] = {}
    for r in conn.execute("SELECT src,dst FROM imports"):
        rev.setdefault(r["dst"], []).append(r["src"])
    seen = {ids[module]}
    queue = [ids[module]]
    for node in queue:
        for nxt in rev.get(node, []):
            if nxt not in seen:
                seen.add(nxt)
                queue.append(nxt)
    names = {v: k for k, v in ids.items()}
    return sorted(names[i] for i in seen if i != ids[module])[:limit]


def status(conn: sqlite3.Connection, manifest_path: Path = DEFAULT_MANIFEST) -> dict[str, Any]:
    current_tc = (ROOT / "lean-toolchain").read_text().strip()
    manifest_file = ROOT / "lake-manifest.json"
    current_sha = hashlib.sha256(manifest_file.read_bytes()).hexdigest() if manifest_file.exists() else ""
    out: dict[str, Any] = {"db": str(conn.execute("PRAGMA database_list").fetchone()[2]),
                           "lean_toolchain": current_tc, "lake_manifest_sha256": current_sha}
    newest_source = 0.0
    for p in (ROOT / "lean" / "SteinGate").rglob("*.lean"):
        try:
            newest_source = max(newest_source, p.stat().st_mtime)
        except OSError:
            pass
    out["newest_stein_source"] = (
        datetime.fromtimestamp(newest_source, tz=timezone.utc).isoformat() if newest_source else None
    )
    if manifest_path.exists():
        try:
            m = json.loads(manifest_path.read_text())
            out["manifest"] = m
            out["stale_toolchain"] = m.get("lean_toolchain") != current_tc
            out["stale_manifest"] = m.get("lake_manifest_sha256") != current_sha
            built = m.get("generated_at")
            if built:
                try:
                    built_ts = datetime.fromisoformat(built).timestamp()
                    out["stale_sources"] = newest_source > built_ts + 1
                except ValueError:
                    out["stale_sources"] = None
            else:
                out["stale_sources"] = None
        except Exception as exc:
            out["manifest_error"] = str(exc)
    else:
        out["manifest_error"] = f"missing {manifest_path}"
    return out


def doc_first_line(doc: Optional[str], width: int = 160) -> str:
    if not doc:
        return ""
    text = re.sub(r"\s+", " ", doc.strip())
    return textwrap.shorten(text, width=width, placeholder="…")


def format_decl_text(row: dict[str, Any], *, width: int = 120, show_doc: bool = True) -> str:
    sig = re.sub(r"\s+", " ", (row.get("signature") or "").strip())
    if len(sig) > width * 3:
        sig = sig[: width * 3 - 1] + "…"
    loc = f"{row.get('file') or '?'}:{row.get('line') or 0}"
    out = [f"{row['name']}  [{row.get('kind','?')}]",
           f"  {row.get('module','?')}  {loc}"]
    if sig:
        out.append(textwrap.fill(sig, width=width, initial_indent="  ", subsequent_indent="    "))
    if show_doc:
        d = doc_first_line(row.get("doc"))
        if d:
            out.append(f"  — {d}")
    return "\n".join(out)


def format_decl_markdown(row: dict[str, Any], *, width: int = 120) -> str:
    sig = re.sub(r"\s+", " ", (row.get("signature") or "").strip())
    out = [f"- **`{row['name']}`** — `{row.get('kind','?')}`, `{row.get('module','?')}`"]
    if sig:
        out.append(f"  ```lean\n  {sig}\n  ```")
    d = doc_first_line(row.get("doc"), width=width)
    if d:
        out.append(f"  {d}")
    return "\n".join(out)


def format_show(row: dict[str, Any], *, width: int = 120) -> str:
    out = [f"{row['name']}", f"{'=' * min(len(row['name']), 80)}",
           f"kind      {row.get('kind','?')}",
           f"module    {row.get('module','?')}",
           f"source    {row.get('file') or '?'}:{row.get('line') or 0}:{row.get('col') or 0}",
           f"flags     simp={bool(row.get('is_simp'))} instance={bool(row.get('is_instance'))} "
           f"axiom={bool(row.get('is_axiom'))} sorry={bool(row.get('is_sorry'))} "
           f"deprecated={bool(row.get('is_deprecated'))}",
           f"uses      {row.get('uses_count', 0)} declarations",
           f"used by   {row.get('used_by_count', 0)} declarations"]
    if row.get("audit"):
        out.append(f"audit     {row['audit']['axioms']}  ({'ok' if row['audit']['ok'] else 'CHECK'})")
    if row.get("papers"):
        out.append("papers    " + ", ".join(str(p["paper_number"]) for p in row["papers"]))
    out += ["", "signature", "---------", textwrap.fill(
        re.sub(r"\s+", " ", (row.get("signature") or "").strip()), width=width,
        initial_indent="", subsequent_indent="")]
    if row.get("doc"):
        out += ["", "docstring", "---------", row["doc"].strip()]
    if row.get("source"):
        out += ["", "source", "------", row["source"]]
    return "\n".join(out)
