#!/usr/bin/env python3
"""Build the Lean API index SQLite database from the extractor output.

The extractor writes JSONL/TSV files; this script is deliberately dependency-free
(standard library only) so the index can be rebuilt on a fresh machine.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import sqlite3
import sys
import time
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
DEFAULT_BUILD = ROOT / "docs" / "lean_index" / "build"
DEFAULT_DB = ROOT / "docs" / "lean_index" / "index.sqlite"

SOURCE_ROOTS: dict[str, Path] = {}


def toolchain_dir() -> Path:
    tc = (ROOT / "lean-toolchain").read_text().strip()
    # leanprover/lean4:v4.34.0-rc2 -> leanprover--lean4---v4.34.0-rc2
    name = tc.replace("/", "--").replace(":", "---")
    p = Path.home() / ".elan" / "toolchains" / name
    if p.is_dir():
        return p
    # Fallback: match the version suffix (handles extra elan naming quirks).
    version = tc.rsplit(":", 1)[-1]
    for candidate in (Path.home() / ".elan" / "toolchains").glob(f"*{version}*"):
        return candidate
    raise SystemExit(f"cannot locate Lean toolchain {tc!r} under ~/.elan/toolchains")


def source_roots() -> dict[str, Path]:
    tc = toolchain_dir()
    lean_src = tc / "src" / "lean"
    pkg = ROOT / ".lake" / "packages"
    return {
        "Init": lean_src / "Init",
        "Std": lean_src / "Std",
        "Lean": lean_src / "Lean",
        "Lake": lean_src / "lake" / "Lake",
        "Mathlib": pkg / "mathlib" / "Mathlib",
        "Batteries": pkg / "batteries" / "Batteries",
        "Aesop": pkg / "aesop" / "Aesop",
        "Qq": pkg / "Qq" / "Qq",
        "ProofWidgets": pkg / "proofwidgets" / "ProofWidgets",
        "Plausible": pkg / "plausible" / "Plausible",
        "LeanSearchClient": pkg / "LeanSearchClient" / "LeanSearchClient",
        "ImportGraph": pkg / "importGraph" / "ImportGraph",
        "SteinGate": ROOT / "lean" / "SteinGate",
    }


def discover_module_paths() -> dict[str, str]:
    """Map module name -> repo-relative or absolute source path."""
    paths: dict[str, str] = {}
    for root_name, root_dir in source_roots().items():
        if not root_dir.is_dir():
            continue
        # The root module (e.g. Mathlib, Init, Std) is the sibling `Root.lean`, not inside
        # the `Root/` directory.  SteinGate deliberately has no aggregator.
        root_file = root_dir.parent / (root_name + ".lean")
        if root_file.is_file():
            try:
                paths[root_name] = str(root_file.resolve().relative_to(ROOT))
            except ValueError:
                paths[root_name] = str(root_file.resolve())
        for p in root_dir.rglob("*.lean"):
            rel = p.relative_to(root_dir).with_suffix("")
            mod = root_name + "." + ".".join(rel.parts)
            try:
                paths[mod] = str(p.resolve().relative_to(ROOT))
            except ValueError:
                paths[mod] = str(p.resolve())
    return paths


def read_jsonl(path: Path):
    with path.open(encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if line:
                yield json.loads(line)


def load_modules(cur: sqlite3.Connection, build: Path, module_paths: dict[str, str]) -> dict[str, int]:
    name_to_id: dict[str, int] = {}
    rows = []
    for i, rec in enumerate(read_jsonl(build / "modules.jsonl"), start=1):
        name = rec["name"]
        if name in name_to_id:
            continue
        root = name.split(".", 1)[0]
        path = module_paths.get(name, "")
        line_count = 0
        if path:
            p = Path(path)
            if not p.is_absolute():
                p = ROOT / p
            try:
                with p.open(encoding="utf-8", errors="replace") as f:
                    line_count = sum(1 for _ in f)
            except OSError:
                line_count = 0
        name_to_id[name] = i
        rows.append((i, name, root, path, line_count, rec.get("doc") or "",
                     int(bool(rec.get("is_module", True))), len(set(rec.get("imports") or []))))
    cur.executemany(
        "INSERT INTO modules(id,name,root,path,line_count,doc,is_module,imports_count) "
        "VALUES (?,?,?,?,?,?,?,?)",
        rows,
    )
    # Deduplicate and resolve imports.
    seen = set()
    edges = []
    for rec in read_jsonl(build / "modules.jsonl"):
        src = name_to_id.get(rec["name"])
        if src is None:
            continue
        for dst_name in rec.get("imports") or []:
            dst = name_to_id.get(dst_name)
            if dst is None or (src, dst) in seen:
                continue
            seen.add((src, dst))
            edges.append((src, dst))
    cur.executemany("INSERT OR IGNORE INTO imports(src,dst) VALUES (?,?)", edges)
    return name_to_id


def load_declarations(
    cur: sqlite3.Connection,
    build: Path,
    name_to_module: dict[str, int],
    module_paths: dict[str, str],
) -> dict[str, int]:
    name_to_decl: dict[str, int] = {}
    batch = []
    fts_batch = []
    missing_module = 0

    def flush() -> None:
        nonlocal batch, fts_batch
        if batch:
            cur.executemany(
                "INSERT INTO decls(id,name,module_id,kind,signature,doc,file,line,col,end_line,end_col,"
                "is_simp,is_instance,is_deprecated,is_unsafe,is_partial,is_axiom,is_sorry) "
                "VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
                batch,
            )
            cur.executemany(
                "INSERT INTO decl_fts(rowid,name,signature,doc,module) VALUES (?,?,?,?,?)",
                fts_batch,
            )
            batch = []
            fts_batch = []
        cur.commit()

    for decl_id, rec in enumerate(read_jsonl(build / "declarations.jsonl"), start=1):
        module = rec["module"]
        module_id = name_to_module.get(module)
        if module_id is None:
            missing_module += 1
            continue
        name = rec["name"]
        if name in name_to_decl:
            continue
        name_to_decl[name] = decl_id
        batch.append((
            decl_id,
            name,
            module_id,
            rec.get("kind", ""),
            rec.get("signature", ""),
            rec.get("doc"),
            module_paths.get(module, ""),
            rec.get("line", 0),
            rec.get("col", 0),
            rec.get("end_line", 0),
            rec.get("end_col", 0),
            int(bool(rec.get("is_simp"))),
            int(bool(rec.get("is_instance"))),
            int(bool(rec.get("is_deprecated"))),
            int(bool(rec.get("is_unsafe"))),
            int(bool(rec.get("is_partial"))),
            int(bool(rec.get("is_axiom"))),
            int(bool(rec.get("is_sorry"))),
        ))
        fts_batch.append((
            decl_id,
            name,
            rec.get("signature", ""),
            rec.get("doc") or "",
            module,
        ))
        if len(batch) >= 10000:
            flush()
            print(f"  declarations: {decl_id}", flush=True)
    flush()
    if missing_module:
        print(f"  warning: {missing_module} declarations had an unknown module", flush=True)
    cur.execute(
        "UPDATE modules SET decl_count = (SELECT COUNT(*) FROM decls d WHERE d.module_id = modules.id)"
    )
    return name_to_decl


def load_edges(cur: sqlite3.Connection, build: Path, name_to_decl: dict[str, int]) -> None:
    for filename, table in (("type_uses.tsv", "uses_type"), ("value_uses.tsv", "uses_value")):
        path = build / filename
        if not path.exists():
            print(f"  warning: missing {path}", flush=True)
            continue
        batch = []
        kept = 0
        with path.open(encoding="utf-8", errors="replace") as f:
            for line in f:
                parts = line.rstrip("\n").split("\t", 1)
                if len(parts) != 2:
                    continue
                decl_id = name_to_decl.get(parts[0])
                if decl_id is None:
                    continue
                batch.append((decl_id, parts[1]))
                kept += 1
                if len(batch) >= 50000:
                    cur.executemany(f"INSERT OR IGNORE INTO {table}(decl_id,const_name) VALUES (?,?)", batch)
                    batch = []
                    if kept % 2000000 == 0:
                        cur.commit()
                        print(f"  {table}: {kept} edges", flush=True)
        if batch:
            cur.executemany(f"INSERT OR IGNORE INTO {table}(decl_id,const_name) VALUES (?,?)", batch)
        cur.commit()
        print(f"  {table}: {kept} edges", flush=True)


def load_tactics(cur: sqlite3.Connection, build: Path, name_to_module: dict[str, int]) -> None:
    path = build / "tactics.jsonl"
    if not path.exists():
        return
    rows = []
    for rec in read_jsonl(path):
        rows.append((
            rec.get("name", ""),
            rec.get("user_name", ""),
            rec.get("module", ""),
            rec.get("doc", ""),
            json.dumps(rec.get("tags") or [], ensure_ascii=False),
            json.dumps(rec.get("extension_docs") or [], ensure_ascii=False),
        ))
    cur.executemany(
        "INSERT INTO tactics(name,user_name,module,doc,tags,extension_docs) VALUES (?,?,?,?,?,?)",
        rows,
    )


def load_audit(cur: sqlite3.Connection, build: Path) -> None:
    path = build / "audit.txt"
    if not path.exists():
        return
    text = path.read_text(encoding="utf-8", errors="replace")
    # `#print axioms` wraps long lists over multiple lines.
    pat = re.compile(r"'([^']+)' depends on axioms:\s*\[(.*?)\]", re.S)
    rows = []
    for name, axioms in pat.findall(text):
        axioms = re.sub(r"\s+", " ", axioms).strip()
        ok = "sorryAx" not in axioms and axioms == "propext, Classical.choice, Quot.sound"
        rows.append((name, axioms, int(ok)))
    if rows:
        cur.executemany("INSERT OR REPLACE INTO audit(decl_name,axioms,ok) VALUES (?,?,?)", rows)
        print(f"  audit: {len(rows)} declarations", flush=True)


def load_papers(cur: sqlite3.Connection) -> None:
    path = ROOT / "lean" / "formalization.yaml"
    if not path.exists():
        return
    try:
        import yaml  # type: ignore
        data = yaml.safe_load(path.read_text())
    except Exception as exc:  # pragma: no cover - PyYAML is optional
        print(f"  warning: could not parse formalization.yaml: {exc}", flush=True)
        return
    if not isinstance(data, dict):
        return
    papers = []
    for number, src in enumerate(data.get("sources") or [], start=1):
        if not isinstance(src, dict):
            continue
        source_id = str(src.get("id") or "")
        m = re.search(r"/(\d{2})_[^/]+/", "/" + source_id + "/")
        if m:
            number = int(m.group(1))
        papers.append((number, str(src.get("title") or ""), source_id, str(src.get("note") or "")))
    cur.executemany("INSERT OR REPLACE INTO papers(number,title,source_id,note) VALUES (?,?,?,?)", papers)
    results = []
    for item in (data.get("status") or {}).get("main_results") or []:
        if not isinstance(item, dict) or not item.get("declaration"):
            continue
        name = str(item["declaration"])
        # The YAML lists main results in paper order; use the matching paper number by position.
        number = None
        for n, src in enumerate(data.get("sources") or [], start=1):
            sid = str((src or {}).get("id") or "")
            mm = re.search(r"/(\d{2})_[^/]+/", "/" + sid + "/")
            if mm and n == len(results) + 1:
                number = int(mm.group(1))
                break
        if number is None:
            number = len(results) + 1
        results.append((name, number, str(item.get("file") or ""), int(item.get("sorry_count") or 0)))
    if results:
        cur.executemany(
            "INSERT OR REPLACE INTO paper_results(decl_name,paper_number,file,sorry_count) VALUES (?,?,?,?)",
            results,
        )


def load_obligations(cur: sqlite3.Connection) -> None:
    path = ROOT / "OPEN_OBLIGATIONS.md"
    if not path.exists():
        return
    rows = []
    pat = re.compile(r"^\|\s*(.*?)\s*\|\s*(.*?)\s*\|\s*(.*?)\s*\|\s*(.*?)\s*\|\s*$")
    for line in path.read_text(encoding="utf-8", errors="replace").splitlines():
        if not line.startswith("|"):
            continue
        m = pat.match(line)
        if not m:
            continue
        thread, status, remains, where = m.groups()
        if not thread or thread.lower() == "thread" or set(thread) <= set("-: "):
            continue
        rows.append((thread, status, remains, where))
    if rows:
        cur.executemany(
            "INSERT INTO obligations(thread,status,remains,where_) VALUES (?,?,?,?)",
            rows,
        )


def write_manifest(db: sqlite3.Connection, out: Path) -> dict:
    toolchain = (ROOT / "lean-toolchain").read_text().strip()
    manifest_path = ROOT / "lake-manifest.json"
    manifest_sha = hashlib.sha256(manifest_path.read_bytes()).hexdigest() if manifest_path.exists() else ""
    try:
        raw = json.loads(manifest_path.read_text()) if manifest_path.exists() else []
        packages = raw.get("packages", []) if isinstance(raw, dict) else raw
    except Exception:
        packages = []
    revisions = {p.get("name", ""): p.get("rev", "") for p in packages if isinstance(p, dict)}
    counts = {}
    for table in ("decls", "modules", "imports", "uses_type", "uses_value", "tactics", "audit"):
        counts[table] = db.execute(f"SELECT COUNT(*) FROM {table}").fetchone()[0]
    counts["papers"] = db.execute("SELECT COUNT(*) FROM papers").fetchone()[0]
    counts["obligations"] = db.execute("SELECT COUNT(*) FROM obligations").fetchone()[0]
    manifest = {
        "schema": 1,
        "generated_at": datetime.now(timezone.utc).isoformat(),
        "lean_toolchain": toolchain,
        "lake_manifest_sha256": manifest_sha,
        "packages": revisions,
        "counts": counts,
    }
    out.write_text(json.dumps(manifest, indent=2, ensure_ascii=False) + "\n")
    return manifest


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--build-dir", type=Path, default=DEFAULT_BUILD)
    ap.add_argument("--db", type=Path, default=DEFAULT_DB)
    ap.add_argument("--manifest", type=Path, default=ROOT / "docs" / "lean_index" / "manifest.json")
    ap.add_argument("--keep-old", action="store_true")
    args = ap.parse_args()

    build = args.build_dir.resolve()
    db_path = args.db.resolve()
    db_path.parent.mkdir(parents=True, exist_ok=True)
    if db_path.exists():
        if args.keep_old:
            shutil.copy2(db_path, db_path.with_suffix(".sqlite.bak"))
        db_path.unlink()

    print(f"building {db_path}", flush=True)
    t0 = time.time()
    module_paths = discover_module_paths()
    print(f"source paths: {len(module_paths)} modules", flush=True)

    db = sqlite3.connect(db_path)
    db.executescript(
        """
        PRAGMA journal_mode=OFF;
        PRAGMA synchronous=OFF;
        PRAGMA temp_store=MEMORY;
        PRAGMA foreign_keys=OFF;
        CREATE TABLE meta(key TEXT PRIMARY KEY, value TEXT);
        CREATE TABLE modules(
          id INTEGER PRIMARY KEY,
          name TEXT UNIQUE NOT NULL,
          root TEXT NOT NULL,
          path TEXT,
          line_count INTEGER DEFAULT 0,
          doc TEXT DEFAULT '',
          is_module INTEGER DEFAULT 1,
          imports_count INTEGER DEFAULT 0,
          decl_count INTEGER DEFAULT 0
        );
        CREATE TABLE imports(
          src INTEGER NOT NULL,
          dst INTEGER NOT NULL,
          PRIMARY KEY(src,dst)
        ) WITHOUT ROWID;
        CREATE TABLE decls(
          id INTEGER PRIMARY KEY,
          name TEXT UNIQUE NOT NULL,
          module_id INTEGER NOT NULL,
          kind TEXT NOT NULL,
          signature TEXT NOT NULL,
          doc TEXT,
          file TEXT,
          line INTEGER DEFAULT 0,
          col INTEGER DEFAULT 0,
          end_line INTEGER DEFAULT 0,
          end_col INTEGER DEFAULT 0,
          is_simp INTEGER DEFAULT 0,
          is_instance INTEGER DEFAULT 0,
          is_deprecated INTEGER DEFAULT 0,
          is_unsafe INTEGER DEFAULT 0,
          is_partial INTEGER DEFAULT 0,
          is_axiom INTEGER DEFAULT 0,
          is_sorry INTEGER DEFAULT 0
        );
        CREATE TABLE uses_type(decl_id INTEGER NOT NULL, const_name TEXT NOT NULL,
          PRIMARY KEY(decl_id,const_name)) WITHOUT ROWID;
        CREATE TABLE uses_value(decl_id INTEGER NOT NULL, const_name TEXT NOT NULL,
          PRIMARY KEY(decl_id,const_name)) WITHOUT ROWID;
        CREATE TABLE tactics(
          id INTEGER PRIMARY KEY,
          name TEXT,
          user_name TEXT,
          module TEXT,
          doc TEXT,
          tags TEXT,
          extension_docs TEXT
        );
        CREATE TABLE audit(decl_name TEXT PRIMARY KEY, axioms TEXT, ok INTEGER);
        CREATE TABLE papers(number INTEGER PRIMARY KEY, title TEXT, source_id TEXT, note TEXT);
        CREATE TABLE paper_results(decl_name TEXT, paper_number INTEGER, file TEXT, sorry_count INTEGER,
          PRIMARY KEY(decl_name,paper_number));
        CREATE TABLE obligations(thread TEXT, status TEXT, remains TEXT, where_ TEXT);
        CREATE VIRTUAL TABLE decl_fts USING fts5(
          name, signature, doc, module,
          tokenize='unicode61 remove_diacritics 0'
        );
        """
    )

    name_to_module = load_modules(db, build, module_paths)
    print(f"modules: {len(name_to_module)}", flush=True)
    name_to_decl = load_declarations(db, build, name_to_module, module_paths)
    print(f"declarations: {len(name_to_decl)}", flush=True)
    load_edges(db, build, name_to_decl)
    load_tactics(db, build, name_to_module)
    load_audit(db, build)
    load_papers(db)
    load_obligations(db)

    print("creating indexes", flush=True)
    db.executescript(
        """
        CREATE INDEX decls_module ON decls(module_id);
        CREATE INDEX decls_kind ON decls(kind);
        CREATE INDEX decls_name ON decls(name);
        CREATE INDEX uses_type_const ON uses_type(const_name);
        CREATE INDEX uses_type_decl ON uses_type(decl_id);
        CREATE INDEX uses_value_const ON uses_value(const_name);
        CREATE INDEX uses_value_decl ON uses_value(decl_id);
        CREATE INDEX modules_root ON modules(root);
        CREATE INDEX imports_dst ON imports(dst);
        UPDATE modules SET imports_count = (
          SELECT COUNT(*) FROM imports i WHERE i.src = modules.id
        );
        """
    )
    manifest = write_manifest(db, args.manifest.resolve())
    db.executemany("INSERT OR REPLACE INTO meta(key,value) VALUES (?,?)",
                   [(k, json.dumps(v, ensure_ascii=False)) for k, v in manifest.items()])
    db.commit()
    db.execute("ANALYZE")
    db.commit()
    db.close()
    print(f"done in {time.time()-t0:.1f}s -> {db_path}", flush=True)
    print(json.dumps(manifest["counts"], indent=2), flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
