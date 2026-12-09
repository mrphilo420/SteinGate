#!/usr/bin/env python3
"""Query the Lean 4.34 API index.

Examples:
  query.py find Nat.add_comm
  query.py find --regex 'Tendsto.*atTop' --kind theorem --limit 10
  query.py about ENNReal.ofReal
  query.py show SteinGate.massart_theorem1_all_eps
  query.py uses SteinGate.abs_cov_le_rio_quantile_full
  query.py used-by Mathlib.MeasureTheory.Measure.mono
  query.py module Mathlib.MeasureTheory.Measure.MeasureSpace
  query.py path SteinGate.CvM.GeneralDCvMTest Mathlib.MeasureTheory.Measure.MeasureSpace
"""
from __future__ import annotations

import argparse
import json
import sqlite3
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import lib  # noqa: E402


def emit(obj, as_json: bool = False) -> None:
    if as_json:
        print(json.dumps(obj, indent=2, ensure_ascii=False))
    else:
        print(obj)


def emit_decls(rows: list[dict], args) -> None:
    if args.json:
        print(json.dumps(rows, indent=2, ensure_ascii=False))
    elif args.markdown:
        print("\n".join(lib.format_decl_markdown(r, width=args.width) for r in rows))
    else:
        if not rows:
            print("no matches")
            return
        for r in rows:
            print(lib.format_decl_text(r, width=args.width))
            print()


def main() -> int:
    p = argparse.ArgumentParser(description="Query the Lean 4.34 API index.")
    p.add_argument("--db", default=str(lib.DEFAULT_DB), help="index.sqlite path")
    common = argparse.ArgumentParser(add_help=False)
    common.add_argument("--db", default=argparse.SUPPRESS, help="index.sqlite path")
    common.add_argument("--json", action="store_true", help="machine-readable output")
    common.add_argument("--markdown", action="store_true", help="Markdown output")
    common.add_argument("--width", type=int, default=120, help="text wrap width")
    sub = p.add_subparsers(dest="cmd", required=True)

    q = sub.add_parser("status", parents=[common], help="show index freshness")
    q.add_argument("--manifest", default=str(lib.DEFAULT_MANIFEST))

    f = sub.add_parser("find", parents=[common], help="search declarations by name")
    f.add_argument("query", nargs="?", default="")
    f.add_argument("--regex", action="store_true")
    f.add_argument("--type", action="store_true", dest="search_type",
                   help="search the pretty-printed statement (substring)")
    f.add_argument("--kind")
    f.add_argument("--module")
    f.add_argument("--simp", action="store_true")
    f.add_argument("--instance", action="store_true")
    f.add_argument("--axiom", action="store_true")
    f.add_argument("--sorry", action="store_true")
    f.add_argument("--limit", type=int, default=20)

    a = sub.add_parser("about", parents=[common], help="declarations whose statement mentions a constant")
    a.add_argument("const")
    a.add_argument("--kind")
    a.add_argument("--module")
    a.add_argument("--limit", type=int, default=30)

    u = sub.add_parser("uses", parents=[common], help="constants used by a declaration")
    u.add_argument("decl")
    u.add_argument("--kind")
    u.add_argument("--module")
    u.add_argument("--limit", type=int, default=100)

    ub = sub.add_parser("used-by", parents=[common], help="declarations using a constant")
    ub.add_argument("const")
    ub.add_argument("--kind")
    ub.add_argument("--module")
    ub.add_argument("--limit", type=int, default=100)

    s = sub.add_parser("show", parents=[common], help="full declaration record")
    s.add_argument("decl")
    s.add_argument("--source", action="store_true", help="include source snippet")

    m = sub.add_parser("module", parents=[common], help="module page")
    m.add_argument("name")
    m.add_argument("--limit", type=int, default=2000)
    m.add_argument("--full", action="store_true", help="do not truncate the module docstring")

    ms = sub.add_parser("modules", parents=[common], help="search module names and docstrings")
    ms.add_argument("query", nargs="?", default="")
    ms.add_argument("--limit", type=int, default=30)

    pa = sub.add_parser("path", parents=[common], help="shortest import path between modules")
    pa.add_argument("src")
    pa.add_argument("dst")

    im = sub.add_parser("impact", parents=[common], help="modules that transitively import a module")
    im.add_argument("module")
    im.add_argument("--limit", type=int, default=200)

    au = sub.add_parser("audit", parents=[common], help="axiom audit status")
    au.add_argument("decl", nargs="?")
    au.add_argument("--limit", type=int, default=200)

    pap = sub.add_parser("paper", parents=[common], help="paper -> declarations")
    pap.add_argument("number", nargs="?", type=int)
    pap.add_argument("--limit", type=int, default=200)

    ob = sub.add_parser("obligations", parents=[common], help="open obligations")
    ob.add_argument("query", nargs="?", default="")
    ob.add_argument("--limit", type=int, default=100)

    ta = sub.add_parser("tactics", parents=[common], help="tactic documentation")
    ta.add_argument("query", nargs="?", default="")
    ta.add_argument("--limit", type=int, default=100)

    args = p.parse_args()
    conn = lib.connect(args.db)

    if args.cmd == "status":
        st = lib.status(conn, Path(args.manifest))
        if args.json:
            emit(st, True)
        else:
            print(f"database        {st.get('db')}")
            print(f"lean toolchain  {st.get('lean_toolchain')}")
            print(f"newest source   {st.get('newest_stein_source') or '(none)'}")
            print(f"stale toolchain {st.get('stale_toolchain')}")
            print(f"stale manifest  {st.get('stale_manifest')}")
            print(f"stale sources   {st.get('stale_sources')}")
            if st.get("manifest_error"):
                print(f"manifest error  {st['manifest_error']}")
        return 0

    if args.cmd == "find":
        rows = lib.search_decls(
            conn, args.query, kind=args.kind, module=args.module, limit=args.limit,
            regex=args.regex, search_type=args.search_type, simp=args.simp,
            instance=args.instance, axiom=args.axiom, sorry=args.sorry,
        )
        emit_decls(rows, args)
        return 0

    if args.cmd == "about":
        resolved, candidates, rows = lib.about(conn, args.const, kind=args.kind,
                                               module=args.module, limit=args.limit)
        if resolved is None:
            if args.json:
                emit({"resolved": None, "candidates": candidates}, True)
            else:
                print(f"ambiguous constant {args.const!r}; candidates:")
                print("\n".join(candidates))
            return 1
        if not args.json and not args.markdown:
            print(f"constant: {resolved}")
            print(f"declarations: {len(rows)}\n")
        emit_decls(rows, args)
        return 0

    if args.cmd in ("uses", "used-by"):
        fn = lib.uses if args.cmd == "uses" else lib.used_by
        target = args.decl if args.cmd == "uses" else args.const
        resolved, candidates, rows = fn(conn, target, kind=args.kind,
                                        module=args.module, limit=args.limit)
        if resolved is None:
            if args.json:
                emit({"resolved": None, "candidates": candidates}, True)
            elif candidates:
                print(f"ambiguous declaration {target!r}; candidates:")
                print("\n".join(candidates))
            else:
                print(f"not found: {target}", file=sys.stderr)
            return 1
        if not args.json and not args.markdown:
            print(f"{resolved}: {len(rows)} result(s)\n")
        emit_decls(rows, args)
        return 0

    if args.cmd == "show":
        resolved, candidates, row = lib.show(conn, args.decl)
        if resolved is None:
            if args.json:
                emit({"resolved": None, "candidates": candidates}, True)
            elif candidates:
                print(f"ambiguous declaration {args.decl!r}; candidates:")
                print("\n".join(candidates))
            else:
                print(f"not found: {args.decl}", file=sys.stderr)
            return 1
        if row is None:
            print(f"not found: {resolved}", file=sys.stderr)
            return 1
        if not args.source:
            row.pop("source", None)
        emit(row if args.json else lib.format_show(row, width=args.width), args.json)
        return 0

    if args.cmd == "module":
        info = lib.module_info(conn, args.name, limit=args.limit)
        if info is None:
            print(f"module not found: {args.name}", file=sys.stderr)
            return 1
        if args.json:
            emit(info, True)
            return 0
        print(f"{info['name']}")
        print("=" * len(info["name"]))
        print(f"root: {info['root']}  path: {info['path']}  lines: {info['line_count']}  "
              f"declarations: {info['decl_count']}")
        doc = info.get("doc") or ""
        if doc:
            print("\nmodule docstring")
            print("----------------")
            print(doc if args.full else lib.doc_first_line(doc, width=1000))
        print("\nimports")
        print("-------")
        print("\n".join(info["imports"]) or "(none)")
        print("\nimported by")
        print("-----------")
        print("\n".join(info["imported_by"]) or "(none)")
        print("\ndeclarations")
        print("------------")
        for r in info["decls"]:
            print(lib.format_decl_text(r, width=args.width, show_doc=True))
            print()
        return 0

    if args.cmd == "modules":
        rows = lib.search_modules(conn, args.query, limit=args.limit)
        if args.json:
            emit(rows, True)
        else:
            for r in rows:
                print(f"{r['name']}  ({r['decl_count']} declarations)")
                d = lib.doc_first_line(r.get('doc'), width=200)
                if d:
                    print(f"  {d}")
        return 0

    if args.cmd == "path":
        path = lib.import_path(conn, args.src, args.dst)
        if path is None:
            rev = lib.import_path(conn, args.dst, args.src)
            if rev is not None:
                print(f"no directed path from {args.src} to {args.dst}", file=sys.stderr)
                print("reverse path: " + " -> ".join(rev))
                return 1
            print(f"no path from {args.src} to {args.dst}", file=sys.stderr)
            return 1
        emit(path if args.json else " -> ".join(path), args.json)
        return 0

    if args.cmd == "impact":
        mods = lib.impact(conn, args.module, limit=args.limit)
        emit(mods if args.json else "\n".join(mods), args.json)
        return 0

    if args.cmd == "audit":
        if args.decl:
            resolved, candidates = lib.resolve_decl(conn, args.decl)
            if resolved is None:
                if candidates:
                    print(f"ambiguous declaration; candidates: {', '.join(candidates)}", file=sys.stderr)
                else:
                    print(f"not found: {args.decl}", file=sys.stderr)
                return 1
            row = lib.one(conn, "SELECT * FROM audit WHERE decl_name = ?", (resolved,))
            if not row:
                print(f"no audit entry for {resolved}", file=sys.stderr)
                return 1
            emit(row if args.json else f"{row['decl_name']}: {row['axioms']}  ({'ok' if row['ok'] else 'CHECK'})", args.json)
            return 0
        rows = lib.rows(conn, "SELECT * FROM audit ORDER BY decl_name LIMIT ?", (args.limit,))
        emit(rows if args.json else "\n".join(
            f"{r['decl_name']}: {r['axioms']} ({'ok' if r['ok'] else 'CHECK'})" for r in rows), args.json)
        return 0

    if args.cmd == "paper":
        if args.number is None:
            rows = lib.rows(conn, "SELECT * FROM papers ORDER BY number")
            emit(rows if args.json else "\n".join(f"{r['number']}: {r['title']}" for r in rows), args.json)
            return 0
        paper = lib.one(conn, "SELECT * FROM papers WHERE number = ?", (args.number,))
        results = lib.rows(conn, "SELECT * FROM paper_results WHERE paper_number = ? LIMIT ?",
                           (args.number, args.limit))
        if args.json:
            emit({"paper": paper, "results": results}, True)
        else:
            print(paper["title"] if paper else f"paper {args.number}")
            for r in results:
                print(f"  {r['decl_name']}  ({r['file']})")
        return 0

    if args.cmd == "obligations":
        if args.query:
            rows = lib.rows(conn, "SELECT * FROM obligations WHERE thread LIKE ? OR remains LIKE ? "
                                  "OR where_ LIKE ? LIMIT ?",
                            (f"%{args.query}%", f"%{args.query}%", f"%{args.query}%", args.limit))
        else:
            rows = lib.rows(conn, "SELECT * FROM obligations LIMIT ?", (args.limit,))
        if args.json:
            emit(rows, True)
        else:
            for r in rows:
                print(f"{r['thread']}  [{r['status']}]\n  {r['remains']}\n  {r['where_']}\n")
        return 0

    if args.cmd == "tactics":
        if args.query:
            rows = lib.rows(conn, "SELECT * FROM tactics WHERE name LIKE ? OR user_name LIKE ? OR doc LIKE ? LIMIT ?",
                            (f"%{args.query}%", f"%{args.query}%", f"%{args.query}%", args.limit))
        else:
            rows = lib.rows(conn, "SELECT * FROM tactics ORDER BY user_name LIMIT ?", (args.limit,))
        if args.json:
            emit(rows, True)
        else:
            for r in rows:
                print(f"{r['user_name']}  [{r['name']}]  {r['module']}")
                d = lib.doc_first_line(r["doc"], width=1000)
                if d:
                    print(f"  {d}")
        return 0

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
