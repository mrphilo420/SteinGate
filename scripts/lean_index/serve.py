#!/usr/bin/env python3
"""Serve the generated Lean index site and a small SQLite-backed search API.

    python3 scripts/lean_index/serve.py
    # open http://127.0.0.1:8765/

The API endpoints are intentionally small:
  /api/search?q=...&kind=...&module=...&limit=...
  /api/about?const=...
  /api/uses?decl=...
  /api/used-by?const=...
  /api/decl?name=...
"""
from __future__ import annotations

import argparse
import json
import mimetypes
import sys
import urllib.parse
from http import HTTPStatus
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import lib  # noqa: E402

DEFAULT_SITE = lib.ROOT / "docs" / "lean_index" / "site"


class Handler(BaseHTTPRequestHandler):
    server_version = "LeanIndex/1.0"
    db_path: Path
    site_dir: Path

    def _send(self, status: int, body: bytes, content_type: str) -> None:
        self.send_response(status)
        self.send_header("Content-Type", content_type)
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def _json(self, value, status: int = 200) -> None:
        body = json.dumps(value, ensure_ascii=False).encode("utf-8")
        self._send(status, body, "application/json; charset=utf-8")

    def do_GET(self) -> None:  # noqa: N802
        parsed = urllib.parse.urlparse(self.path)
        path = parsed.path
        params = urllib.parse.parse_qs(parsed.query)
        try:
            if path == "/api/search":
                self._api_search(params)
            elif path == "/api/modules":
                self._api_modules(params)
            elif path == "/api/about":
                self._api_about(params)
            elif path in ("/api/uses", "/api/used-by"):
                self._api_uses(params, reverse=(path == "/api/used-by"))
            elif path == "/api/decl":
                self._api_decl(params)
            else:
                self._static(path)
        except Exception as exc:  # keep the server alive on a bad query
            self._json({"error": str(exc)}, HTTPStatus.INTERNAL_SERVER_ERROR)

    def _api_search(self, params: dict[str, list[str]]) -> None:
        q = (params.get("q") or [""])[0]
        kind = (params.get("kind") or [None])[0] or None
        module = (params.get("module") or [None])[0] or None
        try:
            limit = max(1, min(300, int((params.get("limit") or ["50"])[0])))
        except ValueError:
            limit = 50
        conn = lib.connect(self.db_path)
        rows = lib.search_decls(
            conn, q, kind=kind, module=module, limit=limit,
            search_type=(params.get("type") or [""])[0] in ("1", "true"),
            regex=(params.get("regex") or [""])[0] in ("1", "true"),
        )
        conn.close()
        self._json(rows)

    def _api_modules(self, params: dict[str, list[str]]) -> None:
        q = (params.get("q") or [""])[0]
        try:
            limit = max(1, min(100, int((params.get("limit") or ["20"])[0])))
        except ValueError:
            limit = 20
        conn = lib.connect(self.db_path)
        rows = lib.search_modules(conn, q, limit=limit)
        conn.close()
        self._json(rows)

    def _api_about(self, params: dict[str, list[str]]) -> None:
        const = (params.get("const") or [""])[0]
        try:
            limit = max(1, min(300, int((params.get("limit") or ["50"])[0])))
        except ValueError:
            limit = 50
        conn = lib.connect(self.db_path)
        resolved, candidates, rows = lib.about(conn, const, limit=limit)
        conn.close()
        self._json({"resolved": resolved, "candidates": candidates, "results": rows})

    def _api_uses(self, params: dict[str, list[str]], reverse: bool) -> None:
        name = (params.get("decl") or params.get("const") or [""])[0]
        try:
            limit = max(1, min(500, int((params.get("limit") or ["100"])[0])))
        except ValueError:
            limit = 100
        conn = lib.connect(self.db_path)
        fn = lib.used_by if reverse else lib.uses
        resolved, candidates, rows = fn(conn, name, limit=limit)
        conn.close()
        self._json({"resolved": resolved, "candidates": candidates, "results": rows})

    def _api_decl(self, params: dict[str, list[str]]) -> None:
        name = (params.get("name") or [""])[0]
        conn = lib.connect(self.db_path)
        resolved, candidates, row = lib.show(conn, name)
        conn.close()
        self._json({"resolved": resolved, "candidates": candidates, "decl": row})

    def _static(self, path: str) -> None:
        rel = path.lstrip("/") or "index.html"
        if rel.endswith("/"):
            rel += "index.html"
        target = (self.site_dir / rel).resolve()
        try:
            target.relative_to(self.site_dir.resolve())
        except ValueError:
            self._send(HTTPStatus.FORBIDDEN, b"forbidden", "text/plain; charset=utf-8")
            return
        if target.is_dir():
            target = target / "index.html"
        if not target.is_file():
            # Friendly fallback for module names typed as a path.
            self._send(HTTPStatus.NOT_FOUND, b"not found", "text/plain; charset=utf-8")
            return
        ctype, _ = mimetypes.guess_type(str(target))
        data = target.read_bytes()
        self._send(HTTPStatus.OK, data, (ctype or "application/octet-stream") + "; charset=utf-8")

    def log_message(self, fmt: str, *args) -> None:
        if self.path.startswith("/api/"):
            sys.stderr.write("%s - %s\n" % (self.address_string(), fmt % args))


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--db", type=Path, default=lib.DEFAULT_DB)
    ap.add_argument("--site", type=Path, default=DEFAULT_SITE)
    ap.add_argument("--host", default="127.0.0.1")
    ap.add_argument("--port", type=int, default=8765)
    args = ap.parse_args()
    if not args.db.exists():
        raise SystemExit(f"index database not found: {args.db}\nRun scripts/lean_index/build.sh first.")
    if not args.site.exists():
        raise SystemExit(f"site not found: {args.site}\nRun scripts/lean_index/site.py first.")
    Handler.db_path = args.db
    Handler.site_dir = args.site
    httpd = ThreadingHTTPServer((args.host, args.port), Handler)
    print(f"serving {args.site} at http://{args.host}:{args.port}/")
    print(f"database: {args.db}")
    try:
        httpd.serve_forever()
    except KeyboardInterrupt:
        pass
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
