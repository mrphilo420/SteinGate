#!/usr/bin/env python3
"""arcanaTeX localhost MCP server (stdio JSON-RPC 2.0) and CLI batch runner.

Connects Project SteinGate preprints to the local arcanaTeX server
(`http://localhost:3001` for LaTeX/BibTeX compilation & live project sync,
`http://localhost:3000` for the web IDE) and enforces classical-rigor +
submission readiness checks across all preprints.
"""
from __future__ import annotations

import argparse
import base64
import hashlib
import json
import os
import re
import subprocess
import sys
import time
import urllib.error
import urllib.request
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
PREPRINTS_DIR = REPO_ROOT / "preprints"
API_BASE = os.environ.get("ARCANATEX_API_URL", "http://localhost:3001").rstrip("/")
WEB_BASE = os.environ.get("ARCANATEX_WEB_URL", "http://localhost:3000").rstrip("/")
SYNC_TOKEN = os.environ.get("ARCANATEX_SYNC_TOKEN", "").strip()

SKIP_DIRS = {"verification", "notes", "build", "submission_jsp", "arxiv", "v2", "v3_trimmed", "preprint_oct19", "book", "ocr", "figures_src", "openai", "__pycache__", ".git"}
TEXT_EXTS = {".tex", ".ltx", ".bib", ".cls", ".bst", ".sty", ".dat", ".csv", ".txt", ".md"}
BINARY_EXTS = {".pdf", ".png", ".jpg", ".jpeg", ".eps"}


def resolve_preprint_entry(slug: str) -> tuple[Path, Path, str]:
    """Return (preprint_dir, main_tex_path, compiler) for a slug or directory name."""
    pdir = PREPRINTS_DIR / slug
    if not pdir.is_dir():
        raise FileNotFoundError(f"Unknown preprint directory: {pdir}")
    candidates = [
        pdir / "manuscript.tex",
        pdir / "main.tex",
        pdir / "trackB_main.tex",
        pdir / "submission_jsp" / "source" / "main.tex",
        pdir / "build" / "main.tex",
    ]
    main_tex = next((c for c in candidates if c.exists()), None)
    if main_tex is None:
        raise FileNotFoundError(f"No main TeX file found in {pdir}")
    head = main_tex.read_text(encoding="utf-8", errors="replace")[:2000]
    compiler = "tectonic" if re.search(r"fontspec|unicode-math|polyglossia", head) else "pdflatex"
    return pdir, main_tex, compiler


def list_preprint_slugs(include_aggregates: bool = False) -> list[str]:
    slugs = sorted(
        d.name for d in PREPRINTS_DIR.iterdir() if d.is_dir() and re.match(r"^\d{2}_", d.name)
    )
    if include_aggregates:
        for extra in ("combined_stein_cvm", "trackB_localised_blocking"):
            if (PREPRINTS_DIR / extra).is_dir():
                slugs.append(extra)
    return slugs


def _strip_comments(tex: str) -> str:
    return re.sub(r"(?<!\\)%.*", "", tex)


def _strip_balanced_braces(text: str, macro_re: str) -> str:
    r"""Remove `\macro{...}` even when nested braces appear inside."""
    out = []
    i = 0
    pat = re.compile(macro_re)
    while i < len(text):
        m = pat.search(text, i)
        if not m:
            out.append(text[i:])
            break
        out.append(text[i : m.start()])
        j = m.end() - 1  # position of '{'
        depth = 0
        while j < len(text):
            if text[j] == "{" and (j == 0 or text[j - 1] != "\\"):
                depth += 1
            elif text[j] == "}" and (j == 0 or text[j - 1] != "\\"):
                depth -= 1
                if depth == 0:
                    j += 1
                    break
            j += 1
        i = j
    return "".join(out)


def load_expanded_tex(main_tex: Path, _seen: set[Path] | None = None) -> str:
    """Inline \\input{...} directives in source order so body vs \\appendix splits accurately."""
    seen = set() if _seen is None else _seen
    resolved = main_tex.resolve()
    if resolved in seen or not main_tex.exists():
        return ""
    seen.add(resolved)
    txt = main_tex.read_text(encoding="utf-8", errors="replace")

    def _repl(match: re.Match[str]) -> str:
        sub = match.group(1).strip()
        if not sub.endswith(".tex"):
            sub += ".tex"
        sp = main_tex.parent / sub
        if sp.exists():
            return "\n" + load_expanded_tex(sp, seen) + "\n"
        return match.group(0)

    return re.sub(r"\\input\{([^}]+)\}", _repl, txt)


def audit_preprint(slug: str) -> dict[str, Any]:
    """Check classical rigor, zero local-path/lean-file leakage, proof structure, Appendix A, and declarations."""
    try:
        pdir, main_tex, compiler = resolve_preprint_entry(slug)
    except FileNotFoundError as exc:
        return {"slug": slug, "ok": False, "error": str(exc)}

    raw_full = load_expanded_tex(main_tex)
    full = _strip_comments(raw_full)
    # Split body vs Appendix at \appendices or \appendix
    app_split = re.split(r"\\appendices\b|\\begin\{appendices\}|\\appendix\b", full, maxsplit=1)
    body = app_split[0]
    has_appendix = len(app_split) > 1
    body_nofn = _strip_balanced_braces(body, r"\\footnote\{")

    lean_files = sorted(set(re.findall(r"\b[A-Za-z0-9_]+\.lean\b", full)))
    path_leaks = sorted(
        set(
            re.findall(
                r"OPEN_OBLIGATIONS(?:\.md)?|CARVING_PLAN(?:_[0-9_]+)?(?:\.md)?|lean/SteinGate|\bworktree\b|\b[A-Za-z0-9_-]+\.py\b",
                full,
            )
        )
    )

    # Identifiers with escaped underscore inside \texttt{...} or \artifact{...} in body outside footnotes
    tt_tokens = []
    for m in re.finditer(r"\\(?:texttt|artifact)\{([^}]*)\}", body_nofn):
        tok = m.group(1).strip()
        if re.search(r"[A-Za-z]\\_[A-Za-z]|[a-z][A-Za-z0-9]*\\_[a-zA-Z0-9_\\]+", tok):
            if not re.match(r"^(?:sn-|texlive)", tok) and not tok.endswith((".csv", ".dat")):
                tt_tokens.append(tok)

    thm_envs = len(re.findall(r"\\begin\{(?:theorem|proposition|lemma|corollary)\}", body))
    proof_blocks = re.findall(r"\\begin\{proof\}(.*?)\\end\{proof\}", body, re.S)
    decl_list_proofs = 0
    for pb in proof_blocks:
        pb_nofn = _strip_balanced_braces(pb, r"\\footnote\{")
        if re.search(r"\\(?:texttt|artifact)\{[A-Za-z0-9_\\]*\\_[A-Za-z0-9_\\]+\}", pb_nofn):
            decl_list_proofs += 1

    has_decl = bool(
        re.search(
            r"(?:Declarations|Statements and Declarations|Data [Aa]vailability|Conflict of [Ii]nterest|Competing [Ii]nterests)",
            full,
        )
    )
    has_abstract = bool(re.search(r"\\abstract\{|\\begin\{abstract\}", full))
    cfg = pdir / "paper_configuration_record.md"
    ev = pdir / "evidence_map.md"

    # Run ste-lint if available
    ste_score = None
    lint_script = REPO_ROOT / "skills" / "steingate-paper-drafter" / "scripts" / "ste-lint.py"
    if lint_script.exists():
        res = subprocess.run(
            ["python3", str(lint_script), str(main_tex)],
            capture_output=True,
            text=True,
        )
        m_ste = re.search(r"per100w[:=\s]+([0-9.]+)", res.stdout + res.stderr)
        if m_ste:
            ste_score = float(m_ste.group(1))

    issues = []
    if lean_files:
        issues.append(f".lean filename leaks ({len(lean_files)}): {lean_files[:5]}")
    if path_leaks:
        issues.append(f"local/script path leaks ({len(path_leaks)}): {path_leaks[:5]}")
    if tt_tokens:
        issues.append(f"body non-footnote decl tokens ({len(tt_tokens)}): {tt_tokens[:5]}")
    if decl_list_proofs:
        issues.append(f"declaration-list proofs in body: {decl_list_proofs}")
    if thm_envs > 0 and len(proof_blocks) == 0:
        issues.append(f"{thm_envs} theorem/lemma/prop blocks but 0 proofs")
    if not has_appendix:
        issues.append("missing \\appendices / \\appendix Formal Verification Record")
    if not has_decl:
        issues.append("missing Statements and Declarations")
    if not has_abstract:
        issues.append("missing abstract")

    return {
        "slug": slug,
        "main_tex": str(main_tex.relative_to(REPO_ROOT)),
        "compiler": compiler,
        "ok": len(issues) == 0,
        "theorems": thm_envs,
        "proofs": len(proof_blocks),
        "decl_list_proofs": decl_list_proofs,
        "body_decl_tokens": len(tt_tokens),
        "lean_files": len(lean_files),
        "path_leaks": len(path_leaks),
        "has_appendix": has_appendix,
        "has_declarations": has_decl,
        "has_config": cfg.exists(),
        "has_evidence_map": ev.exists(),
        "ste_per100w": ste_score,
        "issues": issues,
    }


def collect_compile_resources(main_tex: Path) -> list[dict[str, Any]]:
    """Collect TeX/bib/cls/bst/figure resources rooted at main_tex.parent."""
    root = main_tex.parent
    main_rel = main_tex.relative_to(root).as_posix()
    resources: list[dict[str, Any]] = []
    # Find any referenced files in \input, \bibliography, \includegraphics
    for path in sorted(root.rglob("*")):
        if not path.is_file():
            continue
        rel = path.relative_to(root).as_posix()
        parts = rel.split("/")
        if len(parts) > 1 and parts[0] in SKIP_DIRS:
            if not rel.startswith("openai/build/figures/"):
                continue
        if rel == f"{main_tex.stem}.pdf":
            continue
        ext = path.suffix.lower()
        if ext in TEXT_EXTS:
            # Skip non-main root .tex files that look like independent articles unless referenced
            if ext == ".tex" and len(parts) == 1 and rel != main_rel:
                main_src = main_tex.read_text(encoding="utf-8", errors="replace")
                if path.stem not in main_src and path.name not in main_src:
                    continue
            resources.append(
                {
                    "path": rel,
                    "content": path.read_text(encoding="utf-8", errors="replace"),
                    "main": rel == main_rel,
                }
            )
        elif ext in BINARY_EXTS:
            # Only include small/referenced PDFs or images (avoid compiling main output PDFs)
            if path.name.lower() in {"manuscript.pdf", "manuscript_stat.pdf", "main.pdf", "paper.pdf", "article.pdf", "cover_letter.pdf", "supplementary.pdf"}:
                continue
            data = base64.b64encode(path.read_bytes()).decode("ascii")
            resources.append({"path": rel, "file": data, "main": False})
    return resources


def _http_json(method: str, url: str, payload: dict[str, Any] | None = None, timeout: int = 120) -> tuple[int, dict[str, Any]]:
    data = json.dumps(payload).encode("utf-8") if payload is not None else None
    headers = {"Content-Type": "application/json"} if payload is not None else {}
    req = urllib.request.Request(url, data=data, headers=headers, method=method)
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            raw = resp.read().decode("utf-8", errors="replace")
            return resp.status, json.loads(raw) if raw else {}
    except urllib.error.HTTPError as err:
        raw = err.read().decode("utf-8", errors="replace")
        try:
            body = json.loads(raw)
        except Exception:
            body = {"error": raw or str(err)}
        return err.code, body


def arcanatex_status() -> dict[str, Any]:
    try:
        code, body = _http_json("GET", f"{API_BASE}/", timeout=10)
        return {"ok": code == 200, "api_url": API_BASE, "web_url": WEB_BASE, "response": body}
    except Exception as exc:
        return {"ok": False, "api_url": API_BASE, "web_url": WEB_BASE, "error": str(exc)}


def compile_preprint(slug: str, compiler: str | None = None) -> dict[str, Any]:
    pdir, main_tex, default_compiler = resolve_preprint_entry(slug)
    comp = compiler or default_compiler
    resources = collect_compile_resources(main_tex)
    t0 = time.time()
    code, body = _http_json(
        "POST",
        f"{API_BASE}/builds/sync",
        {"compiler": comp, "includeLog": True, "resources": resources},
        timeout=180,
    )
    elapsed = round(time.time() - t0, 2)
    if code != 200 or "pdf" not in body:
        log_preview = ""
        if isinstance(body.get("log_files"), dict):
            log_preview = next(iter(body["log_files"].values()), "")[-2500:]
        return {
            "slug": slug,
            "ok": False,
            "compiler": comp,
            "http_status": code,
            "elapsed_s": elapsed,
            "error": body.get("error", "compile failed"),
            "log_tail": log_preview,
        }

    pdf_bytes = base64.b64decode(body["pdf"])
    out_pdf = main_tex.with_suffix(".pdf")
    out_pdf.write_bytes(pdf_bytes)
    log_txt = body.get("log", "")
    undef_refs = len(re.findall(r"Reference `[^']+' on page \d+ undefined|There were undefined references", log_txt))
    undef_cites = len(re.findall(r"Citation `[^']+' on page \d+ undefined|There were undefined citations", log_txt))
    overfull = len(re.findall(r"Overfull \\hbox", log_txt))
    pages = None
    m_pg = re.search(r"Output written on .*?\((\d+) pages?", log_txt)
    if m_pg:
        pages = int(m_pg.group(1))
    return {
        "slug": slug,
        "ok": True,
        "compiler": comp,
        "pdf_path": str(out_pdf.relative_to(REPO_ROOT)),
        "pdf_bytes": len(pdf_bytes),
        "pages": pages,
        "undefined_refs": undef_refs,
        "undefined_cites": undef_cites,
        "overfull_hbox": overfull,
        "elapsed_s": elapsed,
    }


def sync_preprint(slug: str) -> dict[str, Any]:
    pdir, main_tex, compiler = resolve_preprint_entry(slug)
    root = main_tex.parent
    main_rel = main_tex.relative_to(root).as_posix()
    files: list[dict[str, Any]] = []
    main_file_id: str | None = None
    for idx, res in enumerate(collect_compile_resources(main_tex), 1):
        rel = res["path"]
        fid = f"f-{idx:03d}"
        if rel == main_rel:
            main_file_id = fid
        if "content" in res:
            files.append(
                {
                    "id": fid,
                    "name": Path(rel).name,
                    "path": rel,
                    "type": "tex",
                    "content": res["content"],
                }
            )
        elif "file" in res:
            ext = Path(rel).suffix.lower().lstrip(".")
            mime = {
                "pdf": "application/pdf",
                "png": "image/png",
                "jpg": "image/jpeg",
                "jpeg": "image/jpeg",
                "eps": "application/postscript",
            }.get(ext, "application/octet-stream")
            ftype = "image" if ext in {"png", "jpg", "jpeg", "svg"} else "binary"
            files.append(
                {
                    "id": fid,
                    "name": Path(rel).name,
                    "path": rel,
                    "type": ftype,
                    "dataUrl": f"data:{mime};base64,{res['file']}",
                    "mimeType": mime,
                }
            )
    if not SYNC_TOKEN:
        raise RuntimeError(
            "ARCANATEX_SYNC_TOKEN is not set; refusing to sync preprints"
        )
    room_id = "steingate-" + re.sub(r"[^a-zA-Z0-9-]+", "-", slug).strip("-")
    payload = {
        "token": SYNC_TOKEN,
        "snapshot": {
            "projectId": room_id,
            "projectName": f"SteinGate {slug}",
            "files": files,
            "mainFileId": main_file_id,
            "compiler": compiler,
            "comments": [],
            "updatedAt": int(time.time() * 1000),
        },
    }
    code, body = _http_json("PUT", f"{API_BASE}/sync/projects/{room_id}", payload, timeout=30)
    return {
        "slug": slug,
        "ok": code == 200 and bool(body.get("ok")),
        "room_id": room_id,
        "web_url": f"{WEB_BASE}/project/{room_id}",
        "sync_url": f"{WEB_BASE}/project/{room_id}?syncToken={SYNC_TOKEN}",
        "file_count": len(files),
        "http_status": code,
        "response": body,
    }


def bundle_submission(slug: str, compile_res: dict[str, Any] | None = None, sync_res: dict[str, Any] | None = None) -> dict[str, Any]:
    pdir, main_tex, compiler = resolve_preprint_entry(slug)
    aud = audit_preprint(slug)
    cfg = pdir / "paper_configuration_record.md"
    venue = "Unspecified"
    status = "PROPOSED"
    if cfg.exists():
        ctxt = cfg.read_text(encoding="utf-8", errors="replace")
        mv = re.search(r"\*\*Target(?: Journal| Venue)?\*\*\s*\|\s*([^\n|]+)", ctxt)
        ms = re.search(r"\*\*Status:\*\*\s*([^\n]+)", ctxt)
        if mv:
            venue = mv.group(1).strip()
        if ms:
            status = ms.group(1).strip()

    bundle_files = []
    for res in collect_compile_resources(main_tex):
        p = main_tex.parent / res["path"]
        h = hashlib.sha256(p.read_bytes()).hexdigest()[:16]
        bundle_files.append((str(p.relative_to(pdir)), h, p.stat().st_size))
    out_pdf = main_tex.with_suffix(".pdf")
    if out_pdf.exists():
        h = hashlib.sha256(out_pdf.read_bytes()).hexdigest()[:16]
        bundle_files.append((str(out_pdf.relative_to(pdir)), h, out_pdf.stat().st_size))

    lines = [
        f"# Submission Bundle — `{slug}`",
        "",
        f"- **Configuration Status:** {status}",
        f"- **Target Venue:** {venue}",
        f"- **Main Source:** `{main_tex.relative_to(pdir)}` (`{compiler}`)",
        f"- **Classical-Rigor Audit:** `{'PASS' if aud['ok'] else 'ISSUES'}` "
        f"(proofs={aud['proofs']}, body_decl_tokens={aud['body_decl_tokens']}, "
        f"lean_files={aud['lean_files']}, path_leaks={aud['path_leaks']}, "
        f"appendix={aud['has_appendix']}, declarations={aud['has_declarations']})",
    ]
    if compile_res and compile_res.get("ok"):
        lines.append(
            f"- **arcanaTeX Compile (`{API_BASE}/builds/sync`):** PASS "
            f"(pages={compile_res.get('pages')}, undef_refs={compile_res.get('undefined_refs')}, "
            f"undef_cites={compile_res.get('undefined_cites')}, overfull_hbox={compile_res.get('overfull_hbox')})"
        )
    if sync_res and sync_res.get("ok"):
        lines.append(f"- **arcanaTeX Live Room (`{sync_res['room_id']}`):** `{sync_res['sync_url']}`")
    if aud["issues"]:
        lines.extend(["", "## Audit Issues", ""] + [f"- {it}" for it in aud["issues"]])
    lines.extend(["", "## File Manifest (SHA-256 prefix)", "", "| File | SHA-256 (16 hex) | Bytes |", "|---|---|---|"])
    for rel, h, sz in bundle_files:
        lines.append(f"| `{rel}` | `{h}` | {sz} |")
    lines.append("")
    manifest_path = pdir / "SUBMISSION_BUNDLE.md"
    manifest_path.write_text("\n".join(lines), encoding="utf-8")
    return {"slug": slug, "ok": aud["ok"], "manifest": str(manifest_path.relative_to(REPO_ROOT)), "files": len(bundle_files)}


# --- MCP stdio JSON-RPC 2.0 server ---

TOOLS = [
    {
        "name": "arcanatex_status",
        "description": "Check health of the local arcanaTeX compilation and WebSocket sync service at localhost:3001 / localhost:3000.",
        "inputSchema": {"type": "object", "properties": {}},
    },
    {
        "name": "arcanatex_audit_preprint",
        "description": "Audit a preprint for classical analytic proofs, zero .lean/.py/worktree path leaks, zero non-footnote body Lean declaration tokens, Appendix A formal ledger, and Statements & Declarations.",
        "inputSchema": {
            "type": "object",
            "properties": {"slug": {"type": "string", "description": "Preprint folder slug, e.g. 09_multivariate_cvm_csr"}},
            "required": ["slug"],
        },
    },
    {
        "name": "arcanatex_compile_preprint",
        "description": "Compile a preprint on localhost:3001/builds/sync (pdflatex/tectonic + BibTeX + smart reruns) and save its PDF.",
        "inputSchema": {
            "type": "object",
            "properties": {
                "slug": {"type": "string", "description": "Preprint folder slug"},
                "compiler": {"type": "string", "enum": ["pdflatex", "tectonic", "xelatex", "lualatex"]},
            },
            "required": ["slug"],
        },
    },
    {
        "name": "arcanatex_sync_preprint",
        "description": "Push a preprint multi-file snapshot to localhost:3001/sync/projects/:id so it opens live in arcanaTeX.",
        "inputSchema": {
            "type": "object",
            "properties": {"slug": {"type": "string", "description": "Preprint folder slug"}},
            "required": ["slug"],
        },
    },
    {
        "name": "arcanatex_bundle_submission",
        "description": "Generate SUBMISSION_BUNDLE.md with checksums, classical audit status, compile summary, and arcanaTeX link.",
        "inputSchema": {
            "type": "object",
            "properties": {"slug": {"type": "string", "description": "Preprint folder slug"}},
            "required": ["slug"],
        },
    },
]


def handle_tool(name: str, args: dict[str, Any]) -> dict[str, Any]:
    if name == "arcanatex_status":
        return arcanatex_status()
    slug = args["slug"]
    if name == "arcanatex_audit_preprint":
        return audit_preprint(slug)
    if name == "arcanatex_compile_preprint":
        return compile_preprint(slug, args.get("compiler"))
    if name == "arcanatex_sync_preprint":
        return sync_preprint(slug)
    if name == "arcanatex_bundle_submission":
        return bundle_submission(slug)
    raise ValueError(f"Unknown tool: {name}")


def run_mcp_stdio() -> None:
    while True:
        line = sys.stdin.readline()
        if not line:
            break
        line = line.strip()
        if not line:
            continue
        try:
            req = json.loads(line)
        except json.JSONDecodeError:
            continue
        req_id = req.get("id")
        method = req.get("method", "")
        if method == "notifications/initialized":
            continue
        if method == "initialize":
            result = {
                "protocolVersion": "2024-11-05",
                "capabilities": {"tools": {}},
                "serverInfo": {"name": "arcanatex-mcp", "version": "1.0.0"},
            }
        elif method == "tools/list":
            result = {"tools": TOOLS}
        elif method == "tools/call":
            params = req.get("params") or {}
            try:
                out = handle_tool(params["name"], params.get("arguments") or {})
                result = {"content": [{"type": "text", "text": json.dumps(out, indent=2)}]}
            except Exception as exc:
                result = {"content": [{"type": "text", "text": json.dumps({"error": str(exc)})}], "isError": True}
        else:
            if req_id is None:
                continue
            resp = {"jsonrpc": "2.0", "id": req_id, "error": {"code": -32601, "message": f"Method not found: {method}"}}
            sys.stdout.write(json.dumps(resp) + "\n")
            sys.stdout.flush()
            continue
        if req_id is not None:
            resp = {"jsonrpc": "2.0", "id": req_id, "result": result}
            sys.stdout.write(json.dumps(resp) + "\n")
            sys.stdout.flush()


def main() -> int:
    ap = argparse.ArgumentParser(description="arcanaTeX localhost MCP server & preprint batch CLI")
    ap.add_argument("--mcp", action="store_true", help="Run as MCP stdio JSON-RPC 2.0 server (default if no CLI flags)")
    ap.add_argument("--status", action="store_true", help="Check localhost:3001 health")
    ap.add_argument("--audit", nargs="*", help="Audit specified preprint slugs")
    ap.add_argument("--audit-all", action="store_true", help="Audit all numbered preprints 01..21 + aggregates")
    ap.add_argument("--compile", nargs="*", help="Compile specified slugs via arcanaTeX")
    ap.add_argument("--compile-all", action="store_true", help="Compile all numbered preprints via arcanaTeX")
    ap.add_argument("--sync-all", action="store_true", help="Sync all numbered preprints to arcanaTeX")
    ap.add_argument("--bundle-all", action="store_true", help="Write SUBMISSION_BUNDLE.md for all numbered preprints")
    ap.add_argument("--compiler", choices=["pdflatex", "tectonic", "xelatex", "lualatex"], default=None)
    args = ap.parse_args()

    cli_requested = any([args.status, args.audit is not None, args.audit_all, args.compile is not None, args.compile_all, args.sync_all, args.bundle_all])
    if args.mcp or not cli_requested:
        run_mcp_stdio()
        return 0

    exit_code = 0
    if args.status:
        st = arcanatex_status()
        print(json.dumps(st, indent=2))
        if not st["ok"]:
            exit_code = 1

    if args.audit is not None or args.audit_all:
        slugs = list_preprint_slugs(include_aggregates=True) if args.audit_all else args.audit
        fails = 0
        for s in slugs:
            res = audit_preprint(s)
            mark = "PASS" if res.get("ok") else "FAIL"
            if not res.get("ok"):
                fails += 1
            print(
                f"[{mark}] {s:32s} | proofs={res.get('proofs',0):2d} | body_decl={res.get('body_decl_tokens',0):2d} "
                f"| decl_proofs={res.get('decl_list_proofs',0):2d} | .lean={res.get('lean_files',0):2d} "
                f"| leaks={res.get('path_leaks',0):2d} | app={res.get('has_appendix')} | decl={res.get('has_declarations')}"
            )
            for it in res.get("issues", []):
                print(f"       -> {it}")
        print(f"AUDIT TOTAL: {len(slugs) - fails}/{len(slugs)} passed")
        if fails:
            exit_code = 1

    compile_results: dict[str, dict[str, Any]] = {}
    if args.compile is not None or args.compile_all:
        slugs = list_preprint_slugs(include_aggregates=True) if args.compile_all else args.compile
        for s in slugs:
            res = compile_preprint(s, args.compiler)
            compile_results[s] = res
            mark = "PASS" if res.get("ok") else "FAIL"
            print(f"[COMPILE {mark}] {s:32s} | {json.dumps({k: v for k, v in res.items() if k != 'log_tail'})}")
            if not res.get("ok"):
                print(res.get("log_tail", "")[-800:])
                exit_code = 1

    sync_results: dict[str, dict[str, Any]] = {}
    if args.sync_all:
        for s in list_preprint_slugs(include_aggregates=True):
            res = sync_preprint(s)
            sync_results[s] = res
            mark = "PASS" if res.get("ok") else "FAIL"
            print(f"[SYNC {mark}] {s:32s} | room={res.get('room_id')} | files={res.get('file_count')}")
            if not res.get("ok"):
                exit_code = 1

    if args.bundle_all:
        for s in list_preprint_slugs(include_aggregates=True):
            res = bundle_submission(s, compile_results.get(s), sync_results.get(s))
            print(f"[BUNDLE] {s:32s} | {res['manifest']} | audit_ok={res['ok']}")

    return exit_code


if __name__ == "__main__":
    raise SystemExit(main())
