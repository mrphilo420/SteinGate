#!/usr/bin/env python3
"""Generate a static, offline HTML site from the Lean API index.

The site mirrors the useful parts of mathlib4_docs but is pinned to this repository's
Lean/Mathlib versions and includes SteinGate.  Open it with `serve.py` so the search API works:

    python3 scripts/lean_index/site.py
    python3 scripts/lean_index/serve.py
"""
from __future__ import annotations

import argparse
import html
import json
import re
import shutil
import sys
import urllib.parse
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import lib  # noqa: E402

CSS = r"""
:root { --fg:#1f2328; --muted:#57606a; --bg:#ffffff; --panel:#f6f8fa; --border:#d0d7de;
        --accent:#0969da; --code:#f6f8fa; --bad:#cf222e; --good:#1a7f37; }
* { box-sizing: border-box; }
body { margin:0; color:var(--fg); background:var(--bg);
       font: 16px/1.5 -apple-system,BlinkMacSystemFont,"Segoe UI",Helvetica,Arial,sans-serif; }
header { position:sticky; top:0; background:rgba(255,255,255,.96); border-bottom:1px solid var(--border);
         padding:.6rem 1.2rem; z-index:10; display:flex; gap:1.2rem; align-items:center; flex-wrap:wrap; }
header a { color:var(--fg); text-decoration:none; font-weight:600; }
header a:hover { color:var(--accent); }
header .tag { color:var(--muted); font-weight:400; font-size:.85rem; }
main { max-width: 1150px; margin:0 auto; padding:1.4rem 1.2rem 5rem; }
h1 { font-size:1.7rem; margin:.4rem 0 1rem; }
h2 { font-size:1.25rem; margin:1.6rem 0 .6rem; border-bottom:1px solid var(--border); padding-bottom:.25rem; }
h3 { font-size:1.02rem; margin:0; }
a { color:var(--accent); }
code, pre { font-family: ui-monospace,SFMono-Regular,Menlo,Consolas,monospace; }
pre { background:var(--code); border:1px solid var(--border); border-radius:6px; padding:.7rem;
      overflow:auto; font-size:.86rem; line-height:1.45; }
code { background:var(--code); border-radius:4px; padding:.08rem .25rem; font-size:.9em; }
pre code { background:none; padding:0; }
table { border-collapse:collapse; width:100%; margin:.7rem 0; font-size:.92rem; }
th, td { border-bottom:1px solid var(--border); text-align:left; padding:.35rem .5rem; vertical-align:top; }
th { background:var(--panel); }
.muted { color:var(--muted); }
.decl { border:1px solid var(--border); border-radius:7px; padding:.75rem .9rem; margin:.9rem 0; }
.decl .head { display:flex; gap:.55rem; align-items:baseline; flex-wrap:wrap; }
.decl .kind { color:var(--muted); font-size:.82rem; }
.decl .sig { margin:.55rem 0 .4rem; }
.decl .doc { color:var(--fg); font-size:.94rem; }
.badge { display:inline-block; border:1px solid var(--border); border-radius:999px;
         padding:0 .45rem; font-size:.72rem; color:var(--muted); background:var(--panel); }
.badge.simp { color:var(--good); }
.badge.bad { color:var(--bad); }
.grid { display:grid; grid-template-columns:repeat(auto-fit,minmax(250px,1fr)); gap:.8rem; }
.card { background:var(--panel); border:1px solid var(--border); border-radius:7px; padding:.8rem 1rem; }
.card .n { font-size:1.5rem; font-weight:700; }
input[type=search] { width:100%; max-width:640px; padding:.6rem .75rem; border:1px solid var(--border);
                     border-radius:6px; font-size:1rem; }
button { padding:.6rem .9rem; border:1px solid var(--border); border-radius:6px; background:var(--panel);
         font-size:1rem; cursor:pointer; }
button:hover { border-color:var(--accent); color:var(--accent); }
.result { border-bottom:1px solid var(--border); padding:.6rem 0; }
.result .name { font-weight:600; }
.result .sig { color:var(--muted); font-size:.86rem; margin-top:.2rem; }
details { margin:.4rem 0; }
summary { cursor:pointer; color:var(--muted); }
"""

SEARCH_JS = r"""
async function runSearch() {
  const q = document.getElementById('q').value.trim();
  const kind = document.getElementById('kind').value;
  const out = document.getElementById('results');
  out.innerHTML = '<p class="muted">searching…</p>';
  const params = new URLSearchParams({q, limit: '80'});
  if (kind) params.set('kind', kind);
  const mparams = new URLSearchParams({q, limit: '20'});
  const [res, mres] = await Promise.all([
    fetch('/api/search?' + params.toString()),
    fetch('/api/modules?' + mparams.toString())
  ]);
  const rows = await res.json();
  const mods = await mres.json();
  if (!rows.length && !mods.length) { out.innerHTML = '<p class="muted">no matches</p>'; return; }
  let html = rows.map(r => {
    const modUrl = moduleUrl(r.module);
    const url = modUrl + '#decl-' + encodeURIComponent(r.name);
    const sig = (r.signature || '').replace(/\s+/g, ' ');
    return `<div class="result"><div class="name"><a href="${url}">${escapeHtml(r.name)}</a>
      <span class="badge">${escapeHtml(r.kind)}</span></div>
      <div class="muted">${escapeHtml(r.module)}</div>
      <div class="sig">${escapeHtml(sig)}</div></div>`;
  }).join('');
  if (mods.length) {
    html += '<h3>Modules</h3>' + mods.map(m => {
      return `<div class="result"><div class="name"><a href="${moduleUrl(m.name)}">${escapeHtml(m.name)}</a>
        <span class="badge">${m.decl_count} declarations</span></div>
        <div class="sig">${escapeHtml((m.doc || '').replace(/\s+/g, ' ').slice(0, 260))}</div></div>`;
    }).join('');
  }
  out.innerHTML = html;
}
function moduleUrl(m) {
  return '/module/' + m.split('.').map(encodeURIComponent).join('/') + '.html';
}
function escapeHtml(s) {
  return (s || '').replace(/[&<>"']/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
}
document.getElementById('searchform').addEventListener('submit', ev => { ev.preventDefault(); runSearch(); });
window.addEventListener('DOMContentLoaded', () => {
  const q = new URLSearchParams(location.search).get('q');
  if (q) { document.getElementById('q').value = q; runSearch(); }
});
"""


def esc(s: str | None) -> str:
    return html.escape(s or "", quote=True)


def quote_name(name: str) -> str:
    return urllib.parse.quote(name, safe="")


def module_url(name: str) -> str:
    parts = name.split(".")
    return "/module/" + "/".join(urllib.parse.quote(p, safe="") for p in parts) + ".html"


def decl_url(row: dict) -> str:
    return module_url(row["module"]) + "#decl-" + quote_name(row["name"])


def short_path(path: str | None) -> str:
    if not path:
        return ""
    p = str(path)
    root = str(lib.ROOT)
    home = str(Path.home())
    if p.startswith(root + "/"):
        p = "." + p[len(root):]
    elif p.startswith(home + "/"):
        p = "~" + p[len(home):]
    return p


def source_url(row: dict) -> str:
    p = row.get("file") or ""
    if not p:
        return ""
    path = Path(p)
    if not path.is_absolute():
        path = lib.ROOT / path
    line = int(row.get("line") or 0)
    col = int(row.get("col") or 0)
    return "vscode://file" + urllib.parse.quote(str(path.resolve()), safe="/") + f":{line}:{col}"


def md_to_html(text: str | None) -> str:
    if not text:
        return ""
    s = html.escape(text.strip())
    # fenced code blocks
    parts = re.split(r"```(?:\w+)?\n(.*?)```", s, flags=re.S)
    out = []
    for i, part in enumerate(parts):
        if i % 2 == 1:
            out.append("<pre><code>" + part.rstrip() + "</code></pre>")
            continue
        # headings
        part = re.sub(r"(?m)^###\s+(.+)$", r"<h4>\1</h4>", part)
        part = re.sub(r"(?m)^##\s+(.+)$", r"<h3>\1</h3>", part)
        part = re.sub(r"(?m)^#\s+(.+)$", r"<h2>\1</h2>", part)
        # inline code, bold, links
        part = re.sub(r"`([^`]+)`", r"<code>\1</code>", part)
        part = re.sub(r"\*\*([^*]+)\*\*", r"<strong>\1</strong>", part)
        part = re.sub(r"\[([^\]]+)\]\((https?://[^)]+)\)", r'<a href="\2">\1</a>', part)
        # lists
        part = re.sub(r"(?m)^-\s+(.+)$", r"<li>\1</li>", part)
        part = re.sub(r"(<li>.*?</li>\n?)+", lambda m: "<ul>" + m.group(0) + "</ul>", part, flags=re.S)
        # paragraphs: only wrap plain blocks
        blocks = re.split(r"\n\s*\n", part)
        blocks = [b if re.search(r"<(h[234]|ul|pre|li)", b) else "<p>" + b.replace("\n", "<br>") + "</p>"
                  for b in blocks if b.strip()]
        out.append("\n".join(blocks))
    return "\n".join(out)


def page(title: str, body: str, *, root: str = "") -> str:
    return f"""<!doctype html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{esc(title)}</title>
<link rel="stylesheet" href="/static/style.css">
</head><body>
<header>
  <a href="/">Lean 4.34 index</a>
  <a href="/modules.html">modules</a>
  <a href="/tactics.html">tactics</a>
  <a href="/search.html">search</a>
  <span class="tag">{esc(root)}</span>
</header>
<main>
{body}
</main>
</body></html>
"""


def write(path: Path, content: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(content, encoding="utf-8")


def badge(label: str, cls: str = "") -> str:
    return f'<span class="badge {cls}">{esc(label)}</span>'


def render_decl(row: dict, *, steingate: bool) -> str:
    flags = []
    if row.get("is_simp"):
        flags.append(badge("simp", "simp"))
    if row.get("is_instance"):
        flags.append(badge("instance"))
    if row.get("is_axiom"):
        flags.append(badge("axiom", "bad"))
    if row.get("is_sorry"):
        flags.append(badge("sorry", "bad"))
    if row.get("is_deprecated"):
        flags.append(badge("deprecated", "bad"))
    if row.get("is_partial"):
        flags.append(badge("partial"))
    src = source_url(row)
    src_link = f' · <a href="{esc(src)}">source</a>' if src else ""
    snippet = ""
    if steingate:
        snip = lib.source_snippet(row)
        if snip:
            snippet = f"<details><summary>source</summary><pre>{esc(snip)}</pre></details>"
    doc = md_to_html(row.get("doc"))
    return f"""<div class="decl" id="decl-{quote_name(row['name'])}">
<div class="head"><h3><a href="{esc(decl_url(row))}">{esc(row['name'])}</a></h3>
<span class="kind">{esc(row.get('kind',''))}</span>{''.join(flags)}</div>
<pre class="sig">{esc(row.get('signature',''))}</pre>
<div class="doc">{doc}</div>
<div class="muted" style="font-size:.82rem;margin-top:.35rem">{esc(short_path(row.get('file')))}:{row.get('line') or 0}{src_link}</div>
{snippet}
</div>"""


def build(db_path: Path, out: Path) -> None:
    conn = lib.connect(db_path, readonly=True)
    if out.exists():
        shutil.rmtree(out)
    (out / "static").mkdir(parents=True, exist_ok=True)
    write(out / "static" / "style.css", CSS)
    write(out / "static" / "search.js", SEARCH_JS)

    modules = lib.rows(conn, "SELECT id,name,root,path,doc,decl_count,imports_count,line_count "
                             "FROM modules ORDER BY root, name")
    by_name = {m["name"]: m for m in modules}
    roots = lib.rows(conn, "SELECT root, COUNT(*) AS modules, COALESCE(SUM(decl_count),0) AS decls "
                           "FROM modules GROUP BY root ORDER BY decls DESC, root")
    counts = {
        "decls": conn.execute("SELECT COUNT(*) FROM decls").fetchone()[0],
        "modules": len(modules),
        "uses": conn.execute("SELECT COUNT(*) FROM uses_type").fetchone()[0]
                 + conn.execute("SELECT COUNT(*) FROM uses_value").fetchone()[0],
        "tactics": conn.execute("SELECT COUNT(*) FROM tactics").fetchone()[0],
        "audit": conn.execute("SELECT COUNT(*) FROM audit").fetchone()[0],
    }
    meta = {r["key"]: r["value"] for r in conn.execute("SELECT key,value FROM meta")}
    toolchain = meta.get("lean_toolchain", "").strip('"')
    generated = meta.get("generated_at", "").strip('"')
    try:
        packages = json.loads(meta.get("packages") or "{}")
    except Exception:
        packages = {}
    mathlib_rev = str(packages.get("mathlib") or "")[:12]

    cards = "".join(
        f'<div class="card"><div class="n">{n:,}</div><div class="muted">{label}</div></div>'
        for n, label in [(counts["decls"], "declarations"), (counts["modules"], "modules"),
                         (counts["uses"], "dependency edges"), (counts["tactics"], "tactics"),
                         (counts["audit"], "audited declarations")]
    )
    root_rows = "".join(
        f"<tr><td><a href='/modules.html#{esc(r['root'])}'>{esc(r['root'])}</a></td>"
        f"<td>{r['modules']:,}</td><td>{r['decls']:,}</td></tr>"
        for r in roots
    )
    top = lib.rows(conn, "SELECT name,root,decl_count FROM modules ORDER BY decl_count DESC, name LIMIT 20")
    top_rows = "".join(
        f"<tr><td><a href='{esc(module_url(r['name']))}'>{esc(r['name'])}</a></td>"
        f"<td>{r['decl_count']:,}</td></tr>" for r in top
    )
    body = f"""<h1>Lean 4.34 API index</h1>
<p class="muted">Pinned to <code>{esc(toolchain)}</code> · Mathlib <code>{esc(mathlib_rev)}</code> ·
generated {esc(generated)}</p>
<div class="grid">{cards}</div>
<h2>Libraries</h2>
<table><tr><th>root</th><th>modules</th><th>declarations</th></tr>{root_rows}</table>
<h2>Largest modules</h2>
<table><tr><th>module</th><th>declarations</th></tr>{top_rows}</table>
<p class="muted">Search statements and docstrings in the <a href="/search.html">search page</a>.
The command line has the precise queries: <code>query.py about ENNReal.ofReal</code>,
<code>query.py show Decl</code>, <code>query.py uses Decl</code>.</p>
"""
    write(out / "index.html", page("Lean 4.34 API index", body, root=toolchain))

    # Module list.
    sections = []
    for root in roots:
        rname = root["root"]
        items = [m for m in modules if m["root"] == rname]
        lis = "".join(
            f"<li><a href='{esc(module_url(m['name']))}'>{esc(m['name'])}</a> "
            f"<span class='muted'>({m['decl_count']:,})</span></li>" for m in items
        )
        sections.append(f"<h2 id='{esc(rname)}'>{esc(rname)} <span class='muted'>({len(items):,} modules)</span></h2><ul>{lis}</ul>")
    write(out / "modules.html", page("Modules", "<h1>Modules</h1>" + "\n".join(sections), root=toolchain))

    # Module pages.
    for i, m in enumerate(modules, start=1):
        info = lib.module_info(conn, m["name"], limit=100000)
        if info is None:
            continue
        imports = "".join(f"<li><a href='{esc(module_url(x))}'>{esc(x)}</a></li>" for x in info["imports"][:300])
        imported_by = "".join(f"<li><a href='{esc(module_url(x))}'>{esc(x)}</a></li>" for x in info["imported_by"][:300])
        more_imports = (f"<p class='muted'>showing {len(info['imports'][:300])} of {len(info['imports'])} imports</p>"
                        if len(info["imports"]) > 300 else "")
        more_imported = (f"<p class='muted'>showing {len(info['imported_by'][:300])} of {len(info['imported_by'])} importers</p>"
                         if len(info["imported_by"]) > 300 else "")
        doc = md_to_html(info.get("doc"))
        steingate = m["root"] == "SteinGate"
        decls = "\n".join(render_decl(r, steingate=steingate) for r in info["decls"])
        body = f"""<h1>{esc(m['name'])}</h1>
<p class="muted">{esc(m.get('path') or '')} · {m.get('line_count') or 0:,} lines · {m.get('decl_count') or 0:,} declarations</p>
<div class="doc">{doc}</div>
<h2>Imports <span class="muted">({len(info['imports'])})</span></h2><ul>{imports or '<li class="muted">none</li>'}</ul>{more_imports}
<h2>Imported by <span class="muted">({len(info['imported_by'])})</span></h2><ul>{imported_by or '<li class="muted">none</li>'}</ul>{more_imported}
<h2>Declarations</h2>
{decls or '<p class="muted">no declarations</p>'}
"""
        write(out / module_url(m["name"]).lstrip("/"), page(m["name"], body, root=m["root"]))
        if i % 1000 == 0:
            print(f"  site: {i}/{len(modules)} modules", flush=True)

    # Tactics.
    tactics = lib.rows(conn, "SELECT * FROM tactics ORDER BY user_name, name")
    trows = []
    for t in tactics:
        tags = json.loads(t.get("tags") or "[]")
        tag_html = " ".join(badge(str(x)) for x in tags[:8])
        trows.append(f"<div class='decl'><div class='head'><h3>{esc(t['user_name'])}</h3>"
                     f"<span class='kind'>{esc(t['name'])}</span>{tag_html}</div>"
                     f"<div class='doc'>{md_to_html(t.get('doc'))}</div></div>")
    write(out / "tactics.html", page("Tactics", "<h1>Tactics</h1>" + "\n".join(trows), root=toolchain))

    # Search page.
    body = """<h1>Search</h1>
<p class="muted">Name, statement, docstring and module text. Uses the local SQLite index;
run <code>python3 scripts/lean_index/serve.py</code> and open this site through it.</p>
<form id="searchform"><input id="q" type="search" placeholder="Nat.add_comm, Tendsto, ENNReal.ofReal…" autofocus>
<p><select id="kind"><option value="">all kinds</option><option>theorem</option><option>def</option>
<option>instance</option><option>inductive</option><option>structure</option><option>axiom</option></select>
<button type="submit">Search</button></p></form>
<div id="results"></div>
<script src="/static/search.js"></script>"""
    write(out / "search.html", page("Search", body, root=toolchain))
    conn.close()
    print(f"site written to {out}")


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--db", type=Path, default=lib.DEFAULT_DB)
    ap.add_argument("--out", type=Path, default=lib.ROOT / "docs" / "lean_index" / "site")
    args = ap.parse_args()
    build(args.db, args.out)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
