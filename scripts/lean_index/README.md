# Lean 4.34 API index

A pinned, queryable index of the Lean code this repository actually imports: Lean core
(`Init`, `Std`, `Lean`, `Lake`), Batteries, Mathlib, the other Lake dependencies, and all of
`SteinGate`.  It is the local, version-exact counterpart to
<https://leanprover-community.github.io/mathlib4_docs/>.

The public docs site is built from Mathlib `master` (currently Lean 4.36).  This index is built
from the repository pin (`lean-toolchain`, `lake-manifest.json`) and therefore answers questions
about the exact environment in which SteinGate is checked.  It also covers SteinGate itself and
other libraries the docs site does not cover.

## Build

```bash
scripts/lean_index/build.sh              # lake build, extract, SQLite, HTML
scripts/lean_index/build.sh --no-build   # reuse the existing .olean cache
scripts/lean_index/build.sh --no-extract # reuse declarations.jsonl/TSVs, rebuild DB/site
scripts/lean_index/build.sh --no-audit   # skip verify/AxiomAudit.lean
scripts/lean_index/build.sh --no-site    # database + CLI data only
scripts/lean_index/build.sh --sample 5000
```

Generated artifacts are written under `docs/lean_index/` (which is gitignored):

```
docs/lean_index/
  build/                 # generated imports, JSONL/TSV extraction, audit output
  index.sqlite           # the query database
  manifest.json          # toolchain, package revisions, counts, hashes
  site/                  # offline HTML
```

Nothing under `lean/` is modified.  `gen_imports.py` writes the one module that imports every
`SteinGate.*` module to `docs/lean_index/build/Extract.lean`; the library deliberately has no
`lean/SteinGate.lean` aggregator.

The full extraction imports Mathlib plus all SteinGate modules.  On the development machine this
takes roughly 30–45 minutes and 6–7 GB of RSS; the database build adds about 9 minutes and the
database is roughly 1–3 GB.

## Used by the proving skills

This index is the proof-context lookup layer for
[`skills/steingate-proof-doctor`](../../skills/steingate-proof-doctor/SKILL.md) and
[`skills/mathematical-prover`](../../skills/mathematical-prover/SKILL.md) Phase 0.7. The proof
doctor queries it before dispatch; `mathematical-prover` falls back to
`scripts/mathlib_search.py` for source-only material. See
[`AGENTS.md`](../../AGENTS.md) and [`CLAUDE.md`](../../CLAUDE.md) for the project entry points.

## Query

```bash
python3 scripts/lean_index/query.py status
python3 scripts/lean_index/query.py find Nat.add_comm
python3 scripts/lean_index/query.py find --regex 'Tendsto.*atTop' --kind theorem --limit 10
python3 scripts/lean_index/query.py find --type '∀ ε > 0' --limit 20
python3 scripts/lean_index/query.py about ENNReal.ofReal
python3 scripts/lean_index/query.py show SteinGate.massart_theorem1_all_eps --source
python3 scripts/lean_index/query.py uses SteinGate.abs_cov_le_rio_quantile_full
python3 scripts/lean_index/query.py used-by MeasureTheory.measure_mono
python3 scripts/lean_index/query.py module Mathlib.MeasureTheory.Measure.MeasureSpace
python3 scripts/lean_index/query.py modules "Massart"
python3 scripts/lean_index/query.py path SteinGate.CvM.GeneralDCvMTest Mathlib.MeasureTheory.Measure.MeasureSpace
python3 scripts/lean_index/query.py impact Mathlib.MeasureTheory.Measure.MeasureSpace
python3 scripts/lean_index/query.py audit massart_theorem1_all_eps
python3 scripts/lean_index/query.py paper 7
python3 scripts/lean_index/query.py obligations massart
python3 scripts/lean_index/query.py tactics simp
```

`--json` and `--markdown` work after the subcommand; `--width` controls wrapping.  `show`
accepts `--source` to print the source snippet.

The useful queries for proof work are:

- `about C` — declarations whose **statement** mentions constant `C`.
- `uses D` — indexed constants used by declaration `D` (statement and proof).
- `used-by C` — declarations that mention or use `C`.
- `path A B` — shortest module-import path.
- `impact M` — modules that transitively import `M`.

## Site

```bash
python3 scripts/lean_index/site.py
python3 scripts/lean_index/serve.py
# http://127.0.0.1:8765/
```

The site has module pages with declaration anchors, exact types, docstrings, imports and reverse
imports.  SteinGate declarations also show a local source snippet.  The search box uses the local
SQLite FTS5 index through `/api/search`; it searches names, statements, docstrings and module names.
The full site is about 0.5 GB on disk.

## Database

Main tables:

| Table | Contents |
|---|---|
| `decls` | one row per public declaration: name, module, kind, statement, docstring, source range, flags |
| `modules` | module name, root, source path, line count, docstring, declaration/import counts |
| `imports` | direct module imports |
| `uses_type` | declaration → constants in its type |
| `uses_value` | declaration → constants in its value/proof |
| `decl_fts` | FTS5 index over name, statement, docstring and module |
| `tactics` | tactic documentation, tags and defining module |
| `audit` | parsed `verify/AxiomAudit.lean` output |
| `papers`, `paper_results` | parsed `lean/formalization.yaml` |
| `obligations` | parsed `OPEN_OBLIGATIONS.md` table |

Private/compiler-generated declarations (`Name.isInternal`) are not indexed.  Declarations with
no source range are still indexed; they show line `0` and no source link.  Docstrings are stored
when the environment has them; absence in the database usually means absence in Lean, not a
failure of the extractor.

## Refresh

The index is a snapshot.  After changing `lean-toolchain`, `lake-manifest.json`, Mathlib, or the
SteinGate modules, rerun `build.sh`.  `query.py status` reports toolchain/manifest drift and
`stale_sources` (newest SteinGate source mtime vs. the snapshot).  It cannot know which
declarations changed; rerun the extraction before relying on new declarations.

The generated database and site are intentionally not committed.  The tracked part is this
directory: the extractor template, the build scripts, the query CLI and the site generator.
