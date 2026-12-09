#!/usr/bin/env bash
# Build the pinned Lean 4.34 API index.
#
#   scripts/lean_index/build.sh              # full build: lake build, extract, DB, site
#   scripts/lean_index/build.sh --no-build   # reuse the current .olean cache
#   scripts/lean_index/build.sh --no-extract # reuse the extraction, rebuild DB/site
#   scripts/lean_index/build.sh --no-audit   # skip verify/AxiomAudit.lean
#   scripts/lean_index/build.sh --no-site    # DB + CLI data only
#   scripts/lean_index/build.sh --sample 5000
#
# Generated artifacts live under docs/lean_index/ and are intentionally not tracked.
set -euo pipefail
cd "$(dirname "$0")/../.."

BUILD=docs/lean_index/build
DB=docs/lean_index/index.sqlite
SITE=docs/lean_index/site
MANIFEST=docs/lean_index/manifest.json
DO_BUILD=1
DO_AUDIT=1
DO_SITE=1
DO_EXTRACT=1
SAMPLE=0

while [ $# -gt 0 ]; do
  case "$1" in
    --no-build) DO_BUILD=0 ;;
    --no-audit) DO_AUDIT=0 ;;
    --no-site) DO_SITE=0 ;;
    --no-extract) DO_EXTRACT=0 ;;
    --sample)
      shift
      SAMPLE="${1:?--sample needs a declaration count}"
      BUILD=docs/lean_index/build/sample
      DB=docs/lean_index/build/sample.sqlite
      SITE=docs/lean_index/build/site-sample
      MANIFEST=docs/lean_index/build/sample.manifest.json
      ;;
    -h|--help)
      sed -n '2,10p' "$0"
      exit 0
      ;;
    *)
      echo "unknown argument: $1" >&2
      exit 2
      ;;
  esac
  shift
done

if [ "$DO_BUILD" = 1 ]; then
  echo "== lake build"
  lake build
fi

mkdir -p "$BUILD"
if [ "$DO_EXTRACT" = 1 ]; then
  echo "== generating imports"
  python3 scripts/lean_index/gen_imports.py --out-dir "$BUILD"

  echo "== extracting declarations"
  export LEAN_INDEX_OUT="$BUILD"
  if [ "$SAMPLE" -gt 0 ]; then
    export LEAN_INDEX_LIMIT="$SAMPLE"
    echo "   sample limit: $SAMPLE declarations"
  else
    unset LEAN_INDEX_LIMIT || true
  fi
  lake env lean --root . "$BUILD/Extract.lean" 2>&1 | tee "$BUILD/extract.log"
else
  if [ ! -f "$BUILD/declarations.jsonl" ]; then
    echo "missing $BUILD/declarations.jsonl; rerun without --no-extract" >&2
    exit 1
  fi
  echo "== reusing extraction in $BUILD"
fi

if [ "$DO_AUDIT" = 1 ] && [ -f verify/AxiomAudit.lean ]; then
  echo "== axiom audit"
  set +e
  lake env lean verify/AxiomAudit.lean > "$BUILD/audit.txt" 2>&1
  AUDIT_RC=$?
  set -e
  if [ "$AUDIT_RC" != 0 ]; then
    echo "   audit file returned $AUDIT_RC; parsing whatever it produced" >&2
  fi
else
  rm -f "$BUILD/audit.txt"
fi

echo "== building sqlite"
python3 scripts/lean_index/build_db.py --build-dir "$BUILD" --db "$DB" --manifest "$MANIFEST"

if [ "$DO_SITE" = 1 ]; then
  echo "== generating site"
  python3 scripts/lean_index/site.py --db "$DB" --out "$SITE"
fi

echo
echo "index:    $DB"
if [ "$DO_SITE" = 1 ]; then
  echo "site:     $SITE"
  echo "serve:    python3 scripts/lean_index/serve.py --db $DB --site $SITE"
fi
echo "query:    python3 scripts/lean_index/query.py --db $DB status"
