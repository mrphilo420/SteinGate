#!/usr/bin/env bash
# Verify the SteinGate Lean results behind the preprint series.
#   scripts/verify.sh            axiom audit only (needs a built library; ~1-2 min)
#   scripts/verify.sh --build    lake build first (whole library, long)
#   scripts/verify.sh --papers   also rebuild every manuscript PDF with tectonic or latexmk
# Exit status 0 means: no compile errors, and every audited declaration depends only on
# propext, Classical.choice, Quot.sound (no documented admissions remain).
set -u
cd "$(dirname "$0")/.."
ALLOW_SORRY=''   # no documented admissions remain; any sorryAx is a failure
fail=0
if [ "${1:-}" = "--build" ] || [ "${2:-}" = "--build" ]; then
  lake build || { echo "FAIL: lake build"; exit 1; }
fi
out=$(lake env lean verify/AxiomAudit.lean 2>&1)
if echo "$out" | grep -q "error"; then echo "$out" | grep "error"; echo "FAIL: audit file does not compile"; exit 1; fi
records=$(printf '%s\n' "$out" | awk '
  /^'\''/ { if (rec != "") print rec; rec = $0; next }
  /^[[:space:]]/ && rec != "" { sub(/^[[:space:]]+/, " "); rec = rec $0; next }
  { if (rec != "") { print rec; rec = "" } }
  END { if (rec != "") print rec }
' | grep -E "depends on axioms|does not depend on any axioms")
n=$(printf '%s\n' "$records" | grep -c .)
echo "audited declarations: $n"
while IFS= read -r line; do
  [ -z "$line" ] && continue
  name=$(echo "$line" | sed -E "s/^'([^']+)'.*/\1/; s/^SteinGate\.//")
  if echo "$line" | grep -q "does not depend on any axioms"; then
    continue
  elif echo "$line" | grep -q sorryAx; then
    case " $ALLOW_SORRY " in *" $name "*) echo "documented admission: $name";;
      *) echo "FAIL: unexpected sorryAx in $name"; fail=1;; esac
  elif ! echo "$line" | grep -qE "depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$"; then
    echo "FAIL: nonstandard axioms: $line"; fail=1
  fi
done <<< "$records"
if [ "${1:-}" = "--papers" ] || [ "${2:-}" = "--papers" ]; then
  for d in preprints/[0-9][0-9]_*/; do
    tex="$d/manuscript.tex"; [ -f "$tex" ] || tex="$d/build/main.tex"; [ -f "$tex" ] || continue
    ( cd "$(dirname "$tex")" && { tectonic "$(basename "$tex")" >/dev/null 2>&1 || latexmk -pdf "$(basename "$tex")" >/dev/null 2>&1; } ) \
      && echo "built $tex" || { echo "FAIL: build $tex"; fail=1; }
  done
fi
[ $fail -eq 0 ] && echo "OK" || echo "FAILED"
exit $fail
