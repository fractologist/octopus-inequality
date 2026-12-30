#!/usr/bin/env bash
# Runs the axiom checks. Fails if a file has an error, or if a theorem uses an axiom
# other than the three standard ones (in particular `sorryAx`).
# Run `lake build` first.
set -euo pipefail
cd "$(dirname "$0")/.."

for file in checks/AxiomCheck.lean checks/ShortCheck.lean; do
  echo "== $file"
  if ! out=$(lake env lean "$file" 2>&1); then
    echo "$out"
    echo "FAILED: $file does not compile"
    exit 1
  fi
  echo "$out"
  # Long axiom lists can wrap, so join the lines first.
  joined=$(tr -d '\r' <<< "$out" | tr '\n' ' ')
  expected=$(grep -c '^#print axioms' "$file")
  found=$(grep -oE "depends on axioms: \[|does not depend on any axioms" <<< "$joined" | wc -l)
  if [ "$expected" -ne "$found" ]; then
    echo "FAILED: expected $expected axiom reports, found $found"
    exit 1
  fi
  bad=$(grep -oE 'depends on axioms: \[[^]]*\]' <<< "$joined" | sed -E 's/.*\[(.*)\]/\1/' \
    | tr ',' '\n' | tr -d ' ' | sort -u | grep -vxE 'propext|Classical\.choice|Quot\.sound|' || true)
  if [ -n "$bad" ]; then
    echo "FAILED: other axioms in use:"
    echo "$bad"
    exit 1
  fi
  echo "OK: $found reports, standard axioms only"
done
