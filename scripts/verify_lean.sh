#!/usr/bin/env bash
# Checks the Lean proofs from start to finish. Every step must pass:
#   1. no gaps, new axioms or native computation in the sources
#   2. every proof file is imported by lean/Insider.lean
#   3. the whole project builds
#   4. every declaration uses only propext, Classical.choice and Quot.sound
#   5. the headline theorems listed in lean/AxiomCheck.lean all exist
#   6. Lean's kernel accepts every file again when it is replayed
#
# Usage: bash scripts/verify_lean.sh              all six steps
#        bash scripts/verify_lean.sh --no-replay  steps 1 to 5, much quicker
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/../lean"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"

mapfile -t modules < <(find Insider -name '*.lean' | sort | sed 's/\.lean$//; s|/|.|g')

echo "1. Looking for gaps, axioms and native computation"
if grep -rnE '^[[:space:]]*(axiom|unsafe|opaque)[[:space:]]|\b(sorry|admit|native_decide|sorryAx|ofReduceBool|trustCompiler)\b|skipKernelTC' Insider Insider.lean \
    | grep -v 'not `native_decide`'; then
  echo "Found one of the forbidden words above" >&2; exit 1
fi

echo "2. Checking that all ${#modules[@]} files are imported"
declare -A seen=()
visit() {
  local file="${1//.//}.lean" next
  [[ -n "${seen[$1]:-}" ]] && return 0
  seen[$1]=1
  while read -r next; do visit "$next"; done \
    < <(tr -d '\r' < "$file" | sed -nE 's/^(public )?import (Insider[^ ]*).*/\2/p')
}
visit Insider
for module in "${modules[@]}"; do
  [[ -n "${seen[$module]:-}" ]] || { echo "$module is not imported" >&2; exit 1; }
done

echo "3. Building"
lake build

echo "4. Auditing the axioms of every declaration"
lake env lean ProofAudit.lean

echo "5. Checking the headline theorems"
wanted=$(grep -c '^#print axioms' AxiomCheck.lean)
found=$(lake env lean AxiomCheck.lean | grep -cE 'depends on axioms|does not depend on any axioms')
echo "$found of $wanted"
[[ "$found" -eq "$wanted" ]]

if [[ "${1:-}" == "--no-replay" ]]; then
  echo "Steps 1 to 5 passed. The kernel replay was skipped."
  exit 0
fi

echo "6. Replaying every file through the kernel, one at a time"
for module in "${modules[@]}" Insider; do
  echo "   $module"
  lake env leanchecker "$module"
done
echo "All six steps passed."
