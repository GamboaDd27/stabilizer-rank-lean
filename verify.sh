#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

# Use the committed manifest. The override is optional, for local mirrors of
# exactly the pinned dependencies. A standard build takes no arguments.
opts=()
if [[ -n "${LEAN_PACKAGE_OVERRIDE:-}" ]]; then
  opts+=("--packages=$LEAN_PACKAGE_OVERRIDE")
else
  lake exe cache get Mathlib.Analysis.InnerProductSpace.PiL2 \
    Mathlib.Analysis.InnerProductSpace.Projection.Basic \
    Mathlib.Analysis.SpecialFunctions.Pow.Real Mathlib.Analysis.Complex.ExponentialBounds \
    Mathlib.Tactic.Linarith Mathlib.Tactic.FieldSimp Mathlib.Tactic.Positivity \
    Mathlib.Tactic.NormNum Mathlib.Tactic.GCongr Mathlib.Tactic.Ring Mathlib.Tactic.LinearCombination
fi
lean --version
lake "${opts[@]}" --no-ansi --wfail build
out="$(mktemp)"
trap 'rm -f "$out"' EXIT
lake "${opts[@]}" env lean -DwarningAsError=true Audit.lean | tee "$out"
python3 verification/check_audit.py "$out"
