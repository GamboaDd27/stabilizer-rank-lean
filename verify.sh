#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

# Use the committed manifest. The override is optional, for local mirrors of
# exactly the pinned dependencies. A standard build takes no arguments.
# Using a nonempty command array also works with Bash 3.2 and nounset.
lake_cmd=(lake)
if [[ -n "${LEAN_PACKAGE_OVERRIDE:-}" ]]; then
  lake_cmd+=("--packages=$LEAN_PACKAGE_OVERRIDE")
else
  lake exe cache get Mathlib.Analysis.InnerProductSpace.PiL2 \
    Mathlib.Analysis.InnerProductSpace.Projection.Basic \
    Mathlib.Analysis.SpecialFunctions.Pow.Real Mathlib.Analysis.Complex.ExponentialBounds \
    Mathlib.Tactic.Linarith Mathlib.Tactic.FieldSimp Mathlib.Tactic.Positivity \
    Mathlib.Tactic.NormNum Mathlib.Tactic.GCongr Mathlib.Tactic.Ring Mathlib.Tactic.LinearCombination
fi
lean --version
"${lake_cmd[@]}" --no-ansi --wfail build
out="$(mktemp)"
trap 'rm -f "$out"' EXIT
"${lake_cmd[@]}" env lean -DwarningAsError=true Audit.lean | tee "$out"
python3 verification/check_audit.py "$out"

# The lock fixes the review text. Lean checks its statements against the library.
if command -v sha256sum >/dev/null 2>&1; then
  sha256sum -c verification/statement_lock.sha256
else
  shasum -a 256 -c verification/statement_lock.sha256
fi
"${lake_cmd[@]}" env lean -DwarningAsError=true verification/Statements.lean
echo "Checked five paper statements and two examples."
"${lake_cmd[@]}" env lean -DwarningAsError=true verification/ConcreteStatements.lean
echo "Checked Steane preparation, the main equivalence, the product criteria, both corollaries, general CCZ concentration and catalysis."
