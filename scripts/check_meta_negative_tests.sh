#!/usr/bin/env bash
set -euo pipefail

# Negative regression tests for MLWR.Meta.AxiomCheck & MLWR.Meta.EndpointCensus:
# verifies that forged axioms, sorry, native_decide, noncomputable defs, and
# spurious +choice flags are actually rejected by the Lean elaborator.

export PATH="$HOME/.elan/bin:$PATH"

expect_fail() {
  local label="$1"
  local code="$2"
  if printf '%s\n' "$code" | lake env lean --stdin >/dev/null 2>&1; then
    echo "FAIL: negative test '$label' unexpectedly succeeded!" >&2
    exit 1
  else
    echo "  PASS (rejected as expected): $label"
  fi
}

echo "Running MLWR.Meta negative regression checks..."

expect_fail "assert_axioms rejects sorry" '
import MLWR.Meta.AxiomCheck
theorem bad_sorry : True := by sorry
assert_axioms bad_sorry
'

expect_fail "assert_axioms rejects bespoke axiom" '
import MLWR.Meta.AxiomCheck
axiom bad_ax : False
theorem bad_thm : False := bad_ax
assert_axioms bad_thm
'

expect_fail "assert_axioms rejects native_decide without +native" '
import MLWR.Meta.AxiomCheck
theorem bad_native : 1 + 1 = 2 := by native_decide
assert_axioms bad_native
'

expect_fail "assert_computable rejects noncomputable def" '
import MLWR.Meta.AxiomCheck
noncomputable def bad_nc : Nat := Classical.choice ⟨0⟩
assert_computable bad_nc +choice
'

expect_fail "assert_computable rejects spurious +choice" '
import MLWR.Meta.AxiomCheck
def pure_zero : Nat := 0
assert_computable pure_zero +choice
'

expect_fail "assert_computable rejects unsafe def" '
import MLWR.Meta.AxiomCheck
unsafe def bad_unsafe : Nat := bad_unsafe
assert_computable bad_unsafe
'

echo "OK: all 6 MLWR.Meta negative regression tests rejected forged declarations."
