#!/usr/bin/env bash
set -euo pipefail

# Negative regression tests for MLWR.Meta.AxiomCheck & MLWR.Meta.EndpointCensus:
# verifies that forged axioms, sorry, native_decide, noncomputable defs, spurious
# +choice flags, and unsafe defs are rejected with the exact expected diagnostic.

export PATH="$HOME/.elan/bin:$PATH"

expect_fail_matching() {
  local label="$1"
  local pattern="$2"
  local code="$3"
  local out
  if out="$(printf '%s\n' "$code" | lake env lean --stdin 2>&1)"; then
    echo "FAIL: negative test '$label' unexpectedly succeeded!" >&2
    exit 1
  fi
  if ! printf '%s\n' "$out" | grep -qE "$pattern"; then
    echo "FAIL: negative test '$label' failed for an unexpected reason (expected /$pattern/):" >&2
    printf '%s\n' "$out" >&2
    exit 1
  fi
  echo "  PASS (rejected with expected diagnostic): $label"
}

echo "Running MLWR.Meta negative regression checks..."

expect_fail_matching "assert_axioms rejects sorry" "sorryAx|unexpected axiom" '
import MLWR.Meta.AxiomCheck
theorem bad_sorry : True := by sorry
assert_axioms bad_sorry
'

expect_fail_matching "assert_axioms rejects bespoke axiom" "bad_ax|unexpected axiom" '
import MLWR.Meta.AxiomCheck
axiom bad_ax : False
theorem bad_thm : False := bad_ax
assert_axioms bad_thm
'

expect_fail_matching "assert_axioms rejects native_decide without +native" "native|ofReduceBool" '
import MLWR.Meta.AxiomCheck
theorem bad_native : 1 + 1 = 2 := by native_decide
assert_axioms bad_native
'

expect_fail_matching "assert_computable rejects noncomputable def" "noncomputable" '
import MLWR.Meta.AxiomCheck
noncomputable def bad_nc : Nat := Classical.choice ⟨0⟩
assert_computable bad_nc +choice
'

expect_fail_matching "assert_computable rejects spurious +choice" "\+choice|Classical\.choice" '
import MLWR.Meta.AxiomCheck
def pure_zero : Nat := 0
assert_computable pure_zero +choice
'

expect_fail_matching "assert_computable rejects unsafe def" "unsafe" '
import MLWR.Meta.AxiomCheck
unsafe def bad_unsafe : Nat := bad_unsafe
assert_computable bad_unsafe
'

echo "OK: all 6 MLWR.Meta negative regression tests rejected forged declarations with expected diagnostics."
