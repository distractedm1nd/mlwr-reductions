module

public import MLWR.Meta.AxiomCheck

/-!
# Trust boundary census for `MLWR`

Pins the exact axiom and computability footprint of every deliverable theorem and reduction
definition in `MLWR`. Checked on every build by `MLWR.CensusCheck` (`assert_endpoint_census`)
and `scripts/check_endpoint_census.sh`.
-/
