# Phase 2 Formal-Verification & Committee Audit Report

**Repository:** `/Users/distractedm1nd/dev/zcash/mlwr-reductions` (local commits only; no remote pushed)  
**Toolchain:** Lean `v4.35.0` + Mathlib `v4.35.0` (100% pure `ℚ`, zero `ℝ`/`rpow`/`native_decide`/`sorry`/bespoke axioms)

---

## 1. Milestone Commits (Local `main`)

| Commit | Milestone | Summary |
|---|---|---|
| `58d6606` | Phase 2 M0 (`fv-preflight` & spec lock) | Locked exact Lean 4 types and theorem shapes in `docs/phase2-spec-lock.md`, bootstrapped Mathlib `v4.35.0`, `MLWR/Meta/{AxiomCheck,EndpointCensus}.lean`, `MLWR/{TrustBoundary,CensusCheck}.lean`, and 5 preflight scripts. |
| `55216dc` | Phase 2 P0 (Path B1 + Barriers) | Parallel `/swarm` implementation of `MLWR/{Power2Ring,ParityInvisibility,SearchReduction,Barriers}.lean` incorporating all Phase 1 Round 2 fixes (`2B ≤ K`, `pBad = (1/2)^(n·ℓ)`, unnormalized pure-`ℚ` restricted Hölder, `AdjoinRoot`, `roundNear`, generalized reflection-symmetric parity-invisibility, `CBD₄` Kopis capstones, Neon Thm 3 & Carbon Thm A.1 barriers). |
| `a830775` | Phase 2 P0 Audit Fixes | Closed all P0 committee findings: wired `roundShift_two_pow_sub_one_eq_roundNear` & `pStay_eq_roundShift_stayProb` bridges (`SearchReduction.lean`), wired `noiseStayMatrix` ↔ `rhoAlpha^n` & concrete `kronecker_tensorization_floor_bin05_K8` (`Barriers.lean`), generalized 6 theorems by dropping unused `1 ≤ r` / `0 < K` / `2 ≤ α` hypotheses, added `scripts/check_meta_negative_tests.sh` (6 live rejection tests) and `tests/test_phase2_crosscheck.py`, cleaned docstrings and spec-lock errata. |
| `d65bd49` | Phase 2 P1 (`MultiRingFilter.lean`) | Implemented Path A non-pointwise multi-ring reflection-invariant filtering (`MLWR/MultiRingFilter.lean`): `goodSecret_singleRingAcceptProb_eq_gridMean`, `filtered_search_mlwe_to_mlwr_prob_le`, computable `avoid25Filter`, `avoid25Filter_reflect_invariant`, `avoid25_search_mlwe_to_mlwr_prob_le`, and concrete `avoid25_n2_beats_direct_capstone` (`15/16`, `16134191/9483264 < (145/108)^2`). |
| `d0d7725` | Phase 2 P1 Audit Fixes | Closed all P1 committee findings: normalized `advMLWEFiltered` per-secret by `(singleRingAcceptProb ... s)^m`, proved and pinned `advMLWEFiltered_nonneg` and `advMLWEFiltered_le_one`, wired `goodSecret_singleRingAcceptProb_eq_gridMean` directly into `filtered_search_mlwe_to_mlwr_prob_le`, enforced expected diagnostic regexes in `scripts/check_meta_negative_tests.sh`, and refined coin-space / sequential-query / gross-vs-net prose. |

---

## 2. Module & Line-Count Summary (`d0d7725`)

| File | LOC | Role |
|---|---:|---|
| `MLWR.lean` | 8 | Root import module |
| `MLWR/Power2Ring.lean` | 616 | `Rq`, `coeffEquiv`, `epsHom`, chain-ring `(x-1)^(2^r) = 2u`, `two_mem_secretIdeal_of_isGoodSecret` |
| `MLWR/ParityInvisibility.lean` | 757 | `roundFloor`/`roundNear`, `inner_prod_pushforward_uniform`, `parity_invisibility_general`/`_prod`/`_rq_ideal` |
| `MLWR/SearchReduction.lean` | 1,574 | `NoisePMF`, `pStay`, `rhoAlpha`, `holder_rat_restricted`, `cbd1_optimal_minEntropy_ge_one`, `pBad_cbd4_eq`, `roundAdv`, `search_mlwe_to_mlwr_prob_le`, 3 Kopis capstones |
| `MLWR/Barriers.lean` | 707 | Neon Thm 3 (`single_ring_filter_*`, `single_ring_kernel_*`), Carbon Thm A.1 (`kronecker_tensorization_floor`), `bin05_randomized_rounding_beats_floor_capstone`, `noiseStayMatrix` ↔ `rhoAlpha^n` bridge |
| `MLWR/MultiRingFilter.lean` | 1,294 | `FilterCoordReflectInvariant`, `goodSecret_singleRingAcceptProb_eq_gridMean`, `advMLWEFiltered` (`0 ≤ … ≤ 1`), `filtered_search_mlwe_to_mlwr_prob_le`, `avoid25Filter` & `avoid25_n2_beats_direct_capstone` |
| `MLWR/TrustBoundary.lean` | 136 | `105` direct `assert_axioms` / `assert_computable` pins |
| `MLWR/CensusCheck.lean` | 6 | In-environment `assert_endpoint_census` default target |
| `MLWR/Meta/AxiomCheck.lean` | 513 | Axiom & computability verification macros |
| `MLWR/Meta/EndpointCensus.lean` | 137 | Endpoint census verifier |
| **Total** | **5,748** | **5,098 library + census LOC; 650 Meta LOC** |

---

## 3. Verification & Trust-Base Gates (`d0d7725`)

- `lake build --wfail`: **PASS** (`1,958` jobs, `0` warnings, `0` errors)
- `scripts/check_endpoint_census.sh`: **PASS** (`9/9` endpoint declarations directly pinned)
- `scripts/check_csimp_census.sh`: **PASS** (`0` `@[csimp]`)
- `scripts/check_no_umbrella_imports.sh`: **PASS** (`0` umbrella imports)
- `scripts/check_build_coverage.sh`: **PASS** (`2` default targets `["MLWR", "CensusCheck"]`; `10/10` modules covered)
- `scripts/check_pure_rat.sh`: **PASS** (`8/8` library modules pure-`ℚ`, zero `ℝ`/`rpow`/`native_decide`/`sorry`/`admit`/bespoke `axiom`/`unsafe`/`partial`/`opaque`/`@[extern]`/`@[implemented_by]`/`set_option linter`/`maxHeartbeats`)
- `scripts/check_meta_negative_tests.sh`: **PASS** (`6/6` forged-declaration snippets rejected with expected diagnostics)
- `uv run pytest -v`: **PASS** (`19/19` tests passing in `0.70s`, including `tests/test_phase2_crosscheck.py` exact `Fraction` cross-checks of every Lean literal and exhaustive 8,192-point `roundShift`/`roundNear` agreement)
- Style & docstrings: `0` missing docstrings, `0` lines `> 100` chars across library modules.
- Axiom footprint (`#print axioms`): every deliverable theorem reaches at most `[propext, Classical.choice, Quot.sound]`; choice-free definitions (`roundFloor`, `roundNear`, `intraBinOffset`, `noiseToInt`, `roundShift`, `T_floor`, `yStar_bin05_K8`, `isBadRes25`) pass `assert_computable` without `+choice`, and `roundShift_two_pow_sub_one_eq_roundNear` reaches only `[propext, Quot.sound]`.

---

## 4. Read-Only Committee Audit Verdicts

| Committee Member | Role | P0 (`55216dc`) Verdict | P0-Fix (`a830775`) + P1 (`d65bd49` → `d0d7725`) Verdict |
|---|---|---|---|
| **Claude Fable 5.2** | Read-only auditor (`plan` mode) | **GO** (`0` CRIT / `0` HIGH / `2` MED bridges M1–M2) | **ACCEPT** (`d65bd49`; all P0 items closed; noted `advMLWEFiltered` bad-secret wording fixed in `d0d7725`) |
| **Claude Opus 5.6** | Read-only auditor (`plan` mode, 3rd seat) | **GO** conditional on H1/H3 (`0` CRIT / `4` HIGH H1–H4) | **ACCEPT** (`d65bd49`; all P0 items closed & strictly generalized; M1–M3 & L5–L7 addressed in `d0d7725`) |
| **Gemini 4 Carbon** | Read-only auditor (`plan` mode) | **GO** (`0` CRIT / `0` HIGH / `2` MED bridges F1–F2) | `FIX-BEFORE-REPORT` on `d65bd49` (`P1-1` per-secret normalization) → **ACCEPT** on `d0d7725` (`0` CRIT / `0` HIGH / `0` MED) |
| **Codex GPT-6.3 Astra** | Original 3rd seat | **Declined scope** (refused cryptographic reduction audits; respected cleanly with zero workaround attempts, replaced by Claude Opus 5.6) | — |

---

## 5. Explicit Scope Disclosure (What Remains Open / Python-Only — Zero Silent Weakening)

No locked Lean statement was silently weakened; several theorems (`two_mem_span_X_sub_one`, `ker_epsHom_eq_span_X_sub_one`, `isUnit_iff_epsHom_eq_one`, `X_sub_one_pow_eq_two_mul_unit`, `two_mem_secretIdeal_of_isGoodSecret`, `parity_invisibility_rq_ideal`, `search_mlwe_to_mlwr_prob_le`, `pStay_pos_of_two_mul_le`, `cbd1_optimal_minEntropy_ge_one`, `single_ring_filter_renyi_lower_bound`, `single_ring_kernel_renyi_lower_bound_shift`, `kronecker_tensorization_floor`) are strictly *more general* than locked. The following items intentionally remain outside the Lean kernel surface:

1. **Concrete `n = 256` Path A DP table (`255.3`b at `c = 2^{-10}`, `m = 3`) & `1 / c` query-cost accounting:** Lean proves the general multi-ring reduction (`filtered_search_mlwe_to_mlwr_prob_le`), `avoid25Filter` reflection-invariance and positivity for all `n` and `τ`, and the exact `n = 2, τ = 1` gross beats-direct witness (`16134191/9483264 < (145/108)^2`). The `n = 256` exact DP evaluation and net `1 / c` query-complexity accounting remain in Python (`tests/test_phase1_verifications.py`, `scripts/probe_path_a_neon.py`).
2. **Concrete non-trivial `Z_* > 1` Kronecker 1D floor:** `kronecker_tensorization_floor` is proved in full generality for any `Z_* ≥ 0`; its in-tree concrete instantiation (`kronecker_tensorization_floor_bin05_K8`) discharges `h1d` at `Z_* = 1` (doubly-stochastic `W_bin05_K8`). Discharging a strict `Z_* > 1` 1D floor for sub-stochastic `noiseStayMatrix 8 1 cbd1` in Lean remains open.
3. **Strict uniqueness of `CBD₁` under `H_∞ ≥ 1`:** `cbd1_optimal_minEntropy_ge_one` certifies global optimality (`≤`); strict uniqueness (`=` iff `χ = cbd1`) is paper-only.
4. **Heuristic lattice security estimates & bit conversions:** ADPS16 Core-SVP (`162.4`b, `189.5`b, `439.8`b), Arora–Ge attack thresholds, and the `(4/3)λ + (1/3)·327` bit arithmetic are off-Lean Python derivations (`lab/lattice_hardness.py`).
5. **Randomized adversaries & search-to-decision reductions:** Lean models deterministic total adversaries (`advMLWR`, `advMLWE`, `advMLWEFiltered`); finite-coin randomized adversaries follow by adjoining the coin space to `Ω`.
