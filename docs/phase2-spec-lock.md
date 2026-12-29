# Phase 2 Locked Specification & Lean 4 Statement Shapes (P0 + P1)

**Purpose:** Pre-coding `fv-preflight` & `spec-fidelity-audit` contract locking the exact Lean 4 types, definitions, hypotheses, and theorem statement shapes for Phase 2 before any proof code is written. Every milestone commit is audited against this spec AND `docs/phase1-synthesis.md` §2–4.

---

## 0. Global Invariants (Non-Negotiable)

1. **100% Pure `ℚ`:** Zero `ℝ`, `Real`, `rpow`, `ENNReal`, `NNReal`, `Mathlib.Data.Real.*`, or `Mathlib.Analysis.*` anywhere in `MLWR/*.lean`. All probabilities, expectations, Rényi partition sums $\rho_\alpha$, and advantage bounds live strictly in `ℚ` with natural-number exponents `α : ℕ` (`2 ≤ α`).
2. **Minimal Trust Base:** Lean 4.35.0 kernel + Mathlib `v4.35.0` only. **Zero** `sorry`, `admit`, bespoke `axiom`, `native_decide`, `@[csimp]`, `@[extern]`, `@[implemented_by]`, `unsafe`, `partial`, `opaque`, `set_option linter.*`, `maxHeartbeats`, or umbrella imports (`import Mathlib` / `import Mathlib.Tactic`).
3. **Direct Census Pinning:** Every theorem matching the endpoint markers (`_prob_le`, `_measure_le`, `_probability_bound`, `_error_bound`, `_finite_security`, `_capstone`) AND every milestone theorem/definition is directly pinned in `MLWR/TrustBoundary.lean` via `assert_axioms` / `assert_computable` and checked by `MLWR/CensusCheck.lean` (`lake build --wfail`).
4. **Proof-Comment Style:** Every public and private declaration carries a docstring following `proof-comment-style` (plain claim first, concrete over abstract, bold role labels on milestones only, no private numbering like `§1` or `Step 4`, no tactic narration).
5. **No Silent Weakening:** If any locked statement cannot be proved as stated, report it explicitly as open rather than adding vacuous hypotheses or weakening the conclusion.

---

## 1. P0 Core Modules (Must Build 100% Green & Pass Committee Audit Before P1)

### 1.1 `MLWR/Power2Ring.lean` — Finite Chain Ring $R_{2^k} = \mathbb{Z}_{2^k}[x]/(x^n + 1)$

**Locked Definitions:**
- `abbrev Rq (n k : ℕ) : Type := AdjoinRoot (Polynomial.X ^ n + 1 : Polynomial (ZMod (2 ^ k)))` (Carbon Fix L3; `CommRing` instance is automatic from Mathlib).
- `noncomputable def coeffEquiv (n k : ℕ) (hn : 0 < n) : Rq n k ≃ₗ[ZMod (2 ^ k)] (Fin n → ZMod (2 ^ k))` (via `AdjoinRoot.powerBasis'` + `Polynomial.monic_X_pow_add_C`).
- `noncomputable def epsHom (n k : ℕ) (hk : 1 ≤ k) : Rq n k →+* ZMod 2` — evaluation at `1` modulo `2` (`sum_i coeff_i mod 2`).
- `noncomputable def secretIdeal (n k ℓ : ℕ) (s : Fin ℓ → Rq n k) : Ideal (Rq n k) := Ideal.span (Set.range s)`.
- `def isGoodSecret (n k ℓ : ℕ) (s : Fin ℓ → Rq n k) : Prop := ∃ j : Fin ℓ, s j ∉ Ideal.span {(2 : Rq n k)}`.

**Locked Theorems:**
1. **`epsHom_coeff_sum`** — `epsHom n k hk f = ∑ i : Fin n, ZMod.castHom ... (coeffEquiv n k hn f i)` (bridges algebraic `AdjoinRoot` hom to coordinate sum mod 2).
2. **`isUnit_iff_epsHom_eq_one`** (`n = 2 ^ r`, `1 ≤ k`): `IsUnit f ↔ epsHom (2 ^ r) k hk f = 1`.
3. **`X_sub_one_pow_eq_two_mul_unit`** (`n = 2 ^ r`, `1 ≤ k`): `∃ u : Rq (2 ^ r) k, IsUnit u ∧ (AdjoinRoot.root _ - 1) ^ (2 ^ r) = 2 * u`.
4. **`two_mem_span_X_sub_one`** and **`ker_epsHom_eq_span_X_sub_one`** (`n = 2 ^ r`, `1 ≤ k`): `(2 : Rq (2 ^ r) k) ∈ Ideal.span {AdjoinRoot.root _ - 1}` and `RingHom.ker (epsHom (2 ^ r) k hk) = Ideal.span {AdjoinRoot.root _ - 1}`.
5. **`two_mem_secretIdeal_of_isGoodSecret`** (`Corollary 1.3'`, `n = 2 ^ r`, `1 ≤ k`):
   `isGoodSecret (2 ^ r) k ℓ s → Ideal.span {(2 : Rq (2 ^ r) k)} ≤ secretIdeal (2 ^ r) k ℓ s`.
   *(Exact proof route: in a local ring with principal nilpotent maximal ideal `(π)` and `π ^ n = 2 * u`, any `s_j ∉ (2)` has `π`-adic valuation `v < n`, hence `2 ∈ (π ^ n) ≤ (π ^ v) = (s_j) ≤ I_s`.)*

---

### 1.2 `MLWR/ParityInvisibility.lean` — Ideal Pushforward & Generalized Reflection-Symmetric Parity-Invisibility

**Locked Definitions:**
- Rounding in `ZMod (K * p)` (Carbon Fix L4):
  - `def roundFloor (K p : ℕ) (z : ZMod (K * p)) : ZMod p := ((z.val / K : ℕ) : ZMod p)`
  - `def roundNear (K p : ℕ) (z : ZMod (K * p)) : ZMod p := roundFloor K p (z + ((K / 2 : ℕ) : ZMod (K * p)))`
  - `def intraBinOffset (K p : ℕ) (z : ZMod (K * p)) : ZMod K := (z.val % K : ℕ)` (equivalently `ZMod.castHom (dvd_mul_right K p) (ZMod K) z`).
- Coordinatewise reflection invariance for any `F : (Fin n → ZMod K) → ℚ` (unifying Path B1 product functions AND Path A non-product reflection-symmetric filters `avoid {2, 5}`!):
  - `def CoordReflectInvariant (K n : ℕ) (F : (Fin n → ZMod K) → ℚ) : Prop := ∀ (i : Fin n) (r : Fin n → ZMod K), F (Function.update r i (-(r i) - 1)) = F r`
    *(Note: `-(r i) - 1` in `ZMod K` is `K - 1 - r_i`!)*
- Exact uniform finite expectation over a `Finset`:
  - `def finsetAvg {α : Type*} (S : Finset α) (f : α → ℚ) : ℚ := (∑ x ∈ S, f x) / (S.card : ℚ)`.

**Locked Theorems:**
1. **`inner_prod_pushforward_uniform`** (`Lemma 1.4`): For any finite additive group hom `φ : A →+ B`, pushing forward the uniform average on `A` equals the uniform average on `φ.range`:
   `(∑ a : A, f (φ a)) / (Fintype.card A : ℚ) = (∑ b ∈ φ.range, f b) / (φ.range.card : ℚ)` (exact fiber-counting in `ℚ`, zero `PMF` overhead!).
2. **`modK_ideal_contains_two`** (`Lemma 1.5`): If `Ideal.span {(2 : Rq n k)} ≤ I`, then the coordinatewise mod-`K` image `J = π_K(I) ≤ (Fin n → ZMod K)` satisfies `∀ r, (fun i => 2 * r i) ∈ J` (i.e., `2 • (Fin n → ZMod K) ≤ J`).
3. **`parity_invisibility_general`** (`Generalized Lemma 1.6 / Theorem A.4`): For even `K` (`2 ∣ K`, `0 < K`), any additive subgroup `J : AddSubgroup (Fin n → ZMod K)` containing `2 • ⊤`, any coset shift `c : Fin n → ZMod K`, and any `CoordReflectInvariant K n F`:
   `finsetAvg (J.toFinset.map ⟨(c + ·), ...⟩) F = (∑ r : Fin n → ZMod K, F r) / ((Fintype.card (Fin n → ZMod K)) : ℚ)`.
4. **`parity_invisibility_prod`** (Product Corollary): For any `f : ZMod K → ℚ` with `∀ r, f (-r - 1) = f r`, `F r := ∏ i, f (r i)` is `CoordReflectInvariant`, hence
   `finsetAvg (coset c J) (fun r => ∏ i, f (r i)) = ((∑ t : ZMod K, f t) / (K : ℚ)) ^ n`.
5. **`parity_invisibility_rq_ideal`**: Combining `Power2Ring.two_mem_secretIdeal_of_isGoodSecret` + `inner_prod_pushforward_uniform` + `parity_invisibility_general`: for every `s` satisfying `isGoodSecret (2 ^ r) k ℓ s` and every `CoordReflectInvariant K (2 ^ r) F` (and arbitrary coset shift `c`, covering both floor and nearest rounding!),
   `(∑ a : Fin ℓ → Rq (2 ^ r) k, F (fun i => modK (coeffEquiv ... (∑ j, a j * s j) i) + c i)) / |Rq^ℓ| = (∑ r : Fin (2 ^ r) → ZMod K, F r) / K ^ (2 ^ r)`.

---

### 1.3 `MLWR/SearchReduction.lean` — All-Rational Theorem B1, `CBD_1` Optimality, & Concrete Capstones

**Locked Definitions:**
- Finite discrete noise distribution `NoisePMF (B : ℕ)` on `Fin (2 * B + 1)` (representing integers `-B .. B` via `noiseToInt (i : Fin (2 * B + 1)) : ℤ := (i : ℤ) - B`):
  - `prob : Fin (2 * B + 1) → ℚ`, `hnonneg : ∀ i, 0 ≤ prob i`, `hsum : ∑ i, prob i = 1`, `hsym : ∀ i, prob (Fin.rev i) = prob i`.
- Stay probability:
  - `def pStay (K B : ℕ) (χ : NoisePMF B) (r : Fin K) : ℚ := ∑ i : Fin (2 * B + 1), if 0 ≤ (r : ℤ) + noiseToInt i ∧ (r : ℤ) + noiseToInt i < K then χ.prob i else 0`.
- Per-coordinate Rényi partition sum (integer `α ≥ 2`, pure `ℚ`!):
  - `def rhoAlpha (K B α : ℕ) (χ : NoisePMF B) : ℚ := (∑ r : Fin K, (pStay K B χ r)⁻¹ ^ (α - 1)) / (K : ℚ)`.
- Explicit sample-preserving reduction `roundAdv`:
  - Given deterministic `A : (Fin m → (Fin ℓ → Rq n k) × (Fin n → ZMod (2 ^ (k - κ)))) → (Fin ℓ → Rq n k)`, `roundAdv A` rounds each noisy sample `b_i` via `roundShift k κ c` (bridged to `roundFloor` at `c = 0` and `roundNear` at `c = 2 ^ (κ - 1)`) and feeds `(a, y)` to `A` — **plain computable `def` pinned `assert_computable`** (`fv-preflight` §3!). Bounds for finite-coin randomized adversaries follow from the same `holder_rat_restricted` proof by adjoining the coin space to `Ω`.
- Exact rational Search-MLWR and Search-MLWE winning probabilities (`advMLWR`, `advMLWE`) over finite secret distribution `ψ : SecretPMF n k ℓ` (`0 ≤ ψ.prob s`, `∑ s, ψ.prob s = 1`), and bad-secret mass:
  - `def pBad (n k ℓ : ℕ) (ψ : SecretPMF n k ℓ) : ℚ := ∑ s : Fin ℓ → Rq n k, if ¬ isGoodSecret n k ℓ s then ψ.prob s else 0`.

**Locked Theorems (including ALL Round 2 fixes!):**
1. **`pStay_pos_of_two_mul_le`** (**Neon Round 2 Fix!**): Assuming `2 * B ≤ K` and symmetric `χ`, `∀ r : Fin K, (1 + χ.prob ⟨B, _⟩) / 2 ≤ pStay K B χ r ∧ 0 < pStay K B χ r` (in particular `1 / 2 ≤ pStay K B χ r`). *(Also `pStay_ge_half_one_add_zero` and `pStay_pos_of_zero_pos` requiring only `0 < χ(0)`.)*
2. **`pStay_reflect_symm`**: For symmetric `χ`, `pStay K B χ (Fin.rev r) = pStay K B χ r`.
3. **Rounding & Wrap-Around Bridges (`roundFloor_add_int_eq_iff`, `roundNear_add_int_eq_iff`, `roundShift_eq_roundFloor`, `roundShift_two_pow_sub_one_eq_roundNear`, `roundShift_add_int_eq_of_stay`, `pStay_eq_roundShift_stayProb`):**
   - `roundShift` coincides with `roundFloor` at `c = 0` and `roundNear` at `c = 2 ^ (κ - 1)` (`1 ≤ κ ≤ k`).
   - Under `κ < k`, `B < 2 ^ κ`, `pStay (2 ^ κ) B χ offset` equals the exact probability that adding `χ`-noise leaves `roundShift k κ c` unchanged.
4. **`holder_rat_restricted`** (**Carbon Fixes L1 + L2!**): Pure-`ℚ` discrete Jensen (zero `ℝ`, zero `rpow`, zero division by `P(G)`!):
   For finite `Ω`, `P Q : Ω → ℚ` nonnegative, `P ≪ Q` on `G`, integer `2 ≤ α`, and any `E ⊆ G`:
   `(∑ x ∈ E, P x) ^ α ≤ (∑ x ∈ G, P x ^ α * (Q x)⁻¹ ^ (α - 1)) * (∑ x ∈ E, Q x) ^ (α - 1)`.
5. **`search_mlwe_to_mlwr_prob_le`** (**Milestone Theorem B1** — directly pinned!):
   For `n = 2 ^ r`, `q = 2 ^ k`, `K = 2 ^ κ`, `p = 2 ^ (k - κ)` (`1 ≤ κ ≤ k`), symmetric `χ : NoisePMF B` with `∀ offset, 0 < pStay (2 ^ κ) B χ offset` (discharged by `2 * B ≤ 2 ^ κ` in `search_mlwe_to_mlwr_prob_le_of_two_mul_le`), arbitrary `ψ : SecretPMF (2 ^ r) k ℓ`, integer `2 ≤ α`, arbitrary deterministic adversary `A`, and `roundAdv` (both floor and nearest rounding):
   `(max 0 (advMLWR ψ c A - pBad ψ)) ^ α ≤ (rhoAlpha K B α χ) ^ (2 ^ r * m) * (advMLWE ψ χ (roundAdv c A)) ^ (α - 1)`.
6. **`pBad_eq_two_pow_neg_of_even_half`** (**Carbon Prop R.1 Fix!**): For any product secret distribution whose single-coordinate even probability equals `1 / 2` (including every `CBD_η`, proved concretely in `pBad_cbd1_eq` and `pBad_cbd4_eq`!), `pBad ψ = (1 / 2 : ℚ) ^ (n * ℓ)` (which is `2 ^ (-768)` for Kopis-768, **NOT** `2 ^ (-771)`!).
7. **`cbd1_optimal_minEntropy_ge_one`** (Path B1 Noise-Shape Optimality): For every `K ≥ 4`, integer `α : ℕ`, and symmetric noise `χ` on `{-B..B}` with `2 * B ≤ K` and `∀ i, χ.prob i ≤ 1 / 2` (`H_∞(χ) ≥ 1`), `rhoAlpha K 1 α cbd1 ≤ rhoAlpha K B α χ` (global optimality `≤`; uniqueness is paper-only).
8. **Concrete Deployed Capstones (pure `norm_num`, ZERO `native_decide`!):**
   - `rho4_cbd1_K8_eq`: `rhoAlpha 8 1 4 cbd1 = 145 / 108`.
   - `kopis768_pk_search_mlwr_capstone`: Deployed literals (`n = 256, ℓ = 3, k = 13, κ = 3, m = 3, α = 4`, **`CBD_4` secret + `CBD_1` MLWE noise**), certifying `pBad = (1/2)^768`, `rhoAlpha 8 1 4 cbd1 = 145/108`, and `(max 0 (advMLWR - (1/2)^768))^4 ≤ 2^327 * advMLWE^3` via `(145/108)^256 ≤ 2^109` and `(145/108)^768 ≤ 2^327` (off-Lean arithmetic `(4/3)*128 + (1/3)*327 = 279.67`b / exact `279.5`b required Search-MLWE at `λ = 128`).
   - `kopis_rank7_K8_search_mlwr_capstone` & `kopis_rank8_K8_search_mlwr_capstone`: Deployed literals (`CBD_4` secret + `CBD_1` MLWE noise) for `ℓ = 7` (`N = 1792`, `2^763`, classical non-vacuous) and `ℓ = 8` (`N = 2048`, `2^872`, post-quantum non-vacuous).

---

### 1.4 `MLWR/Barriers.lean` — Companion Single-Ring Barrier Theorems (Pure `ℚ`)

**Modeling Side-Conditions:** Because rational division satisfies `0⁻¹ = 0`, all `filterZAlpha` / `kernelZAlphaShift` lower bounds carry explicit positivity preconditions (`0 < stayMass W₁ g r` / `0 < kernelStayMassShift W₁ T yStar r`, and `0 ≤ Zstar` in `kronecker_tensorization_floor`). For shift-equivariant `b mod K`-only kernels over `ZMod (K * p)` with `diam(supp(χ)) < K` (unique wrap per `(r, b)` collision), the wrap-aware target `yStar : (Fin n → Fin K) → (Fin n → Fin K) → Y` captures the exact wrap shift.

**Locked Theorems (all directly pinned!):**
1. **`single_ring_filter_renyi_lower_bound` & `single_ring_filter_rhoAlpha_lower_bound`** (**Neon Theorem 3 — Floor-Rounding Barrier & `rhoAlpha` Bridge**):
   - Abstract matrix form: `(gridMean g) ^ (α - 1) * filterZAlpha W₁ α (fun _ => 1) ≤ filterZAlpha W₁ α g`.
   - `NoisePMF` bridge (`noiseStayMatrix`, `filterZAlpha_noiseStayMatrix_one_eq_rhoAlpha_pow`): `(gridMean g) ^ (α - 1) * (rhoAlpha K B α χ) ^ n ≤ filterZAlpha (noiseStayMatrix K B χ) α g`.
2. **`single_ring_kernel_renyi_lower_bound_shift` & `single_ring_kernel_renyi_lower_bound`** (**Neon Theorem 3 — Loophole-Free Generalized Stochastic Completion**):
   For *any* sub-stochastic kernel `T` with `∑_y T(b, y) ≤ 1`, positive mean `c > 0`, and positive staying mass everywhere, the explicit computable completion `completeKernel T yFloor` (`∑_y P̃(b, y) = 1`) satisfies `c ^ (α - 1) * kernelZAlphaShift W₁ α (completeKernel T yFloor) yStar ≤ kernelZAlphaShift W₁ α T yStar`.
3. **`kronecker_tensorization_floor` & `kronecker_tensorization_floor_bin05_K8`** (**Carbon Theorem A.1**):
   For any nonnegative joint filter `G : (Fin n → Fin K) → ℚ` with sum `K ^ n` (mean `1`), positive staying mass everywhere, and 1D optimal floor `0 ≤ Z_*`, `Z_* ^ n ≤ filterZAlpha W₁ α G` (with concrete non-vacuity instantiation on doubly-stochastic `W_bin05_K8`, `α = 2`, `Z_* = 1`).
4. **`bin05_randomized_rounding_beats_floor_capstone`**: Concrete `norm_num` witness at `K = 8, α = 2` showing zero-rejection randomized boundary rounding `T_rand` on `Bin(0.5)` achieves `Z_2 = 13 / 12 < 9 / 8 = Z_2(T_floor)` (`c = 1`), formally certifying why Neon Theorem 3's stochastic-kernel completion is strictly necessary!

---

## 2. P1 Optional Extension (ONLY After P0 Builds Green & Passes Committee Audit)

### 2.1 `MLWR/MultiRingFilter.lean` — Path A Non-Pointwise Multi-Ring Dominating-Set Reduction

- Plugs any coordinatewise reflection-invariant acceptance filter `g : (Fin n → Fin K) → ℚ` (`FilterCoordReflectInvariant K n g`, `0 ≤ g b`, `0 < gridMean g`, positive `stayMass`) into `MLWR/ParityInvisibility.lean` (`parity_invisibility_rq_ideal`), `MLWR/SearchReduction.lean` (`holder_rat_restricted`, `roundAdv`), and `MLWR/Barriers.lean` (`noiseStayMatrix`, `filterZAlpha`).
- **Locked Theorems (all directly pinned!):**
  1. `stayMass_noiseStayMatrix_reflect_symm` & `filterRenyiIntegrand_coordReflectInvariant`: reflection symmetry of `g` and `χ` lifts through `noiseStayMatrix` to the Rényi-`α` integrand on `Fin n → ZMod K`.
  2. `goodSecret_singleRingAcceptProb_eq_gridMean`: every good secret accepts a single noisy MLWE ring sample with exact marginal probability `gridMean g` (zero bits lost on `s ∈ 𝔪^v \ (2)`).
  3. **`advMLWEFiltered_nonneg`, `advMLWEFiltered_le_one`, & `filtered_search_mlwe_to_mlwr_prob_le`**: `advMLWEFiltered` normalizes per-secret by `(singleRingAcceptProb ... s) ^ m` (modeling idealized sequential per-ring rejection sampling with expected `m / gridMean g` queries on good secrets, satisfying `0 ≤ advMLWEFiltered ≤ 1` for every nonnegative `g`, and directly consuming `goodSecret_singleRingAcceptProb_eq_gridMean`), yielding the exact pure-`ℚ` multi-ring reduction `(max 0 (advMLWR - pBad)) ^ α ≤ (filterZAlpha (noiseStayMatrix (2 ^ κ) B χ) α g) ^ m * (advMLWEFiltered (roundAdv c A)) ^ (α - 1)`.
  4. **`avoid25Filter_reflect_invariant`** & **`avoid25_search_mlwe_to_mlwr_prob_le`**: concrete computable non-product filter `avoid25Filter τ` on `Fin n → Fin 8` (`isBadRes25`, `avoid25Count`), proving reflection invariance, `0 < gridMean`, `0 < stayMass` (via dominating set `{0, 1, 3, 4, 6, 7}`), and instantiating the filtered reduction at `K = 8, B = 1, χ = cbd1`.
  5. **`avoid25_n2_beats_direct_capstone`**: concrete pure-`ℚ` `norm_num` witness at `n = 2, K = 8, B = 1, χ = cbd1, α = 4, τ = 1` certifying `gridMean = 15 / 16`, `0 < stayMass`, and `filterZAlpha = 16134191 / 9483264 < (rhoAlpha 8 1 4 cbd1) ^ 2` (`21025 / 11664`, gross per-ring divergence; query-complexity `1 / c` accounting and the `n = 256, c = 2^{-10}` `255.3`b numerical DP evaluation remain in Python `tests/test_phase1_verifications.py`).

---

## 3. Track B Extension — Re-Parameterized MLWE-Reducible `Kopis-1280` / `Xiphos-1280`

**Canonical Parameters (locked identically across `mlwr-reductions` and `xiphos-fv`):**
- Ring degree `n = 256` (`r = 8`), module rank `ℓ = 5` (`d = 1280`), native 16-bit modulus `logQ = 16` (`q = 2^16 = 65536`), compressed modulus `logP = 10` (`p = 2^10 = 1024`, rounding width `K = 64 = 2^6`, `h1 = 32`), message modulus `logT = 6` (`T = 2^6 = 64`, `h2 = 280`), secret distribution `CBD_2` (`η = 2`, written `CBD_4` / `μ = 4` in `xiphos-fv` coin-count notation — identical law `C(4, k)/16` on `{-2..2}`, `σ_s = 1.0`), `divLen = 11`, `skSize = 32`, `pkSize = 1632`, `ctSize = 1792`.
- **Honest Security Scope & Margin Definitions:**
  - `CBD₁` Search-MLWE Core-SVP hardness (`estimate_mlwe_hardness(1280, 2^16, N, CBD₁, σ_s = 1.0)`): `λ_MLWE = 231.0`b classical / `209.6`b quantum (`β = 791`).
  - Given Lean bound `advMLWR^α ≤ 2^L · advMLWE^(α-1)`, **Search-MLWR achieved bits** are `λ_MLWR = ((α-1)·λ_MLWE - L)/α` (with **MLWR margin** `λ_MLWR - 128`), and **MLWE headroom** for 128-bit Search-MLWR is `λ_MLWE - (α·128 + L)/(α-1) = (α/(α-1))·(λ_MLWR - 128)`:
    - Single PK (`m = 5, N = 1280, α = 6, 2^177`): **`163.0`b cl / `145.2`b q** Search-MLWR (**`+35.0`b cl / `+17.2`b q** MLWR margin; **`+42.0`b cl / `+20.6`b q** MLWE headroom) — post-quantum `≥ 128`-bit.
    - 6-sample uniform-regressor proxy (`m = 6, N = 1536, α = 6, 2^213`): **`157.0`b cl / `139.2`b q** Search-MLWR (**`+29.0`b cl / `+11.2`b q** MLWR margin; **`+34.8`b cl / `+13.4`b q** MLWE headroom) — post-quantum `≥ 128`-bit (note: a real ciphertext's 6th component `cm` uses compressed `b ∈ R_p^5`, `p → T` rounding, and the message rather than a uniform `R_q → R_p` row).
    - 10-sample uniform-regressor proxy (`m = 10, N = 2560, α = 4, 2^155`, modeling two diversified public keys sharing `s`): **`134.5`b cl / `118.5`b q** Search-MLWR (**`+6.5`b cl / `−9.5`b q** MLWR margin; **`+8.7`b cl / `−12.7`b q** MLWE headroom) — **classical-only `≥ 128`-bit (not post-quantum 128-bit)**.
  - **Multi-key & Decision scope:** Theorem B1 covers single-secret uniform-regressor `R_q → R_p` sample budgets (`m = 5, 6, 10`) and is **vacuous at Xiphos's `M = 10^6` diversified keys** (`1.28 · 10^9` scalar samples). Multi-key key recovery at `M = 10^6`, IND-CCA2, and Unlinkability in `xiphos-fv` remain grounded in **Decision-MLWR** (`327.3`b cl / `297.1`b q, `β = 1121`).
  - **DFR scope:** Conditional on `KopisDfrIndependenceAssumption`, `Xiphos.Kopis.DFR` proves fixed-message single-key `DFR ≤ 2^-198` (`≤ 2^-206` single-coeff; exact 2560-fold discrete convolution in the independent-uniform model is `≈ 2^-205.6`) and fixed-message `10^6`-key union bound `≤ 2^-178`. No published multi-key `pkeMaxKeyDfr` figure exists for Kopis-1280; the `δ_1280 = 2^-198` target used in `UnifiedROM`/`Capstones`/`QROMBounds` is a hypothetical external assumption (`hDFR`).

### 3.1 `MLWR/Kopis1280.lean` (in `mlwr-reductions`, pure `ℚ`)
- `cbd2 : NoisePMF 2` (`1/16, 4/16, 6/16, 4/16, 1/16`), `cbd2CoeffPMF_even_half`, `pBad_cbd2_eq` (`pBad = (1/2) ^ (n * ℓ)`).
- `rho6_cbd1_K64_eq`: `rhoAlpha 64 1 6 cbd1 = 8557 / 7776`; `rho4_cbd1_K64_eq`: `rhoAlpha 64 1 4 cbd1 = 901 / 864`.
- Pure `norm_num` power bounds: `(8557/7776)^1280 ≤ 2^177`, `(8557/7776)^1536 ≤ 2^213`, `(901/864)^2560 ≤ 2^155`.
- Concrete capstones (all directly pinned in `MLWR/TrustBoundary.lean`):
  1. `kopis1280_pk_search_mlwr_capstone` (`n=256, k=16, κ=6, ℓ=5, m=5, α=6`, `CBD_2` secret, `CBD_1` noise, `pBad = (1/2)^1280`, `≤ 2^177 * advMLWE^5`).
  2. `kopis1280_ct_search_mlwr_capstone` (`m=6` uniform-regressor proxy, `N=1536, α=6`, `≤ 2^213 * advMLWE^5`).
  3. `kopis1280_pk_ct_search_mlwr_capstone` (`m=10` uniform-regressor proxy / 2 diversified keys, `N=2560, α=4`, `≤ 2^155 * advMLWE^3`).

### 3.2 `xiphos1280Params` & Capstones (in `xiphos-fv` branch `feat/kopis-1280`)
- Mirrors every `xiphos1024` Lean instantiation across `Params`, `Kopis/{Serialize,Spread,DFR,Bridge}`, `Leakage/Stage1CT`, `Security/{QROMBounds,UnifiedROM}`, `Capstones`, `QROM/Capstones`, `Meta/InhabitanceTests`, `TrustedDefs`, and `TrustBoundary` (excluding `Fixtures/RustVectors.lean`, since Kopis-1280 has no upstream Rust reference implementation yet) — all CI gates green.
