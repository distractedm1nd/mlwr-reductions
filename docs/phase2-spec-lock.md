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
- `noncomputable def coeffEquiv (n k : ℕ) (hn : 0 < n) : Rq n k ≃ₗ[ZMod (2 ^ k)] (Fin n → ZMod (2 ^ k))` (via `AdjoinRoot.powerBasis` + `Polynomial.monic_X_pow_add_C`).
- `def epsHom (n k : ℕ) (hk : 1 ≤ k) : Rq n k →+* ZMod 2` — evaluation at `1` modulo `2` (`sum_i coeff_i mod 2`).
- `def secretIdeal (n k ℓ : ℕ) (s : Fin ℓ → Rq n k) : Ideal (Rq n k) := Ideal.span (Set.range s)`.
- `def isGoodSecret (n k ℓ : ℕ) (s : Fin ℓ → Rq n k) : Prop := ∃ j : Fin ℓ, s j ∉ Ideal.span {(2 : Rq n k)}`.

**Locked Theorems:**
1. **`epsHom_coeff_sum`** — `epsHom n k hk f = ∑ i : Fin n, ZMod.castHom ... (coeffEquiv n k hn f i)` (bridges algebraic `AdjoinRoot` hom to coordinate sum mod 2).
2. **`isUnit_iff_epsHom_eq_one`** (power-of-two `n = 2 ^ r`, `1 ≤ k`): `IsUnit f ↔ epsHom n k hk f = 1`.
3. **`X_sub_one_pow_eq_two_mul_unit`** (`n = 2 ^ r`, `r ≥ 1`, `1 ≤ k`): `∃ u : Rq (2 ^ r) k, IsUnit u ∧ (AdjoinRoot.root _ - 1) ^ (2 ^ r) = 2 * u`.
4. **`two_mem_span_X_sub_one`** (`n = 2 ^ r`, `r ≥ 1`, `1 ≤ k`): `(2 : Rq (2 ^ r) k) ∈ Ideal.span {AdjoinRoot.root _ - 1}` and `RingHom.ker (epsHom (2 ^ r) k hk) = Ideal.span {AdjoinRoot.root _ - 1}`.
5. **`two_mem_secretIdeal_of_isGoodSecret`** (`Corollary 1.3'`, `n = 2 ^ r`, `r ≥ 1`, `1 ≤ k`):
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
- Finite discrete noise distribution `NoisePMF (B : ℕ)` on `Fin (2 * B + 1)` (representing integers `-B .. B` via `toInt (i : Fin (2 * B + 1)) : ℤ := (i : ℤ) - B`):
  - `prob : Fin (2 * B + 1) → ℚ`, `hnonneg : ∀ i, 0 ≤ prob i`, `hsum : ∑ i, prob i = 1`, `hsym : ∀ i, prob (Fin.rev i) = prob i`.
- Stay probability:
  - `def pStay (K B : ℕ) (χ : NoisePMF B) (r : Fin K) : ℚ := ∑ i : Fin (2 * B + 1), if 0 ≤ (r : ℤ) + toInt i ∧ (r : ℤ) + toInt i < K then χ.prob i else 0`.
- Per-coordinate Rényi partition sum (integer `α ≥ 2`, pure `ℚ`!):
  - `def rhoAlpha (K B α : ℕ) (χ : NoisePMF B) : ℚ := (∑ r : Fin K, (pStay K B χ r)⁻¹ ^ (α - 1)) / (K : ℚ)`.
- Explicit sample-preserving reduction `roundAdv`:
  - Given `A : (Fin m → (Fin ℓ → Rq n k) × (Fin n → ZMod p)) → (Fin ℓ → Rq n k)`, `roundAdv A` rounds each noisy sample `b_i` via `roundFloor` (or `roundNear` with shift `c`) and feeds `(a, y)` to `A` — **plain computable `def` pinned `assert_computable`** (`fv-preflight` §3!).
- Exact rational Search-MLWR and Search-MLWE winning probabilities (`advMLWR`, `advMLWE`) over finite secret distribution `ψ : (Fin ℓ → Rq n k) → ℚ` (`0 ≤ ψ s`, `∑ s, ψ s = 1`), and bad-secret mass:
  - `def pBad (n k ℓ : ℕ) (ψ : SecretPMF n k ℓ) : ℚ := ∑ s : Fin ℓ → Rq n k, if ¬ isGoodSecret n k ℓ s then ψ.prob s else 0`.

**Locked Theorems (including ALL Round 2 fixes!):**
1. **`pStay_pos_of_two_mul_le`** (**Neon Round 2 Fix!**): Assuming `2 * B ≤ K` (`0 < K`) and symmetric `χ`, `∀ r : Fin K, 1 / 2 ≤ pStay K B χ r` (hence `0 < pStay K B χ r`). *(Also prove the sharper `pStay K B χ r ≥ (1 + χ(0)) / 2` under `2 * B ≤ K`, and an alternative positivity lemma `pStay_pos_of_zero_pos` requiring only `0 < χ(0)` and `B < K`!)*
2. **`pStay_reflect_symm`**: For symmetric `χ`, `pStay K B χ (Fin.rev r) = pStay K B χ r`.
3. **`pStay_eq_stayProb_modQ`** (Wrap-around bridge): Assuming `B < K`, `2 ≤ p`, `q = K * p`: for any `x : ZMod (K * p)` and `e ∈ [-B, B]`, `roundFloor K p (x + e) = roundFloor K p x ↔ 0 ≤ (x.val % K : ℤ) + e ∧ (x.val % K : ℤ) + e < K` (and same for `roundNear` via `x + K/2`).
4. **`holder_rat_restricted`** (**Carbon Fixes L1 + L2!**): Pure-`ℚ` discrete Jensen (zero `ℝ`, zero `rpow`, zero division by `P(G)`!):
   For finite `Ω`, `P Q : Ω → ℚ` nonnegative, `P ≪ Q` on `G`, integer `2 ≤ α`, and any `E ⊆ G`:
   `(∑ x ∈ E, P x) ^ α ≤ (∑ x ∈ G, P x ^ α * (Q x)⁻¹ ^ (α - 1)) * (∑ x ∈ E, Q x) ^ (α - 1)`.
5. **`search_mlwe_to_mlwr_prob_le`** (**Milestone Theorem B1** — directly pinned!):
   For `n = 2 ^ r` (`r ≥ 1`), `q = 2 ^ k`, `K = 2 ^ κ`, `p = 2 ^ (k - κ)` (`1 ≤ κ < k`), symmetric `χ : NoisePMF B` with `2 * B ≤ K` (or `B < K ∧ 0 < χ.prob zero`), arbitrary `ψ : SecretPMF (2 ^ r) k ℓ`, integer `2 ≤ α`, arbitrary adversary `A`, and `roundAdv` (both floor and nearest rounding):
   `(max 0 (advMLWR ψ A - pBad ψ)) ^ α ≤ (rhoAlpha K B α χ) ^ (2 ^ r * m) * (advMLWE ψ χ (roundAdv A)) ^ (α - 1)`.
6. **`pBad_eq_two_pow_neg_of_even_half`** (**Carbon Prop R.1 Fix!**): For any product secret distribution whose single-coordinate even probability equals `1 / 2` (including every `CBD_η`, proved concretely for `CBD_1` and `CBD_4`!), `pBad ψ = (1 / 2 : ℚ) ^ (n * ℓ)` (which is `2 ^ (-768)` for Kopis-768, **NOT** `2 ^ (-771)`!).
7. **`cbd1_optimal_minEntropy_ge_one`** (Path B1 Noise-Shape Optimality): For every `K ≥ 4`, integer `α ≥ 2`, and symmetric noise `χ` on `{-B..B}` with `2 * B ≤ K` and `∀ i, χ.prob i ≤ 1 / 2` (`H_∞(χ) ≥ 1`), `rhoAlpha K 1 α cbd1 ≤ rhoAlpha K B α χ`.
8. **Concrete Deployed Capstones (pure `norm_num`, ZERO `native_decide`!):**
   - `rho4_cbd1_K8_eq`: `rhoAlpha 8 1 4 cbd1 = 145 / 108`.
   - `kopis768_pk_search_mlwr_capstone`: Deployed literals (`n = 256, ℓ = 3, k = 13, κ = 3, m = 3, α = 4`, `CBD_1`), certifying `(rhoAlpha 8 1 4 cbd1) ^ 768 ≤ 2 ^ 109` (actually exact `145/108` bound: `279.5`b required Search-MLWE at `λ = 128`, with exact integer upper bound on `(145/108)^768 < 2^327`, since `(4/3)*128 + (1/3)*327 = 170.67 + 109 = 279.67`b — verified by `norm_num`!).
   - `kopis_rank7_K8_search_mlwr_capstone` & `kopis_rank8_K8_search_mlwr_capstone`: Deployed literals for `ℓ = 7` (`N = 1792`, classical non-vacuous) and `ℓ = 8` (`N = 2048`, post-quantum non-vacuous).

---

### 1.4 `MLWR/Barriers.lean` — Companion Single-Ring Barrier Theorems (Pure `ℚ`)

**Locked Theorems (both directly pinned!):**
1. **`single_ring_filter_renyi_lower_bound`** (**Neon Theorem 3 — Loophole-Free Generalized Single-Ring Lower Bound**):
   For any sub-stochastic kernel `T : ZMod K^n → ZMod p^n → ℚ` (or single-ring acceptance filter `g : (Fin n → ZMod K) → ℚ` with `0 ≤ g b ≤ 1` and acceptance rate `c = finsetAvg univ g > 0`), integer `α ≥ 2`:
   - Floor-rounding version: `(∑ r, (c / M_g r) ^ (α - 1)) / K^n ≥ c ^ (α - 1) * (rhoAlpha K B α χ) ^ n` (equivalently in multiplicative Rényi form: `Z_α(P_LWR ‖ Q_g) ≥ c ^ (α - 1) * Z_α(P_LWR ‖ Q_direct)`).
   - Generalized stochastic-completion version (`Neon Theorem 3`): For *any* sub-stochastic kernel `T` with `∑_y T(b, y) = g(b) ≤ 1` and mean `c > 0`, there exists a full stochastic completion `P̃` (`∑_y P̃(b, y) = 1`) such that `Z_α(P_LWR ‖ Q_T) ≥ c ^ (α - 1) * Z_α(P_LWR ‖ Q_P̃)`.
2. **`kronecker_tensorization_floor`** (**Carbon Theorem A.1**):
   For any nonnegative joint filter `G : (Fin n → ZMod K) → ℚ` with mean `1`, integer `α ≥ 2`, and 1D optimal floor `Z_*` (`∀ g₁ : ZMod K → ℚ, mean g₁ = 1 → (∀ r, 0 < (W₁ g₁) r) → Z_* ≤ Z_α^{(1)}(g₁)`):
   `Z_α^{(n)}(G) ≥ Z_* ^ n` (proved cleanly by induction on `n` via Carbon's 5-line conditioning/convexity decomposition, pure `ℚ`!).
3. **`bin05_randomized_rounding_beats_floor_capstone`**: Concrete `norm_num` witness at `K = 8, α = 2` showing randomized boundary rounding `F*` on `Bin(0.5)` achieves `Z_2 = 13 / 12 < 9 / 8 = Z_2(floor)` (`c = 1`), formally certifying why Neon Theorem 3's stochastic-kernel completion is strictly necessary!

---

## 2. P1 Optional Extension (ONLY After P0 Builds Green & Passes Committee Audit)

### 2.1 `MLWR/MultiRingFilter.lean` — Path A Non-Pointwise Multi-Ring Dominating-Set Reduction

- Plugs any coordinatewise reflection-invariant acceptance filter `g : (Fin n → ZMod K) → ℚ` (`0 ≤ g b ≤ 1`) into `MLWR/ParityInvisibility.lean` (`parity_invisibility_general`)!
- Proves **`filtered_search_mlwe_to_mlwr_prob_le`**: exact pure-`ℚ` multi-ring Search-MLWE $\to$ Search-MLWR bound with sequential per-ring filtering (`(max 0 (advMLWR - pBad))^α ≤ Z_α(g)^m * advMLWE_filtered^(α - 1)`), plus the concrete `avoid {2, 5}` reflection-invariance proof (`∀ r : ZMod 8, (-r - 1) ∈ ({2, 5} : Finset (ZMod 8)) ↔ r ∈ {2, 5}`)!
