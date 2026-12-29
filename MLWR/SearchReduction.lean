module

public import MLWR.ParityInvisibility
public import MLWR.Power2Ring
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# All-Rational Search-MLWE to Search-MLWR Reduction (Theorem B1)

This module formalizes the pure-`ℚ` Search-MLWE to Search-MLWR reduction over power-of-two
cyclotomic rings `Rq (2 ^ r) k` with natural-number Rényi exponents `α : ℕ` (`2 ≤ α`).
Adversaries are modeled as deterministic total functions; bounds for finite-coin randomized
adversaries follow from the same `holder_rat_restricted` proof by adjoining the coin space to `Ω`.

## Main definitions
- `NoisePMF`: symmetric finite noise distribution on `{-B, …, B}`, indexed by `Fin (2 * B + 1)`.
- `pStay`: probability that adding noise from `χ` leaves an intra-bin offset `r : Fin K` inside
  `[0, K)`.
- `rhoAlpha`: per-coordinate Rényi-`α` partition sum
  `(∑ r : Fin K, (pStay K B χ r)⁻¹ ^ (α - 1)) / K`.
- `cbd1`, `cbd4`: centered binomial distributions with parameters `1` and `4`.
- `SecretPMF`, `pBad`, `prodSecretPMF`, `noiseCoeffPMF`: secret distributions and exact
  bad-secret mass `Pr[s ∈ (2 R_q)^ℓ]`.
- `roundShift`, `roundAdv`: computable shifted rounding and sample-preserving reduction
  covering both floor (`c = 0`) and nearest (`c = 2 ^ (κ - 1)`) rounding, bridged to
  `ParityInvisibility.roundFloor` and `ParityInvisibility.roundNear`.
- `advMLWR`, `advMLWE`: exact rational winning probabilities for Search-MLWR and Search-MLWE.

## Main results
- `pStay_pos_of_two_mul_le`: whenever `2 * B ≤ K`, every offset satisfies
  `(1 + χ.prob ⟨B, _⟩) / 2 ≤ pStay K B χ r`, hence `1 / 2 ≤ pStay K B χ r` and
  `0 < pStay K B χ r`.
- `pStay_pos_of_zero_pos`: whenever `χ(0) > 0`, every offset has `0 < pStay K B χ r`.
- `pStay_reflect_symm`: reflection symmetry `pStay K B χ (Fin.rev r) = pStay K B χ r`.
- `holder_rat_restricted`: unnormalized pure-`ℚ` discrete Hölder inequality on `E ⊆ G`, with zero
  division by `∑ x ∈ G, P x`.
- `cbd1_optimal_minEntropy_ge_one`: among symmetric `χ : NoisePMF B` with `2 * B ≤ K` and
  `∀ i, χ.prob i ≤ 1 / 2`, `cbd1` minimizes `rhoAlpha`.
- `pBad_eq_two_pow_neg_of_even_half`, `pBad_cbd1_eq`, `pBad_cbd4_eq`: exact bad-secret mass
  `(1 / 2) ^ (n * ℓ)` for product secrets with even probability `1 / 2` (including `CBD₁`, `CBD₄`).
- `roundShift_eq_roundFloor`, `roundShift_two_pow_sub_one_eq_roundNear`,
  `pStay_eq_roundShift_stayProb`: bridges linking `roundShift` and `pStay` to
  `ParityInvisibility.roundFloor` and `ParityInvisibility.roundNear`.
- `search_mlwe_to_mlwr_prob_le` and `search_mlwe_to_mlwr_prob_le_of_two_mul_le`: Theorem B1
  composing `holder_rat_restricted` with `parity_invisibility_rq_ideal`.
- `rho4_cbd1_K8_eq` and `kopis768_pk_search_mlwr_capstone`,
  `kopis_rank7_K8_search_mlwr_capstone`, `kopis_rank8_K8_search_mlwr_capstone`: deployed Kopis
  bounds (`(145 / 108) ^ 768 ≤ 2 ^ 327`, `^ 1792 ≤ 2 ^ 763`, `^ 2048 ≤ 2 ^ 872`).
-/

@[expose] public section

namespace MLWR

open scoped BigOperators

/-- Symmetric discrete noise distribution supported on `{-B, …, B}` with `ℚ` probabilities.
Index `i : Fin (2 * B + 1)` represents the signed integer `i - B`. -/
structure NoisePMF (B : ℕ) where
  /-- Probability mass assigned to offset `i - B`. -/
  prob : Fin (2 * B + 1) → ℚ
  /-- Every probability mass is nonnegative. -/
  hnonneg : ∀ i, 0 ≤ prob i
  /-- Total probability mass equals `1`. -/
  hsum : ∑ i, prob i = 1
  /-- Symmetry under negation: `χ(-e) = χ(e)`. -/
  hsym : ∀ i, prob (Fin.rev i) = prob i

/-- Signed integer value in `[-B, B]` corresponding to index `i : Fin (2 * B + 1)`. -/
def noiseToInt {B : ℕ} (i : Fin (2 * B + 1)) : ℤ := (i.val : ℤ) - (B : ℤ)

/-- Negating an index via `Fin.rev` negates its signed integer value. -/
lemma noiseToInt_rev {B : ℕ} (i : Fin (2 * B + 1)) :
    noiseToInt (Fin.rev i) = -noiseToInt i := by
  unfold noiseToInt
  simp [Fin.rev]
  omega

/-- Index `⟨B, _⟩` represents the zero noise value. -/
lemma noiseToInt_zero (B : ℕ) : noiseToInt (⟨B, by omega⟩ : Fin (2 * B + 1)) = 0 := by
  unfold noiseToInt
  simp

/-- The lower half `{-B, …, 0}` and upper half `{0, …, B}` of a symmetric `NoisePMF` each carry
mass `(1 + χ(0)) / 2`. -/
lemma noise_upper_half_sum {B : ℕ} (χ : NoisePMF B) :
    (∑ i : Fin (2 * B + 1), if 0 ≤ noiseToInt i then χ.prob i else 0) =
      (1 + χ.prob ⟨B, by omega⟩) / 2 := by
  -- Reflection `Fin.rev` swaps the strictly negative and strictly positive indices.
  have hswap :
      (∑ i : Fin (2 * B + 1), if noiseToInt i < 0 then χ.prob i else 0) =
      (∑ i : Fin (2 * B + 1), if 0 < noiseToInt i then χ.prob i else 0) := by
    rw [← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.revPerm_apply, noiseToInt_rev, χ.hsym]
    split_ifs with h1 h2
    · rfl
    · omega
    · omega
    · rfl
  -- Split the total mass `1` into negative, zero, and positive parts.
  have hsplit :
      (∑ i : Fin (2 * B + 1), if noiseToInt i < 0 then χ.prob i else 0) +
      (∑ i : Fin (2 * B + 1), if noiseToInt i = 0 then χ.prob i else 0) +
      (∑ i : Fin (2 * B + 1), if 0 < noiseToInt i then χ.prob i else 0) = 1 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← χ.hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases lt_trichotomy (noiseToInt i) 0 with h | h | h
    · simp [h, h.ne, not_lt.mpr h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.mpr h.le]
  -- Split the nonnegative part `0 ≤ noiseToInt i` into zero and positive parts.
  have hpos :
      (∑ i : Fin (2 * B + 1), if 0 ≤ noiseToInt i then χ.prob i else 0) =
      (∑ i : Fin (2 * B + 1), if noiseToInt i = 0 then χ.prob i else 0) +
      (∑ i : Fin (2 * B + 1), if 0 < noiseToInt i then χ.prob i else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases lt_trichotomy (noiseToInt i) 0 with h | h | h
    · simp [h.ne, not_le.mpr h, not_lt.mpr h.le]
    · simp [h]
    · simp [h, h.ne', h.le]
  -- Only index `⟨B, _⟩` maps to `0`.
  have hzero :
      (∑ i : Fin (2 * B + 1), if noiseToInt i = 0 then χ.prob i else 0) =
      χ.prob ⟨B, by omega⟩ := by
    rw [Finset.sum_eq_single ⟨B, by omega⟩]
    · simp [noiseToInt_zero]
    · intro i _ hne
      have : noiseToInt i ≠ 0 := by
        unfold noiseToInt
        intro h
        apply hne
        apply Fin.ext
        dsimp
        omega
      simp [this]
    · intro h
      exact absurd (Finset.mem_univ _) h
  linarith

/-- The lower half `{-B, …, 0}` of a symmetric `NoisePMF` carries mass `(1 + χ(0)) / 2`. -/
lemma noise_lower_half_sum {B : ℕ} (χ : NoisePMF B) :
    (∑ i : Fin (2 * B + 1), if noiseToInt i ≤ 0 then χ.prob i else 0) =
      (1 + χ.prob ⟨B, by omega⟩) / 2 := by
  rw [← noise_upper_half_sum χ, ← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Fin.revPerm_apply, noiseToInt_rev, χ.hsym]
  have hiff : (-noiseToInt i ≤ 0) ↔ (0 ≤ noiseToInt i) := by omega
  simp [hiff]

/-- Probability that adding noise drawn from `χ` to intra-bin offset `r : Fin K` stays in
`[0, K)` without crossing a bin boundary. -/
def pStay (K B : ℕ) (χ : NoisePMF B) (r : Fin K) : ℚ :=
  ∑ i : Fin (2 * B + 1),
    if 0 ≤ (r.val : ℤ) + noiseToInt i ∧ (r.val : ℤ) + noiseToInt i < (K : ℤ)
    then χ.prob i else 0

/-- Every stay probability is nonnegative. -/
lemma pStay_nonneg (K B : ℕ) (χ : NoisePMF B) (r : Fin K) : 0 ≤ pStay K B χ r := by
  refine Finset.sum_nonneg fun i _ => ?_
  split_ifs
  · exact χ.hnonneg i
  · exact le_rfl

/-- Every stay probability is at most `1`. -/
lemma pStay_le_one (K B : ℕ) (χ : NoisePMF B) (r : Fin K) : pStay K B χ r ≤ 1 := by
  calc pStay K B χ r
      ≤ ∑ i : Fin (2 * B + 1), χ.prob i := by
          refine Finset.sum_le_sum fun i _ => ?_
          split_ifs
          · exact le_rfl
          · exact χ.hnonneg i
    _ = 1 := χ.hsum

/-- Under `2 * B ≤ K`, every offset `r : Fin K` keeps either `{0, …, B}` or `{-B, …, 0}` inside
`[0, K)`, yielding `(1 + χ(0)) / 2 ≤ pStay K B χ r`. -/
theorem pStay_ge_half_one_add_zero {K B : ℕ} (χ : NoisePMF B) (hB : 2 * B ≤ K)
    (r : Fin K) :
    (1 + χ.prob ⟨B, by omega⟩) / 2 ≤ pStay K B χ r := by
  by_cases hupper : r.val + B < K
  · -- Upper half `{0, …, B}` stays inside `[0, K)`.
    rw [← noise_upper_half_sum χ]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      apply h2
      unfold noiseToInt at h1 ⊢
      have := i.isLt
      omega
    · exact χ.hnonneg i
    · exact le_rfl
  · -- Otherwise `B ≤ r.val`, so lower half `{-B, …, 0}` stays inside `[0, K)`.
    have hlower : B ≤ r.val := by omega
    rw [← noise_lower_half_sum χ]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      apply h2
      unfold noiseToInt at h1 ⊢
      have := r.isLt
      omega
    · exact χ.hnonneg i
    · exact le_rfl

/-- **Stay-probability positivity under `2 * B ≤ K`.** Whenever `2 * B ≤ K`, every intra-bin
offset satisfies `(1 + χ(0)) / 2 ≤ pStay K B χ r` (in particular `1 / 2 ≤ pStay K B χ r`) and
`0 < pStay K B χ r`. -/
theorem pStay_pos_of_two_mul_le {K B : ℕ} (χ : NoisePMF B) (hB : 2 * B ≤ K)
    (r : Fin K) :
    (1 + χ.prob ⟨B, by omega⟩) / 2 ≤ pStay K B χ r ∧ 0 < pStay K B χ r := by
  have hge := pStay_ge_half_one_add_zero χ hB r
  have h0 : 0 ≤ χ.prob ⟨B, by omega⟩ := χ.hnonneg ⟨B, by omega⟩
  exact ⟨hge, by linarith⟩

/-- **Stay-probability positivity under `χ(0) > 0`.** Even when `2 * B > K`, if `χ` places positive
mass on zero noise, every offset has strictly positive stay probability. -/
theorem pStay_pos_of_zero_pos {K B : ℕ} (χ : NoisePMF B)
    (h0 : 0 < χ.prob ⟨B, by omega⟩) (r : Fin K) :
    0 < pStay K B χ r := by
  have hle : χ.prob ⟨B, by omega⟩ ≤ pStay K B χ r := by
    calc χ.prob ⟨B, by omega⟩
        = (if 0 ≤ (r.val : ℤ) + noiseToInt (⟨B, by omega⟩ : Fin (2 * B + 1)) ∧
              (r.val : ℤ) + noiseToInt (⟨B, by omega⟩ : Fin (2 * B + 1)) < (K : ℤ)
           then χ.prob ⟨B, by omega⟩ else 0) := by
            rw [noiseToInt_zero]
            have := r.isLt
            simp [show (0 : ℤ) ≤ r.val ∧ (r.val : ℤ) < K by omega]
      _ ≤ pStay K B χ r := by
            refine Finset.single_le_sum (f := fun i : Fin (2 * B + 1) =>
              if 0 ≤ (r.val : ℤ) + noiseToInt i ∧ (r.val : ℤ) + noiseToInt i < (K : ℤ)
              then χ.prob i else 0) (fun i _ => ?_) (Finset.mem_univ _)
            split_ifs
            · exact χ.hnonneg i
            · exact le_rfl
  linarith

/-- Reflection symmetry: `pStay K B χ (Fin.rev r) = pStay K B χ r` for symmetric noise `χ`. -/
theorem pStay_reflect_symm (K B : ℕ) (χ : NoisePMF B) (r : Fin K) :
    pStay K B χ (Fin.rev r) = pStay K B χ r := by
  unfold pStay
  rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hr := r.isLt
  have hiff :
      (0 ≤ ((Fin.rev r).val : ℤ) + noiseToInt (Fin.rev i) ∧
        ((Fin.rev r).val : ℤ) + noiseToInt (Fin.rev i) < (K : ℤ)) ↔
      (0 ≤ (r.val : ℤ) + noiseToInt i ∧ (r.val : ℤ) + noiseToInt i < (K : ℤ)) := by
    rw [noiseToInt_rev, Fin.val_rev]
    omega
  simp only [Fin.revPerm_apply, χ.hsym, hiff]

/-- Per-coordinate Rényi-`α` partition sum over `ℚ`:
`rhoAlpha K B α χ = (∑ r : Fin K, (pStay K B χ r)⁻¹ ^ (α - 1)) / K`. -/
def rhoAlpha (K B α : ℕ) (χ : NoisePMF B) : ℚ :=
  (∑ r : Fin K, (pStay K B χ r)⁻¹ ^ (α - 1)) / (K : ℚ)

/-- Tangent-line lower bound for integer powers on nonnegative rationals: for `0 ≤ u`, `0 ≤ v`,
and `1 ≤ α`, `u ^ α + α * u ^ (α - 1) * (v - u) ≤ v ^ α`. -/
private lemma pow_tangent_le {u v : ℚ} (hu : 0 ≤ u) (hv : 0 ≤ v) {α : ℕ} (hα : 1 ≤ α) :
    u ^ α + (α : ℚ) * u ^ (α - 1) * (v - u) ≤ v ^ α := by
  rcases eq_or_lt_of_le hu with rfl | hupos
  · have hα0 : α ≠ 0 := by omega
    rw [zero_pow hα0]
    cases α with
    | zero => omega
    | succ k =>
        cases k with
        | zero => simp
        | succ m =>
            simp only [add_tsub_cancel_right, zero_pow (Nat.succ_ne_zero m), mul_zero, zero_mul,
              add_zero]
            exact pow_nonneg hv _
  · -- Apply Bernoulli's inequality to `t = v / u - 1 ≥ -1`, then scale by `u ^ α`.
    have ht : (-2 : ℚ) ≤ v / u - 1 := by
      have : 0 ≤ v / u := div_nonneg hv hupos.le
      linarith
    have hbern : 1 + (α : ℚ) * (v / u - 1) ≤ (1 + (v / u - 1)) ^ α :=
      one_add_mul_le_pow ht α
    have hscale :
        u ^ α * (1 + (α : ℚ) * (v / u - 1)) ≤ u ^ α * (v / u) ^ α := by
      have hsimpl : 1 + (v / u - 1) = v / u := by ring
      rw [hsimpl] at hbern
      exact mul_le_mul_of_nonneg_left hbern (pow_nonneg hupos.le α)
    have hrhs : u ^ α * (v / u) ^ α = v ^ α := by
      rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero α hupos.ne')]
    have hlhs : u ^ α * (1 + (α : ℚ) * (v / u - 1)) =
        u ^ α + (α : ℚ) * u ^ (α - 1) * (v - u) := by
      have hpow : u ^ α = u ^ (α - 1) * u := by
        conv_lhs => rw [← Nat.sub_add_cancel hα, pow_succ]
      rw [hpow]
      field_simp [hupos.ne']
    linarith

/-- **Pure-`ℚ` restricted discrete Hölder inequality.** For nonnegative `P, Q : Ω → ℚ`,
`E ⊆ G`, absolute continuity `Q x = 0 → P x = 0` on `G`, and integer `2 ≤ α`,
`(∑ x ∈ E, P x) ^ α ≤ (∑ x ∈ G, P x ^ α * (Q x)⁻¹ ^ (α - 1)) * (∑ x ∈ E, Q x) ^ (α - 1)`.
Unnormalized on `G` so zero mass `∑ x ∈ G, P x = 0` requires no division. -/
theorem holder_rat_restricted {Ω : Type*} (P Q : Ω → ℚ) (G E : Finset Ω)
    (hP : ∀ x ∈ G, 0 ≤ P x) (hQ : ∀ x ∈ G, 0 ≤ Q x) (hEG : E ⊆ G)
    (hac : ∀ x ∈ G, Q x = 0 → P x = 0) {α : ℕ} (hα : 2 ≤ α) :
    (∑ x ∈ E, P x) ^ α ≤
      (∑ x ∈ G, P x ^ α * (Q x)⁻¹ ^ (α - 1)) * (∑ x ∈ E, Q x) ^ (α - 1) := by
  have hQsum_nn : 0 ≤ ∑ x ∈ E, Q x := Finset.sum_nonneg fun x hx => hQ x (hEG hx)
  rcases eq_or_lt_of_le hQsum_nn with hQzero | hQpos
  · -- If `∑_{x ∈ E} Q x = 0`, every `Q x` and hence every `P x` on `E` vanishes.
    have hPzero : ∑ x ∈ E, P x = 0 := by
      refine Finset.sum_eq_zero fun x hx => hac x (hEG hx) ?_
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun y hy => hQ y (hEG hy))).mp hQzero.symm x hx
    rw [hPzero, zero_pow (by omega : α ≠ 0), ← hQzero, zero_pow (by omega : α - 1 ≠ 0), mul_zero]
  · -- Set `u = (∑_{E} P) / (∑_{E} Q)` and sum the tangent-line bound weighted by `Q x`.
    set SE_P : ℚ := ∑ x ∈ E, P x
    set SE_Q : ℚ := ∑ x ∈ E, Q x
    set u : ℚ := SE_P / SE_Q
    have hPsum_nn : 0 ≤ SE_P := Finset.sum_nonneg fun x hx => hP x (hEG hx)
    have hu_nn : 0 ≤ u := div_nonneg hPsum_nn hQpos.le
    have hterm : ∀ x ∈ E,
        Q x * (u ^ α + (α : ℚ) * u ^ (α - 1) * (P x / Q x - u)) ≤
          P x ^ α * (Q x)⁻¹ ^ (α - 1) := by
      intro x hx
      have hQx_nn : 0 ≤ Q x := hQ x (hEG hx)
      rcases eq_or_lt_of_le hQx_nn with hQx0 | hQxpos
      · rw [← hQx0, zero_mul, hac x (hEG hx) hQx0.symm, zero_pow (by omega : α ≠ 0), zero_mul]
      · have htan := pow_tangent_le hu_nn (div_nonneg (hP x (hEG hx)) hQxpos.le) (by omega : 1 ≤ α)
        have hmul := mul_le_mul_of_nonneg_left htan hQxpos.le
        have hrhs : Q x * (P x / Q x) ^ α = P x ^ α * (Q x)⁻¹ ^ (α - 1) := by
          rw [div_pow, inv_pow]
          have hpow : Q x ^ α = Q x * Q x ^ (α - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ α), pow_succ']
          rw [hpow]
          field_simp [hQxpos.ne']
        linarith
    have hsum_le :
        ∑ x ∈ E, Q x * (u ^ α + (α : ℚ) * u ^ (α - 1) * (P x / Q x - u)) ≤
        ∑ x ∈ E, P x ^ α * (Q x)⁻¹ ^ (α - 1) :=
      Finset.sum_le_sum hterm
    have hlhs_eq :
        ∑ x ∈ E, Q x * (u ^ α + (α : ℚ) * u ^ (α - 1) * (P x / Q x - u)) =
        SE_Q * u ^ α := by
      have hrew : ∀ x ∈ E,
          Q x * (u ^ α + (α : ℚ) * u ^ (α - 1) * (P x / Q x - u)) =
          Q x * u ^ α + (α : ℚ) * u ^ (α - 1) * (P x - Q x * u) := by
        intro x hx
        rcases eq_or_lt_of_le (hQ x (hEG hx)) with hQx0 | hQxpos
        · rw [← hQx0, hac x (hEG hx) hQx0.symm]; ring
        · field_simp [hQxpos.ne']
      rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul]
      have hcancel : SE_P - SE_Q * u = 0 := by
        simp only [u]
        field_simp [hQpos.ne']
        ring
      change SE_Q * u ^ α + (α : ℚ) * u ^ (α - 1) * (SE_P - SE_Q * u) = SE_Q * u ^ α
      rw [hcancel, mul_zero, add_zero]
    rw [hlhs_eq] at hsum_le
    -- Enlarge the sum from `E` to `G` using nonnegativity of each summand.
    have henlarge :
        ∑ x ∈ E, P x ^ α * (Q x)⁻¹ ^ (α - 1) ≤
        ∑ x ∈ G, P x ^ α * (Q x)⁻¹ ^ (α - 1) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hEG fun x hx _ => ?_
      exact mul_nonneg (pow_nonneg (hP x hx) α) (pow_nonneg (inv_nonneg.mpr (hQ x hx)) (α - 1))
    have hcomb : SE_Q * u ^ α ≤ ∑ x ∈ G, P x ^ α * (Q x)⁻¹ ^ (α - 1) := le_trans hsum_le henlarge
    have hmul_out := mul_le_mul_of_nonneg_right hcomb (pow_nonneg hQpos.le (α - 1))
    have hsimp_lhs : SE_Q * u ^ α * SE_Q ^ (α - 1) = SE_P ^ α := by
      simp only [u, div_pow]
      have hpow : SE_Q ^ α = SE_Q * SE_Q ^ (α - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ α), pow_succ']
      rw [hpow]
      field_simp [hQpos.ne']
    linarith

/-- Centered binomial distribution `CBD_1` on `{-1, 0, 1}` with probabilities `(1/4, 1/2, 1/4)`. -/
def cbd1 : NoisePMF 1 where
  prob i := match i.val with
    | 0 => 1 / 4
    | 1 => 1 / 2
    | _ => 1 / 4
  hnonneg i := by
    rcases i with ⟨v, hv⟩
    match v with
    | 0 => norm_num
    | 1 => norm_num
    | 2 => norm_num
  hsum := by
    change ∑ i : Fin 3, (match i.val with | 0 => (1 / 4 : ℚ) | 1 => 1 / 2 | _ => 1 / 4) = 1
    rw [Fin.sum_univ_three]
    norm_num
  hsym i := by
    rcases i with ⟨v, hv⟩
    match v with
    | 0 => norm_num [Fin.rev]
    | 1 => norm_num [Fin.rev]
    | 2 => norm_num [Fin.rev]

/-- Exact stay probability of `CBD_1`: `3/4` at boundary offsets `0` and `K - 1`, and `1` at every
interior offset `1 ≤ r ≤ K - 2`. -/
lemma pStay_cbd1_val {K : ℕ} (hK : 2 ≤ K) (r : Fin K) :
    pStay K 1 cbd1 r = if r.val = 0 ∨ r.val = K - 1 then 3 / 4 else 1 := by
  unfold pStay
  have hsum :
      (∑ i : Fin (2 * 1 + 1),
        if 0 ≤ (r.val : ℤ) + noiseToInt i ∧ (r.val : ℤ) + noiseToInt i < (K : ℤ)
        then cbd1.prob i else 0) =
      (if 0 ≤ (r.val : ℤ) - 1 ∧ (r.val : ℤ) - 1 < (K : ℤ) then (1 / 4 : ℚ) else 0) +
      (if 0 ≤ (r.val : ℤ) ∧ (r.val : ℤ) < (K : ℤ) then (1 / 2 : ℚ) else 0) +
      (if 0 ≤ (r.val : ℤ) + 1 ∧ (r.val : ℤ) + 1 < (K : ℤ) then (1 / 4 : ℚ) else 0) := by
    rw [Fin.sum_univ_three (f := fun i : Fin (2 * 1 + 1) =>
      if 0 ≤ (r.val : ℤ) + noiseToInt i ∧ (r.val : ℤ) + noiseToInt i < (K : ℤ)
      then cbd1.prob i else 0)]
    have h0 : (r.val : ℤ) + noiseToInt (0 : Fin (2 * 1 + 1)) = (r.val : ℤ) - 1 := by
      unfold noiseToInt; simp; omega
    have h1 : (r.val : ℤ) + noiseToInt (1 : Fin (2 * 1 + 1)) = (r.val : ℤ) := by
      unfold noiseToInt; simp
    have h2 : (r.val : ℤ) + noiseToInt (2 : Fin (2 * 1 + 1)) = (r.val : ℤ) + 1 := by
      unfold noiseToInt; simp
    have hp0 : cbd1.prob 0 = 1 / 4 := by simp [cbd1]
    have hp1 : cbd1.prob 1 = 1 / 2 := by simp [cbd1]
    have hp2 : cbd1.prob 2 = 1 / 4 := by simp [cbd1]
    rw [h0, h1, h2, hp0, hp1, hp2]
  rw [hsum]
  have hr := r.isLt
  have hmid : 0 ≤ (r.val : ℤ) ∧ (r.val : ℤ) < (K : ℤ) := by omega
  simp only [hmid, and_self, ↓reduceIte]
  by_cases h0 : r.val = 0
  · have hleft : ¬(0 ≤ (r.val : ℤ) - 1 ∧ (r.val : ℤ) - 1 < (K : ℤ)) := by omega
    have hright : 0 ≤ (r.val : ℤ) + 1 ∧ (r.val : ℤ) + 1 < (K : ℤ) := by omega
    rw [ite_eq_right hleft, ite_eq_left hright, ite_eq_left (Or.inl h0)]
    norm_num
  · by_cases hlast : r.val = K - 1
    · have hleft : 0 ≤ (r.val : ℤ) - 1 ∧ (r.val : ℤ) - 1 < (K : ℤ) := by omega
      have hright : ¬(0 ≤ (r.val : ℤ) + 1 ∧ (r.val : ℤ) + 1 < (K : ℤ)) := by omega
      rw [ite_eq_left hleft, ite_eq_right hright, ite_eq_left (Or.inr hlast)]
      norm_num
    · have hleft : 0 ≤ (r.val : ℤ) - 1 ∧ (r.val : ℤ) - 1 < (K : ℤ) := by omega
      have hright : 0 ≤ (r.val : ℤ) + 1 ∧ (r.val : ℤ) + 1 < (K : ℤ) := by omega
      rw [ite_eq_left hleft, ite_eq_left hright, ite_eq_right (by omega)]
      norm_num

/-- Exact closed form for `rhoAlpha K 1 α cbd1` when `2 ≤ K`. -/
lemma rhoAlpha_cbd1_eq {K α : ℕ} (hK : 2 ≤ K) :
    rhoAlpha K 1 α cbd1 =
      (2 * ((3 / 4 : ℚ)⁻¹ ^ (α - 1)) + ((K - 2 : ℕ) : ℚ)) / (K : ℚ) := by
  unfold rhoAlpha
  congr 1
  have hsum :
      (∑ r : Fin K, (pStay K 1 cbd1 r)⁻¹ ^ (α - 1)) =
      ∑ r : Fin K, if r.val = 0 ∨ r.val = K - 1 then (3 / 4 : ℚ)⁻¹ ^ (α - 1) else 1 := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [pStay_cbd1_val hK r]
    split_ifs <;> norm_num
  rw [hsum]
  have hsplit :
      (∑ r : Fin K, if r.val = 0 ∨ r.val = K - 1 then (3 / 4 : ℚ)⁻¹ ^ (α - 1) else 1) =
      (∑ r : Fin K, if r.val = 0 ∨ r.val = K - 1 then (3 / 4 : ℚ)⁻¹ ^ (α - 1) else 0) +
      (∑ r : Fin K, if ¬(r.val = 0 ∨ r.val = K - 1) then (1 : ℚ) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> ring
  rw [hsplit]
  set r0 : Fin K := ⟨0, by omega⟩
  set r1 : Fin K := ⟨K - 1, by omega⟩
  have hne : r0 ≠ r1 := by
    intro h
    have := congrArg Fin.val h
    simp only [r0, r1] at this
    omega
  have hpair : (Finset.univ.filter (fun r : Fin K => r.val = 0 ∨ r.val = K - 1)) = {r0, r1} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff, r0, r1]
  have hfirst :
      (∑ r : Fin K, if r.val = 0 ∨ r.val = K - 1 then (3 / 4 : ℚ)⁻¹ ^ (α - 1) else 0) =
      2 * ((3 / 4 : ℚ)⁻¹ ^ (α - 1)) := by
    rw [← Finset.sum_filter, hpair, Finset.sum_pair hne]
    ring
  have hcard :
      (Finset.univ.filter (fun r : Fin K => ¬(r.val = 0 ∨ r.val = K - 1))).card = K - 2 := by
    have hcomp := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin K))) (p := fun r : Fin K => r.val = 0 ∨ r.val = K - 1)
    rw [hpair, Finset.card_pair hne, Finset.card_fin] at hcomp
    omega
  have hsecond :
      (∑ r : Fin K, if ¬(r.val = 0 ∨ r.val = K - 1) then (1 : ℚ) else 0) = ((K - 2 : ℕ) : ℚ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
  rw [hfirst, hsecond]

/-- **`CBD₁` optimality for min-entropy at least `1`.** Among all symmetric `χ : NoisePMF B` with
`2 * B ≤ K` and `∀ i, χ.prob i ≤ 1 / 2`, `cbd1` minimizes `rhoAlpha K B α χ`.
Every interior offset satisfies `pStay χ r ≤ 1 = pStay cbd1 r`, while both boundary offsets satisfy
`pStay χ r = (1 + χ(0)) / 2 ≤ 3 / 4 = pStay cbd1 r`. -/
theorem cbd1_optimal_minEntropy_ge_one {K B α : ℕ} (hK : 4 ≤ K)
    (χ : NoisePMF B) (hB : 2 * B ≤ K) (hHinf : ∀ i, χ.prob i ≤ 1 / 2) :
    rhoAlpha K 1 α cbd1 ≤ rhoAlpha K B α χ := by
  unfold rhoAlpha
  have hKpos : (0 : ℚ) < K := by positivity
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun r _ => ?_) hKpos.le
  have hpos : 0 < pStay K B χ r := (pStay_pos_of_two_mul_le χ hB r).2
  have hle : pStay K B χ r ≤ pStay K 1 cbd1 r := by
    rw [pStay_cbd1_val (by omega) r]
    split_ifs with hb
    · -- Boundary offset `0` or `K - 1`: exact mass equals `(1 + χ(0)) / 2 ≤ 3 / 4`.
      have hbd0 : pStay K B χ ⟨0, by omega⟩ = (1 + χ.prob ⟨B, by omega⟩) / 2 := by
        rw [← noise_upper_half_sum χ]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hiff :
            (0 ≤ ((0 : ℕ) : ℤ) + noiseToInt i ∧ ((0 : ℕ) : ℤ) + noiseToInt i < (K : ℤ)) ↔
            (0 ≤ noiseToInt i) := by
          unfold noiseToInt
          omega
        simp only [hiff]
      rcases hb with h0 | hlast
      · have hr : r = ⟨0, by omega⟩ := Fin.ext h0
        rw [hr, hbd0]
        linarith [hHinf ⟨B, by omega⟩]
      · have hr : r = Fin.rev ⟨0, by omega⟩ := Fin.ext (by simp [Fin.rev, hlast])
        rw [hr, pStay_reflect_symm, hbd0]
        linarith [hHinf ⟨B, by omega⟩]
    · exact pStay_le_one K B χ r
  exact pow_le_pow_left₀ (inv_nonneg.mpr (pStay_nonneg K 1 cbd1 r))
    (inv_anti₀ hpos hle) (α - 1)

/-- Exact partition sum for `CBD₁` at `K = 8, α = 4`: `rhoAlpha 8 1 4 cbd1 = 145 / 108`. -/
theorem rho4_cbd1_K8_eq : rhoAlpha 8 1 4 cbd1 = 145 / 108 := by
  rw [rhoAlpha_cbd1_eq (by omega)]
  norm_num

/-- Elementary rational bound `(145 / 108) ^ 47 ≤ 2 ^ 20`. -/
theorem rat_145_108_pow_47_le : ((145 : ℚ) / 108) ^ 47 ≤ 2 ^ 20 := by
  norm_num

/-- Elementary rational bound `(145 / 108) ^ 21 ≤ 2 ^ 9`. -/
theorem rat_145_108_pow_21_le : ((145 : ℚ) / 108) ^ 21 ≤ 2 ^ 9 := by
  norm_num

/-- Single-ring Kopis bound: `(145 / 108) ^ 256 ≤ 2 ^ 109`. -/
theorem rat_145_108_pow_256_le : ((145 : ℚ) / 108) ^ 256 ≤ 2 ^ 109 := by
  have h1 := pow_le_pow_left₀ (by positivity : (0 : ℚ) ≤ ((145 : ℚ) / 108) ^ 47)
    rat_145_108_pow_47_le 5
  have h2 := rat_145_108_pow_21_le
  calc ((145 : ℚ) / 108) ^ 256
      = (((145 : ℚ) / 108) ^ 47) ^ 5 * ((145 : ℚ) / 108) ^ 21 := by ring
    _ ≤ (2 ^ 20 : ℚ) ^ 5 * (2 ^ 9 : ℚ) := mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = 2 ^ 109 := by norm_num

/-- Kopis-768 PK bound (`N = 768`): `(rhoAlpha 8 1 4 cbd1) ^ 768 ≤ 2 ^ 327`. -/
theorem rho4_cbd1_K8_pow_768_le : (rhoAlpha 8 1 4 cbd1) ^ 768 ≤ 2 ^ 327 := by
  rw [rho4_cbd1_K8_eq]
  have h := pow_le_pow_left₀ (by positivity : (0 : ℚ) ≤ ((145 : ℚ) / 108) ^ 256)
    rat_145_108_pow_256_le 3
  calc ((145 : ℚ) / 108) ^ 768
      = (((145 : ℚ) / 108) ^ 256) ^ 3 := by rw [← pow_mul]
    _ ≤ (2 ^ 109 : ℚ) ^ 3 := h
    _ = 2 ^ 327 := by rw [← pow_mul]

/-- Kopis rank-7 PK bound (`N = 1792`): `(rhoAlpha 8 1 4 cbd1) ^ 1792 ≤ 2 ^ 763`. -/
theorem rho4_cbd1_K8_pow_1792_le : (rhoAlpha 8 1 4 cbd1) ^ 1792 ≤ 2 ^ 763 := by
  rw [rho4_cbd1_K8_eq]
  have h := pow_le_pow_left₀ (by positivity : (0 : ℚ) ≤ ((145 : ℚ) / 108) ^ 256)
    rat_145_108_pow_256_le 7
  calc ((145 : ℚ) / 108) ^ 1792
      = (((145 : ℚ) / 108) ^ 256) ^ 7 := by rw [← pow_mul]
    _ ≤ (2 ^ 109 : ℚ) ^ 7 := h
    _ = 2 ^ 763 := by rw [← pow_mul]

/-- Kopis rank-8 PK bound (`N = 2048`): `(rhoAlpha 8 1 4 cbd1) ^ 2048 ≤ 2 ^ 872`. -/
theorem rho4_cbd1_K8_pow_2048_le : (rhoAlpha 8 1 4 cbd1) ^ 2048 ≤ 2 ^ 872 := by
  rw [rho4_cbd1_K8_eq]
  have h := pow_le_pow_left₀ (by positivity : (0 : ℚ) ≤ ((145 : ℚ) / 108) ^ 256)
    rat_145_108_pow_256_le 8
  calc ((145 : ℚ) / 108) ^ 2048
      = (((145 : ℚ) / 108) ^ 256) ^ 8 := by rw [← pow_mul]
    _ ≤ (2 ^ 109 : ℚ) ^ 8 := h
    _ = 2 ^ 872 := by rw [← pow_mul]

section BadSecret

open scoped Classical

/-- Finite probability distribution over secret vectors `Fin ℓ → Rq n k` with `ℚ` masses. -/
structure SecretPMF (n k ℓ : ℕ) [NeZero n] where
  /-- Probability mass assigned to secret vector `s`. -/
  prob : (Fin ℓ → Rq n k) → ℚ
  /-- Every probability mass is nonnegative. -/
  hnonneg : ∀ s, 0 ≤ prob s
  /-- Total probability mass equals `1`. -/
  hsum : ∑ s : Fin ℓ → Rq n k, prob s = 1

/-- Bad-secret probability mass `Pr[s ∈ (2 R_q)^ℓ] = Pr[¬ isGoodSecret n k ℓ s]`. -/
noncomputable def pBad (n k ℓ : ℕ) [NeZero n] (ψ : SecretPMF n k ℓ) : ℚ :=
  ∑ s : Fin ℓ → Rq n k, if ¬ isGoodSecret n k ℓ s then ψ.prob s else 0

/-- Bad-secret probability is nonnegative. -/
lemma pBad_nonneg (n k ℓ : ℕ) [NeZero n] (ψ : SecretPMF n k ℓ) : 0 ≤ pBad n k ℓ ψ := by
  refine Finset.sum_nonneg fun s _ => ?_
  by_cases h : ¬ isGoodSecret n k ℓ s
  · rw [ite_eq_left h]; exact ψ.hnonneg s
  · rw [ite_eq_right h]

/-- Coordinatewise-product secret distribution on `Fin ℓ → Rq n k` induced by a single-coordinate
law `μ : ZMod (2 ^ k) → ℚ`. -/
noncomputable def prodSecretPMF (n k ℓ : ℕ) [NeZero n] (μ : ZMod (2 ^ k) → ℚ)
    (hnn : ∀ x, 0 ≤ μ x) (hsum : ∑ x : ZMod (2 ^ k), μ x = 1) : SecretPMF n k ℓ where
  prob s := ∏ j : Fin ℓ, ∏ i : Fin n, μ (coeffEquiv n k (NeZero.pos n) (s j) i)
  hnonneg s := Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hnn _
  hsum := by
    let e : (Fin ℓ → Rq n k) ≃ (Fin ℓ → Fin n → ZMod (2 ^ k)) :=
      Equiv.piCongrRight fun _ => (coeffEquiv n k (NeZero.pos n)).toEquiv
    have hrew :
        (∑ s : Fin ℓ → Rq n k,
          ∏ j : Fin ℓ, ∏ i : Fin n, μ (coeffEquiv n k (NeZero.pos n) (s j) i)) =
        ∑ v : Fin ℓ → Fin n → ZMod (2 ^ k), ∏ j : Fin ℓ, ∏ i : Fin n, μ (v j i) :=
      Equiv.sum_comp e (fun v => ∏ j : Fin ℓ, ∏ i : Fin n, μ (v j i))
    rw [hrew, ← Fintype.prod_sum
      (fun (_ : Fin ℓ) (u : Fin n → ZMod (2 ^ k)) => ∏ i : Fin n, μ (u i))]
    have hinner : (∑ u : Fin n → ZMod (2 ^ k), ∏ i : Fin n, μ (u i)) = 1 := by
      rw [← Fintype.prod_sum (fun (_ : Fin n) (x : ZMod (2 ^ k)) => μ x)]
      simp [hsum]
    simp only [hinner, Finset.prod_const_one]

/-- **Exact bad-secret mass for product secrets.** If every coordinate is independently drawn from
`μ : ZMod (2 ^ k) → ℚ` with even probability `1 / 2`, then
`pBad n k ℓ (prodSecretPMF n k ℓ μ hnn hsum) = (1 / 2) ^ (n * ℓ)`. -/
theorem pBad_eq_two_pow_neg_of_even_half (n k ℓ : ℕ) [NeZero n] (hk : 1 ≤ k)
    (μ : ZMod (2 ^ k) → ℚ) (hnn : ∀ x, 0 ≤ μ x) (hsum : ∑ x : ZMod (2 ^ k), μ x = 1)
    (heven : (∑ x : ZMod (2 ^ k),
      if ZMod.castHom (dvd_pow_self 2 (by omega)) (ZMod 2) x = 0 then μ x else 0) = 1 / 2) :
    pBad n k ℓ (prodSecretPMF n k ℓ μ hnn hsum) = (1 / 2 : ℚ) ^ (n * ℓ) := by
  unfold pBad prodSecretPMF
  dsimp only
  let cast2 : ZMod (2 ^ k) →+* ZMod 2 := ZMod.castHom (dvd_pow_self 2 (by omega)) (ZMod 2)
  have hbad_iff : ∀ s : Fin ℓ → Rq n k,
      (¬ isGoodSecret n k ℓ s) ↔ ∀ j i, cast2 (coeffEquiv n k (NeZero.pos n) (s j) i) = 0 := by
    intro s
    rw [isGoodSecret_iff_exists_odd_coeff n k ℓ (NeZero.pos n) hk s]
    push Not
    constructor
    · intro h j i
      have := h j i
      generalize cast2 (coeffEquiv n k (NeZero.pos n) (s j) i) = z at this ⊢
      fin_cases z
      · rfl
      · exact absurd rfl this
    · intro h j i
      rw [h j i]
      decide
  let e : (Fin ℓ → Rq n k) ≃ (Fin ℓ → Fin n → ZMod (2 ^ k)) :=
    Equiv.piCongrRight fun _ => (coeffEquiv n k (NeZero.pos n)).toEquiv
  have hstep1 :
      (∑ s : Fin ℓ → Rq n k,
        if ¬ isGoodSecret n k ℓ s
        then ∏ j : Fin ℓ, ∏ i : Fin n, μ (coeffEquiv n k (NeZero.pos n) (s j) i)
        else 0) =
      ∑ v : Fin ℓ → Fin n → ZMod (2 ^ k),
        ∏ j : Fin ℓ, ∏ i : Fin n, if cast2 (v j i) = 0 then μ (v j i) else 0 := by
    have hcongr :
        (∑ s : Fin ℓ → Rq n k,
          if ¬ isGoodSecret n k ℓ s
          then ∏ j : Fin ℓ, ∏ i : Fin n, μ (coeffEquiv n k (NeZero.pos n) (s j) i)
          else 0) =
        ∑ s : Fin ℓ → Rq n k,
          ∏ j : Fin ℓ, ∏ i : Fin n,
            if cast2 (coeffEquiv n k (NeZero.pos n) (s j) i) = 0
            then μ (coeffEquiv n k (NeZero.pos n) (s j) i) else 0 := by
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hbad : ¬ isGoodSecret n k ℓ s
      · have hall := (hbad_iff s).mp hbad
        rw [ite_eq_left hbad]
        refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => ?_
        rw [ite_eq_left (hall j i)]
      · rw [ite_eq_right hbad]
        have hnotall : ¬ ∀ j i, cast2 (coeffEquiv n k (NeZero.pos n) (s j) i) = 0 :=
          fun h => hbad ((hbad_iff s).mpr h)
        push Not at hnotall
        rcases hnotall with ⟨j0, i0, hne⟩
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ j0) ?_
        refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
        rw [ite_eq_right hne]
    rw [hcongr]
    exact Equiv.sum_comp e (fun v =>
      ∏ j : Fin ℓ, ∏ i : Fin n, if cast2 (v j i) = 0 then μ (v j i) else 0)
  rw [hstep1,
    ← Fintype.prod_sum (fun (_ : Fin ℓ) (u : Fin n → ZMod (2 ^ k)) =>
      ∏ i : Fin n, if cast2 (u i) = 0 then μ (u i) else 0)]
  have hinner :
      (∑ u : Fin n → ZMod (2 ^ k), ∏ i : Fin n, if cast2 (u i) = 0 then μ (u i) else 0) =
      (1 / 2 : ℚ) ^ n := by
    rw [← Fintype.prod_sum (fun (_ : Fin n) (x : ZMod (2 ^ k)) =>
      if cast2 x = 0 then μ x else 0)]
    have hev : (∑ x : ZMod (2 ^ k), if cast2 x = 0 then μ x else 0) = 1 / 2 := heven
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hev]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hinner, ← pow_mul]

/-- Pushforward of a `NoisePMF B` along `noiseToInt : Fin (2 * B + 1) → ℤ` into `ZMod (2 ^ k)`. -/
def noiseCoeffPMF (B k : ℕ) (χ : NoisePMF B) (x : ZMod (2 ^ k)) : ℚ :=
  ∑ i : Fin (2 * B + 1), if ((noiseToInt i : ℤ) : ZMod (2 ^ k)) = x then χ.prob i else 0

/-- Every mass of `noiseCoeffPMF` is nonnegative. -/
lemma noiseCoeffPMF_nonneg (B k : ℕ) (χ : NoisePMF B) (x : ZMod (2 ^ k)) :
    0 ≤ noiseCoeffPMF B k χ x := by
  refine Finset.sum_nonneg fun i _ => ?_
  split_ifs
  · exact χ.hnonneg i
  · exact le_rfl

/-- Total mass of `noiseCoeffPMF` equals `1`. -/
lemma noiseCoeffPMF_sum (B k : ℕ) (χ : NoisePMF B) :
    ∑ x : ZMod (2 ^ k), noiseCoeffPMF B k χ x = 1 := by
  unfold noiseCoeffPMF
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact χ.hsum

/-- Even-residue mass of `noiseCoeffPMF` depends only on the parity of `noiseToInt i`,
independently of `k ≥ 1`. -/
lemma noiseCoeffPMF_even_sum (B k : ℕ) (hk : 1 ≤ k) (χ : NoisePMF B) :
    (∑ x : ZMod (2 ^ k),
      if ZMod.castHom (dvd_pow_self 2 (by omega)) (ZMod 2) x = 0
      then noiseCoeffPMF B k χ x else 0) =
    ∑ i : Fin (2 * B + 1), if (noiseToInt i : ZMod 2) = 0 then χ.prob i else 0 := by
  unfold noiseCoeffPMF
  have hpush :
      (∑ x : ZMod (2 ^ k),
        if ZMod.castHom (dvd_pow_self 2 (by omega)) (ZMod 2) x = 0
        then ∑ i : Fin (2 * B + 1), if ((noiseToInt i : ℤ) : ZMod (2 ^ k)) = x then χ.prob i else 0
        else 0) =
      ∑ x : ZMod (2 ^ k), ∑ i : Fin (2 * B + 1),
        if ZMod.castHom (dvd_pow_self 2 (by omega)) (ZMod 2) x = 0 ∧
           ((noiseToInt i : ℤ) : ZMod (2 ^ k)) = x
        then χ.prob i else 0 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : ZMod.castHom (dvd_pow_self 2 (by omega)) (ZMod 2) x = 0
    · simp only [hx, true_and, ↓reduceIte]
    · simp only [hx, false_and, ↓reduceIte, Finset.sum_const_zero]
  rw [hpush, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single ((noiseToInt i : ℤ) : ZMod (2 ^ k))]
  · have hcast :
        ZMod.castHom (dvd_pow_self 2 (by omega)) (ZMod 2) ((noiseToInt i : ℤ) : ZMod (2 ^ k)) =
        (noiseToInt i : ZMod 2) := by
      simp
    simp only [hcast, and_true]
  · intro x _ hne
    simp only [hne.symm, and_false, ↓reduceIte]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Centered binomial distribution `CBD_4` on `{-4, …, 4}` with masses `C(8, i) / 256`. -/
def cbd4 : NoisePMF 4 where
  prob i := (Nat.choose 8 i.val : ℚ) / 256
  hnonneg i := by positivity
  hsum := by
    have hnat : ∑ i : Fin 9, Nat.choose 8 i.val = 256 := by decide
    change (∑ i : Fin 9, (Nat.choose 8 i.val : ℚ) / 256) = 1
    simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, hnat]
    norm_num
  hsym i := by
    have hch : Nat.choose 8 (Fin.rev i).val = Nat.choose 8 i.val := by
      rcases i with ⟨v, hv⟩
      have hsub : (Fin.rev ⟨v, hv⟩).val = 8 - v := by
        simp [Fin.val_rev]
      rw [hsub]
      exact Nat.choose_symm (by omega)
    rw [hch]

/-- `CBD_1` assigns probability `1 / 2` to even residues mod `2 ^ k` (`1 ≤ k`). -/
lemma cbd1CoeffPMF_even_half (k : ℕ) (hk : 1 ≤ k) :
    (∑ x : ZMod (2 ^ k),
      if ZMod.castHom (dvd_pow_self 2 (by omega)) (ZMod 2) x = 0
      then noiseCoeffPMF 1 k cbd1 x else 0) = 1 / 2 := by
  rw [noiseCoeffPMF_even_sum 1 k hk cbd1]
  rw [Fin.sum_univ_three (f := fun i : Fin (2 * 1 + 1) =>
    if (noiseToInt i : ZMod 2) = 0 then cbd1.prob i else 0)]
  have h0 : (noiseToInt (0 : Fin (2 * 1 + 1)) : ZMod 2) ≠ 0 := by decide
  have h1 : (noiseToInt (1 : Fin (2 * 1 + 1)) : ZMod 2) = 0 := by decide
  have h2 : (noiseToInt (2 : Fin (2 * 1 + 1)) : ZMod 2) ≠ 0 := by decide
  rw [ite_eq_right h0, ite_eq_left h1, ite_eq_right h2]
  simp only [cbd1]
  norm_num

/-- `CBD_4` assigns probability `1 / 2` to even residues mod `2 ^ k` (`1 ≤ k`). -/
lemma cbd4CoeffPMF_even_half (k : ℕ) (hk : 1 ≤ k) :
    (∑ x : ZMod (2 ^ k),
      if ZMod.castHom (dvd_pow_self 2 (by omega)) (ZMod 2) x = 0
      then noiseCoeffPMF 4 k cbd4 x else 0) = 1 / 2 := by
  rw [noiseCoeffPMF_even_sum 4 k hk cbd4]
  have hnat :
      (∑ i : Fin (2 * 4 + 1), if (noiseToInt i : ZMod 2) = 0 then Nat.choose 8 i.val else 0) =
      128 := by decide
  have hrew :
      (∑ i : Fin (2 * 4 + 1), if (noiseToInt i : ZMod 2) = 0 then cbd4.prob i else 0) =
      ((∑ i : Fin (2 * 4 + 1),
        if (noiseToInt i : ZMod 2) = 0 then Nat.choose 8 i.val else 0 : ℕ) : ℚ) / 256 := by
    simp only [Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp [cbd4, div_eq_mul_inv]
  rw [hrew, hnat]
  norm_num

/-- Exact bad-secret mass for `CBD_1` secrets: `pBad = (1 / 2) ^ (n * ℓ)`. -/
theorem pBad_cbd1_eq (n k ℓ : ℕ) [NeZero n] (hk : 1 ≤ k) :
    pBad n k ℓ (prodSecretPMF n k ℓ (noiseCoeffPMF 1 k cbd1)
      (noiseCoeffPMF_nonneg 1 k cbd1) (noiseCoeffPMF_sum 1 k cbd1)) = (1 / 2 : ℚ) ^ (n * ℓ) :=
  pBad_eq_two_pow_neg_of_even_half n k ℓ hk (noiseCoeffPMF 1 k cbd1)
    (noiseCoeffPMF_nonneg 1 k cbd1) (noiseCoeffPMF_sum 1 k cbd1) (cbd1CoeffPMF_even_half k hk)

/-- Exact bad-secret mass for `CBD_4` secrets: `pBad = (1 / 2) ^ (n * ℓ)`. -/
theorem pBad_cbd4_eq (n k ℓ : ℕ) [NeZero n] (hk : 1 ≤ k) :
    pBad n k ℓ (prodSecretPMF n k ℓ (noiseCoeffPMF 4 k cbd4)
      (noiseCoeffPMF_nonneg 4 k cbd4) (noiseCoeffPMF_sum 4 k cbd4)) = (1 / 2 : ℚ) ^ (n * ℓ) :=
  pBad_eq_two_pow_neg_of_even_half n k ℓ hk (noiseCoeffPMF 4 k cbd4)
    (noiseCoeffPMF_nonneg 4 k cbd4) (noiseCoeffPMF_sum 4 k cbd4) (cbd4CoeffPMF_even_half k hk)

end BadSecret

section SearchReduction

/-- Shifted power-of-two floor rounding from `ZMod (2 ^ k)` to `ZMod (2 ^ (k - κ))`.
Setting `c = 0` yields floor rounding; setting `c = 2 ^ (κ - 1)` yields nearest rounding. -/
def roundShift (k κ : ℕ) (c : ZMod (2 ^ k)) (z : ZMod (2 ^ k)) : ZMod (2 ^ (k - κ)) :=
  (((z + c).val / 2 ^ κ : ℕ) : ZMod (2 ^ (k - κ)))

/-- Bridge relating `roundShift` to `ParityInvisibility.roundFloor` when `κ ≤ k`. -/
lemma roundShift_eq_roundFloor (k κ : ℕ) (hκ : κ ≤ k) (c z : ZMod (2 ^ k)) :
    roundShift k κ c z =
      roundFloor (2 ^ κ) (2 ^ (k - κ))
        (ZMod.castHom (dvd_of_eq (by rw [← pow_add, Nat.add_sub_cancel' hκ]))
          (ZMod (2 ^ κ * 2 ^ (k - κ))) (z + c)) := by
  unfold roundShift roundFloor
  have heq : 2 ^ κ * 2 ^ (k - κ) = 2 ^ k := by rw [← pow_add, Nat.add_sub_cancel' hκ]
  have hlt : (z + c).val < 2 ^ κ * 2 ^ (k - κ) := by rw [heq]; exact (z + c).val_lt
  have hval :
      (ZMod.castHom (dvd_of_eq heq) (ZMod (2 ^ κ * 2 ^ (k - κ))) (z + c)).val = (z + c).val := by
    conv_lhs => rw [← ZMod.natCast_zmod_val (z + c), map_natCast]
    exact ZMod.val_natCast_of_lt hlt
  rw [hval]

/-- Bridge relating `roundShift` at shift `c = 2 ^ (κ - 1)` to `ParityInvisibility.roundNear`
for `1 ≤ κ ≤ k`. -/
lemma roundShift_two_pow_sub_one_eq_roundNear (k κ : ℕ) (hκ1 : 1 ≤ κ) (hκk : κ ≤ k)
    (z : ZMod (2 ^ k)) :
    roundShift k κ ((2 ^ (κ - 1) : ℕ) : ZMod (2 ^ k)) z =
      roundNear (2 ^ κ) (2 ^ (k - κ))
        (ZMod.castHom (dvd_of_eq (by rw [← pow_add, Nat.add_sub_cancel' hκk]))
          (ZMod (2 ^ κ * 2 ^ (k - κ))) z) := by
  rw [roundShift_eq_roundFloor k κ hκk]
  unfold roundNear
  have hhalf : 2 ^ κ / 2 = 2 ^ (κ - 1) := by
    have hpow : 2 ^ κ = 2 ^ (κ - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel hκ1]
    rw [hpow, Nat.mul_div_cancel _ (by decide)]
  rw [hhalf, map_add, map_natCast]

/-- No-carry rounding preservation: if adding signed integer `e` keeps the intra-bin offset
`(z + c).val % 2 ^ κ` inside `[0, 2 ^ κ)`, then `roundShift k κ c (z + e) = roundShift k κ c z`. -/
lemma roundShift_add_int_eq_of_stay {k κ : ℕ} (hκ : κ ≤ k) (c z : ZMod (2 ^ k)) (e : ℤ)
    (hlo : 0 ≤ ((z + c).val % 2 ^ κ : ℤ) + e)
    (hhi : ((z + c).val % 2 ^ κ : ℤ) + e < (2 ^ κ : ℤ)) :
    roundShift k κ c (z + (e : ZMod (2 ^ k))) = roundShift k κ c z := by
  unfold roundShift
  set w : ZMod (2 ^ k) := z + c
  have hadd : z + (e : ZMod (2 ^ k)) + c = w + (e : ZMod (2 ^ k)) := by
    simp only [w]; ring
  rw [hadd]
  have hKpos : 0 < 2 ^ κ := pow_pos (by omega) κ
  have hdiv : w.val = 2 ^ κ * (w.val / 2 ^ κ) + w.val % 2 ^ κ :=
    (Nat.div_add_mod w.val (2 ^ κ)).symm
  have hmul : 2 ^ κ * 2 ^ (k - κ) = 2 ^ k := by rw [← pow_add, Nat.add_sub_cancel' hκ]
  have hw : w.val < 2 ^ κ * 2 ^ (k - κ) := by rw [hmul]; exact w.val_lt
  have hqlt : w.val / 2 ^ κ < 2 ^ (k - κ) := Nat.div_lt_of_lt_mul hw
  have hdiv_z : (w.val : ℤ) = (2 ^ κ : ℤ) * (w.val / 2 ^ κ : ℤ) + (w.val % 2 ^ κ : ℤ) := by
    exact_mod_cast hdiv
  have hmul_z : (2 ^ κ : ℤ) * (2 ^ (k - κ) : ℤ) = (2 ^ k : ℤ) := by exact_mod_cast hmul
  have hlo' : 0 ≤ (w.val % 2 ^ κ : ℤ) + e := by
    have : ((w.val % 2 ^ κ : ℕ) : ℤ) = (w.val : ℤ) % (2 ^ κ : ℤ) := by exact_mod_cast rfl
    rwa [← this] at hlo
  have hhi' : (w.val % 2 ^ κ : ℤ) + e < (2 ^ κ : ℤ) := by
    have : ((w.val % 2 ^ κ : ℕ) : ℤ) = (w.val : ℤ) % (2 ^ κ : ℤ) := by exact_mod_cast rfl
    rwa [← this] at hhi
  have hsum_nn : 0 ≤ (w.val : ℤ) + e := by
    have : (0 : ℤ) ≤ (2 ^ κ : ℤ) * (w.val / 2 ^ κ : ℤ) := by positivity
    linarith
  have hsum_lt : (w.val : ℤ) + e < (2 ^ k : ℤ) := by
    have hq_int : (w.val / 2 ^ κ : ℤ) + 1 ≤ (2 ^ (k - κ) : ℤ) := by exact_mod_cast hqlt
    have h2 : (2 ^ κ : ℤ) * ((w.val / 2 ^ κ : ℤ) + 1) ≤ (2 ^ κ : ℤ) * (2 ^ (k - κ) : ℤ) :=
      mul_le_mul_of_nonneg_left hq_int (by positivity)
    linarith
  have hval : (w + (e : ZMod (2 ^ k))).val = ((w.val : ℤ) + e).toNat := by
    have hcast : w + (e : ZMod (2 ^ k)) = ((((w.val : ℤ) + e).toNat : ℕ) : ZMod (2 ^ k)) := by
      have h1 : ((((w.val : ℤ) + e).toNat : ℕ) : ℤ) = (w.val : ℤ) + e := Int.toNat_of_nonneg hsum_nn
      calc w + (e : ZMod (2 ^ k))
          = ((w.val : ℤ) : ZMod (2 ^ k)) + (e : ZMod (2 ^ k)) := by
              rw [Int.cast_natCast, ZMod.natCast_zmod_val]
        _ = (((w.val : ℤ) + e : ℤ) : ZMod (2 ^ k)) := by rw [Int.cast_add]
        _ = (((((w.val : ℤ) + e).toNat : ℕ) : ℤ) : ZMod (2 ^ k)) := by rw [h1]
        _ = ((((w.val : ℤ) + e).toNat : ℕ) : ZMod (2 ^ k)) := by rw [Int.cast_natCast]
    rw [hcast, ZMod.val_natCast_of_lt]
    have hto : (((w.val : ℤ) + e).toNat : ℤ) = (w.val : ℤ) + e := Int.toNat_of_nonneg hsum_nn
    exact_mod_cast (by linarith : (((w.val : ℤ) + e).toNat : ℤ) < (2 ^ k : ℤ))
  have hquot : ((w.val : ℤ) + e).toNat / 2 ^ κ = w.val / 2 ^ κ := by
    set r' : ℕ := ((w.val % 2 ^ κ : ℤ) + e).toNat
    have hr'_eq : (r' : ℤ) = (w.val % 2 ^ κ : ℤ) + e := Int.toNat_of_nonneg hlo'
    have hr'_lt : r' < 2 ^ κ := by
      exact_mod_cast (by linarith : (r' : ℤ) < (2 ^ κ : ℤ))
    have htot_eq : ((w.val : ℤ) + e).toNat = 2 ^ κ * (w.val / 2 ^ κ) + r' := by
      have hto : (((w.val : ℤ) + e).toNat : ℤ) = (w.val : ℤ) + e := Int.toNat_of_nonneg hsum_nn
      have hcast_eq : (((w.val : ℤ) + e).toNat : ℤ) = ((2 ^ κ * (w.val / 2 ^ κ) + r' : ℕ) : ℤ) := by
        push_cast; linarith
      exact_mod_cast hcast_eq
    rw [htot_eq, Nat.mul_add_div hKpos, Nat.div_eq_of_lt hr'_lt, add_zero]
  rw [hval, hquot]

/-- Sample-preserving Search-MLWR to Search-MLWE reduction: given an MLWR adversary `A`,
rounds every noisy MLWE sample via `roundShift k κ c` and invokes `A`.
Defined as a plain computable function. -/
def roundAdv (n k κ ℓ m : ℕ) (c : ZMod (2 ^ k))
    (A : (Fin m → (Fin ℓ → Rq n k) × (Fin n → ZMod (2 ^ (k - κ)))) → (Fin ℓ → Rq n k)) :
    (Fin m → (Fin ℓ → Rq n k) × (Fin n → ZMod (2 ^ k))) → (Fin ℓ → Rq n k) :=
  fun samples =>
    A (fun t => ((samples t).1, fun i => roundShift k κ c ((samples t).2 i)))

/-- Embed `ZMod K` into `Fin K` via its canonical representative `.val`. -/
def zmodToFin {K : ℕ} [NeZero K] (z : ZMod K) : Fin K := ⟨z.val, z.val_lt⟩

/-- The reflection `z ↦ -z - 1` in `ZMod K` matches `Fin.rev` under `zmodToFin`. -/
lemma zmodToFin_neg_sub_one {K : ℕ} [NeZero K] (z : ZMod K) :
    zmodToFin (-z - 1) = Fin.rev (zmodToFin z) := by
  apply Fin.ext
  unfold zmodToFin
  dsimp only
  rw [Fin.val_rev]
  have hK : 0 < K := NeZero.pos K
  have hzv : z.val < K := z.val_lt
  have hlt : K - (z.val + 1) < K := by omega
  have heq : -z - 1 = ((K - (z.val + 1) : ℕ) : ZMod K) := by
    have hsum : z + ((K - (z.val + 1) : ℕ) : ZMod K) + 1 = 0 := by
      have hnat : z.val + (K - (z.val + 1)) + 1 = K := by omega
      have hcast :
          (z.val : ZMod K) + ((K - (z.val + 1) : ℕ) : ZMod K) + (1 : ZMod K) = (K : ZMod K) := by
        rw [← Nat.cast_one (R := ZMod K), ← Nat.cast_add, ← Nat.cast_add, hnat]
      calc z + ((K - (z.val + 1) : ℕ) : ZMod K) + 1
          = (z.val : ZMod K) + ((K - (z.val + 1) : ℕ) : ZMod K) + 1 := by
              rw [ZMod.natCast_zmod_val z]
        _ = (K : ZMod K) := hcast
        _ = 0 := ZMod.natCast_self K
    linear_combination -hsum
  rw [heq, ZMod.val_natCast_of_lt hlt]

/-- Reducing `z : ZMod (2 ^ k)` modulo `2 ^ κ` (`κ ≤ k`) gives representative `z.val % 2 ^ κ`. -/
lemma castHom_pow_val {k κ : ℕ} (hκ : κ ≤ k) (z : ZMod (2 ^ k)) :
    (ZMod.castHom (Nat.pow_dvd_pow 2 hκ) (ZMod (2 ^ κ)) z).val = z.val % 2 ^ κ := by
  have hz : z = (z.val : ZMod (2 ^ k)) := (ZMod.natCast_zmod_val z).symm
  conv_lhs => rw [hz, map_natCast, ZMod.val_natCast]

/-- Exact probability bridge relating `pStay` to `roundShift` invariance over `ZMod (2 ^ k)`
whenever `κ < k` and `B < 2 ^ κ`. -/
theorem pStay_eq_roundShift_stayProb {k κ B : ℕ} (hκk : κ < k)
    (hB : B < 2 ^ κ) (χ : NoisePMF B) (c z : ZMod (2 ^ k)) :
    pStay (2 ^ κ) B χ
        (zmodToFin (ZMod.castHom (Nat.pow_dvd_pow 2 hκk.le) (ZMod (2 ^ κ)) (z + c))) =
      ∑ i : Fin (2 * B + 1),
        if roundShift k κ c (z + ((noiseToInt i : ℤ) : ZMod (2 ^ k))) = roundShift k κ c z
        then χ.prob i else 0 := by
  have hKpos : 0 < 2 ^ κ := pow_pos (by omega) κ
  have hp2 : 2 ≤ 2 ^ (k - κ) := by
    have h1 : 1 ≤ k - κ := by omega
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k - κ) := Nat.pow_le_pow_right (by omega) h1
  have heq : 2 ^ κ * 2 ^ (k - κ) = 2 ^ k := by rw [← pow_add, Nat.add_sub_cancel' hκk.le]
  let φ : ZMod (2 ^ k) →+* ZMod (2 ^ κ * 2 ^ (k - κ)) :=
    ZMod.castHom (dvd_of_eq heq) (ZMod (2 ^ κ * 2 ^ (k - κ)))
  have hφ_val : (φ (z + c)).val = (z + c).val := by
    have hlt : (z + c).val < 2 ^ κ * 2 ^ (k - κ) := by rw [heq]; exact (z + c).val_lt
    conv_lhs => rw [← ZMod.natCast_zmod_val (z + c), map_natCast]
    exact ZMod.val_natCast_of_lt hlt
  have h_off :
      (zmodToFin (ZMod.castHom (Nat.pow_dvd_pow 2 hκk.le) (ZMod (2 ^ κ)) (z + c))).val =
        (φ (z + c)).val % 2 ^ κ := by
    rw [hφ_val]
    exact castHom_pow_val hκk.le (z + c)
  unfold pStay
  refine Finset.sum_congr rfl fun i _ => ?_
  have he_abs : |noiseToInt i| < ((2 ^ κ : ℕ) : ℤ) := by
    unfold noiseToInt
    have hi : (i.val : ℤ) < 2 * (B : ℤ) + 1 := by exact_mod_cast i.isLt
    have hBz : (B : ℤ) < ((2 ^ κ : ℕ) : ℤ) := by exact_mod_cast hB
    rw [abs_lt]
    omega
  have hshift_eq :
      roundShift k κ c (z + ((noiseToInt i : ℤ) : ZMod (2 ^ k))) =
        roundFloor (2 ^ κ) (2 ^ (k - κ))
          (φ (z + c) + ((noiseToInt i : ℤ) : ZMod (2 ^ κ * 2 ^ (k - κ)))) := by
    rw [roundShift_eq_roundFloor k κ hκk.le]
    have hadd : z + ((noiseToInt i : ℤ) : ZMod (2 ^ k)) + c =
        (z + c) + ((noiseToInt i : ℤ) : ZMod (2 ^ k)) := by ring
    rw [hadd, map_add, map_intCast]
  have hiff :
      (roundShift k κ c (z + ((noiseToInt i : ℤ) : ZMod (2 ^ k))) = roundShift k κ c z) ↔
        (0 ≤ ((zmodToFin (ZMod.castHom (Nat.pow_dvd_pow 2 hκk.le) (ZMod (2 ^ κ)) (z + c))).val : ℤ)
            + noiseToInt i ∧
         ((zmodToFin (ZMod.castHom (Nat.pow_dvd_pow 2 hκk.le) (ZMod (2 ^ κ)) (z + c))).val : ℤ)
            + noiseToInt i < ((2 ^ κ : ℕ) : ℤ)) := by
    rw [hshift_eq, roundShift_eq_roundFloor k κ hκk.le,
      roundFloor_add_int_eq_iff hKpos hp2 (φ (z + c)) (noiseToInt i) he_abs, h_off,
      Int.natCast_emod]
  simp only [hiff]

section ProbDefs

open scoped Classical

/-- Probability mass of an `m × n` array of i.i.d. noise samples drawn from `χ`. -/
def noiseVecProb {n m B : ℕ} (χ : NoisePMF B) (e : Fin m → Fin n → Fin (2 * B + 1)) : ℚ :=
  ∏ t : Fin m, ∏ i : Fin n, χ.prob (e t i)

/-- Every `noiseVecProb` mass is nonnegative. -/
lemma noiseVecProb_nonneg {n m B : ℕ} (χ : NoisePMF B) (e : Fin m → Fin n → Fin (2 * B + 1)) :
    0 ≤ noiseVecProb χ e :=
  Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => χ.hnonneg _

/-- Exact coefficient vector of the ring inner product `∑ j, a j * s j` over `Rq n k`. -/
noncomputable def innerCoeff (n k ℓ : ℕ) (hn : 0 < n) (a s : Fin ℓ → Rq n k) :
    Fin n → ZMod (2 ^ k) :=
  coeffEquiv n k hn (∑ j : Fin ℓ, a j * s j)

/-- Exact rational winning probability of a Search-MLWR adversary `A` with secret law `ψ`
and rounding shift `c`. -/
noncomputable def advMLWR (n k κ ℓ m : ℕ) [NeZero n] (ψ : SecretPMF n k ℓ) (c : ZMod (2 ^ k))
    (A : (Fin m → (Fin ℓ → Rq n k) × (Fin n → ZMod (2 ^ (k - κ)))) → (Fin ℓ → Rq n k)) : ℚ :=
  ∑ s : Fin ℓ → Rq n k, ψ.prob s *
    ((∑ a : Fin m → Fin ℓ → Rq n k,
        if A (fun t => (a t, fun i =>
            roundShift k κ c (innerCoeff n k ℓ (NeZero.pos n) (a t) s i))) = s
        then (1 : ℚ) else 0) /
      (Fintype.card (Fin m → Fin ℓ → Rq n k) : ℚ))

/-- Exact rational winning probability of a Search-MLWE adversary `Badv` with secret law `ψ`
and i.i.d. coordinate noise `χ`. -/
noncomputable def advMLWE (n k ℓ m B : ℕ) [NeZero n] (ψ : SecretPMF n k ℓ) (χ : NoisePMF B)
    (Badv : (Fin m → (Fin ℓ → Rq n k) × (Fin n → ZMod (2 ^ k))) → (Fin ℓ → Rq n k)) : ℚ :=
  ∑ s : Fin ℓ → Rq n k, ψ.prob s *
    ((∑ a : Fin m → Fin ℓ → Rq n k, ∑ e : Fin m → Fin n → Fin (2 * B + 1),
        noiseVecProb χ e *
          if Badv (fun t => (a t, fun i =>
            innerCoeff n k ℓ (NeZero.pos n) (a t) s i +
              ((noiseToInt (e t i) : ℤ) : ZMod (2 ^ k)))) = s
          then (1 : ℚ) else 0) /
      (Fintype.card (Fin m → Fin ℓ → Rq n k) : ℚ))

/-- Averaging a product over `m` independent ring vectors factors into the `m`-th power of the
single-vector average. -/
private lemma avg_pi_prod {α : Type*} [Fintype α] (m : ℕ) (g : α → ℚ) :
    (∑ a : Fin m → α, ∏ t : Fin m, g (a t)) / (Fintype.card (Fin m → α) : ℚ) =
      ((∑ x : α, g x) / (Fintype.card α : ℚ)) ^ m := by
  rw [← Fintype.prod_sum (fun (_ : Fin m) (x : α) => g x),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Nat.cast_pow, div_pow]

/-- Stay-event factorization: the total probability of all noise matrices keeping every coordinate
inside its rounding bin equals the product of per-coordinate `pStay` probabilities. -/
private lemma sum_noiseVecProb_stay {n m K B : ℕ} (χ : NoisePMF B)
    (r : Fin m → Fin n → Fin K) :
    (∑ e : Fin m → Fin n → Fin (2 * B + 1),
      if (∀ t i, 0 ≤ ((r t i).val : ℤ) + noiseToInt (e t i) ∧
                 ((r t i).val : ℤ) + noiseToInt (e t i) < (K : ℤ))
      then noiseVecProb χ e else 0) =
    ∏ t : Fin m, ∏ i : Fin n, pStay K B χ (r t i) := by
  have hrew :
      (∑ e : Fin m → Fin n → Fin (2 * B + 1),
        if (∀ t i, 0 ≤ ((r t i).val : ℤ) + noiseToInt (e t i) ∧
                   ((r t i).val : ℤ) + noiseToInt (e t i) < (K : ℤ))
        then noiseVecProb χ e else 0) =
      ∑ e : Fin m → Fin n → Fin (2 * B + 1),
        ∏ t : Fin m, ∏ i : Fin n,
          if 0 ≤ ((r t i).val : ℤ) + noiseToInt (e t i) ∧
             ((r t i).val : ℤ) + noiseToInt (e t i) < (K : ℤ)
          then χ.prob (e t i) else 0 := by
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hall : ∀ t i, 0 ≤ ((r t i).val : ℤ) + noiseToInt (e t i) ∧
                           ((r t i).val : ℤ) + noiseToInt (e t i) < (K : ℤ)
    · rw [ite_eq_left hall]
      refine Finset.prod_congr rfl fun t _ => Finset.prod_congr rfl fun i _ => ?_
      rw [ite_eq_left (hall t i)]
    · rw [ite_eq_right hall]
      push Not at hall
      rcases hall with ⟨t0, i0, hbad⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ t0) ?_
      refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
      have hbad' : ¬(0 ≤ ((r t0 i0).val : ℤ) + noiseToInt (e t0 i0) ∧
                     ((r t0 i0).val : ℤ) + noiseToInt (e t0 i0) < (K : ℤ)) :=
        fun h => not_lt.mpr (hbad h.1) h.2
      rw [ite_eq_right hbad']
  rw [hrew, ← Fintype.prod_sum (fun (t : Fin m) (et : Fin n → Fin (2 * B + 1)) =>
    ∏ i : Fin n,
      if 0 ≤ ((r t i).val : ℤ) + noiseToInt (et i) ∧
         ((r t i).val : ℤ) + noiseToInt (et i) < (K : ℤ)
      then χ.prob (et i) else 0)]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [← Fintype.prod_sum (fun (i : Fin n) (ei : Fin (2 * B + 1)) =>
    if 0 ≤ ((r t i).val : ℤ) + noiseToInt ei ∧
       ((r t i).val : ℤ) + noiseToInt ei < (K : ℤ)
    then χ.prob ei else 0)]
  rfl

/-- **All-rational Search-MLWE to Search-MLWR reduction (Theorem B1).** Over any power-of-two
cyclotomic ring `Rq (2 ^ r) k` (`1 ≤ κ ≤ k`), symmetric noise `χ : NoisePMF B` with positive stay
probability at every offset mod `2 ^ κ`, arbitrary secret distribution `ψ`, integer `2 ≤ α`,
arbitrary adversary `A`, and rounding shift `c` (covering both floor and nearest rounding):
`(max 0 (advMLWR - pBad)) ^ α ≤ rhoAlpha ^ (2 ^ r * m) * (advMLWE (roundAdv c A)) ^ (α - 1)`.
Stepped through via `holder_rat_restricted` and `parity_invisibility_rq_ideal` in the body. -/
theorem search_mlwe_to_mlwr_prob_le {r k κ ℓ m B α : ℕ}
    (hκ1 : 1 ≤ κ) (hκk : κ ≤ k) (hα : 2 ≤ α)
    (ψ : SecretPMF (2 ^ r) k ℓ) (χ : NoisePMF B)
    (hpos : ∀ offset : Fin (2 ^ κ), 0 < pStay (2 ^ κ) B χ offset)
    (c : ZMod (2 ^ k))
    (A : (Fin m → (Fin ℓ → Rq (2 ^ r) k) × (Fin (2 ^ r) → ZMod (2 ^ (k - κ)))) →
      (Fin ℓ → Rq (2 ^ r) k)) :
    (max 0 (advMLWR (2 ^ r) k κ ℓ m ψ c A - pBad (2 ^ r) k ℓ ψ)) ^ α ≤
      (rhoAlpha (2 ^ κ) B α χ) ^ (2 ^ r * m) *
        (advMLWE (2 ^ r) k ℓ m B ψ χ (roundAdv (2 ^ r) k κ ℓ m c A)) ^ (α - 1) := by
  let n : ℕ := 2 ^ r
  let K : ℕ := 2 ^ κ
  have hn : 0 < n := pow_pos (by omega) r
  have hKpos : (0 : ℚ) < K := by positivity
  let castK : ZMod (2 ^ k) →+* ZMod K := ZMod.castHom (Nat.pow_dvd_pow 2 hκk) (ZMod K)
  let cK : Fin n → ZMod K := fun _ => castK c
  let M : ℚ := (Fintype.card (Fin m → Fin ℓ → Rq n k) : ℚ)
  have hMpos : 0 < M := by
    have hcard : 0 < Fintype.card (Fin m → Fin ℓ → Rq n k) := Fintype.card_pos
    exact Nat.cast_pos.mpr hcard
  -- Stay factor for a fixed secret and sample matrix.
  let stayProd (s : Fin ℓ → Rq n k) (a : Fin m → Fin ℓ → Rq n k) : ℚ :=
    ∏ t : Fin m, ∏ i : Fin n,
      pStay K B χ (zmodToFin (castK (innerCoeff n k ℓ hn (a t) s i) + cK i))
  have hstay_pos : ∀ s a, 0 < stayProd s a := fun s a =>
    Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => hpos _
  -- Sample space `Ω = (s, a)`, good-secret region `G`, and winning-on-good event `E`.
  let Ω := (Fin ℓ → Rq n k) × (Fin m → Fin ℓ → Rq n k)
  let winMLWR (ω : Ω) : Prop :=
    A (fun t => (ω.2 t, fun i => roundShift k κ c (innerCoeff n k ℓ hn (ω.2 t) ω.1 i))) = ω.1
  let G : Finset Ω := Finset.univ.filter fun ω => isGoodSecret n k ℓ ω.1
  let E : Finset Ω := G.filter fun ω => winMLWR ω
  let P (ω : Ω) : ℚ := ψ.prob ω.1 / M
  let Q (ω : Ω) : ℚ := P ω * stayProd ω.1 ω.2
  -- Apply `holder_rat_restricted` on `E ⊆ G`.
  have hholder :
      (∑ ω ∈ E, P ω) ^ α ≤
        (∑ ω ∈ G, P ω ^ α * (Q ω)⁻¹ ^ (α - 1)) * (∑ ω ∈ E, Q ω) ^ (α - 1) := by
    refine holder_rat_restricted P Q G E ?_ ?_ (Finset.filter_subset _ _) ?_ hα
    · intro ω _; exact div_nonneg (ψ.hnonneg ω.1) hMpos.le
    · intro ω _; exact mul_nonneg (div_nonneg (ψ.hnonneg ω.1) hMpos.le) (hstay_pos ω.1 ω.2).le
    · intro ω _ hQ0
      have hspos : 0 < stayProd ω.1 ω.2 := hstay_pos ω.1 ω.2
      exact (mul_eq_zero.mp hQ0).resolve_right hspos.ne'
  -- Lower bound `∑ ω ∈ E, P ω` by `max 0 (advMLWR - pBad)`.
  have hE_P_nn : 0 ≤ ∑ ω ∈ E, P ω :=
    Finset.sum_nonneg fun ω _ => div_nonneg (ψ.hnonneg ω.1) hMpos.le
  have hP_lb : max 0 (advMLWR n k κ ℓ m ψ c A - pBad n k ℓ ψ) ≤ ∑ ω ∈ E, P ω := by
    refine max_le hE_P_nn ?_
    have hsplit_adv :
        advMLWR n k κ ℓ m ψ c A =
          (∑ s : Fin ℓ → Rq n k,
            if isGoodSecret n k ℓ s
            then ∑ a : Fin m → Fin ℓ → Rq n k,
              if winMLWR (s, a) then ψ.prob s / M else 0
            else 0) +
          (∑ s : Fin ℓ → Rq n k,
            if ¬ isGoodSecret n k ℓ s
            then ψ.prob s *
              ((∑ a : Fin m → Fin ℓ → Rq n k,
                  if winMLWR (s, a) then (1 : ℚ) else 0) / M)
            else 0) := by
      unfold advMLWR
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hg : isGoodSecret n k ℓ s
      · rw [ite_eq_left hg, ite_eq_right (not_not.mpr hg), add_zero]
        have hrew :
            (∑ a : Fin m → Fin ℓ → Rq n k,
              if winMLWR (s, a) then ψ.prob s / M else 0) =
            ψ.prob s * ((∑ a : Fin m → Fin ℓ → Rq n k,
              if winMLWR (s, a) then (1 : ℚ) else 0) / M) := by
          simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          by_cases hw : winMLWR (s, a)
          · rw [ite_eq_left hw, ite_eq_left hw]; ring
          · rw [ite_eq_right hw, ite_eq_right hw]; ring
        exact hrew.symm
      · rw [ite_eq_right hg, ite_eq_left hg, zero_add]
    have hgood_eq :
        (∑ s : Fin ℓ → Rq n k,
          if isGoodSecret n k ℓ s
          then ∑ a : Fin m → Fin ℓ → Rq n k,
            if winMLWR (s, a) then ψ.prob s / M else 0
          else 0) = ∑ ω ∈ E, P ω := by
      rw [show (∑ ω ∈ E, P ω) = ∑ ω : Ω, if isGoodSecret n k ℓ ω.1 ∧ winMLWR ω then P ω else 0 by
        simp only [E, G, Finset.sum_filter, ite_and]]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hg : isGoodSecret n k ℓ s
      · rw [ite_eq_left hg]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [hg, true_and, P]
      · rw [ite_eq_right hg]
        symm
        exact Finset.sum_eq_zero fun a _ => by simp only [hg, false_and, ↓reduceIte]
    have hbad_le :
        (∑ s : Fin ℓ → Rq n k,
          if ¬ isGoodSecret n k ℓ s
          then ψ.prob s *
            ((∑ a : Fin m → Fin ℓ → Rq n k,
                if winMLWR (s, a) then (1 : ℚ) else 0) / M)
          else 0) ≤ pBad n k ℓ ψ := by
      unfold pBad
      refine Finset.sum_le_sum fun s _ => ?_
      by_cases hb : ¬ isGoodSecret n k ℓ s
      · rw [ite_eq_left hb, ite_eq_left hb]
        have hprob_le :
            (∑ a : Fin m → Fin ℓ → Rq n k, if winMLWR (s, a) then (1 : ℚ) else 0) / M ≤ 1 := by
          rw [div_le_one hMpos]
          calc (∑ a : Fin m → Fin ℓ → Rq n k, if winMLWR (s, a) then (1 : ℚ) else 0)
              ≤ ∑ _a : Fin m → Fin ℓ → Rq n k, (1 : ℚ) := by
                  refine Finset.sum_le_sum fun a _ => ?_
                  split_ifs <;> norm_num
            _ = M := by simp [M]
        calc ψ.prob s * ((∑ a, if winMLWR (s, a) then (1 : ℚ) else 0) / M)
            ≤ ψ.prob s * 1 := mul_le_mul_of_nonneg_left hprob_le (ψ.hnonneg s)
          _ = ψ.prob s := mul_one _
      · rw [ite_eq_right hb, ite_eq_right hb]
    linarith
  -- Upper bound `∑ ω ∈ E, Q ω` by `advMLWE (roundAdv c A)`.
  have hQ_ub : ∑ ω ∈ E, Q ω ≤ advMLWE n k ℓ m B ψ χ (roundAdv n k κ ℓ m c A) := by
    have hstay_le_mlwe : ∀ (s : Fin ℓ → Rq n k) (a : Fin m → Fin ℓ → Rq n k),
        (if winMLWR (s, a) then stayProd s a else 0) ≤
        ∑ e : Fin m → Fin n → Fin (2 * B + 1),
          noiseVecProb χ e *
            if roundAdv n k κ ℓ m c A (fun t => (a t, fun i =>
              innerCoeff n k ℓ hn (a t) s i + ((noiseToInt (e t i) : ℤ) : ZMod (2 ^ k)))) = s
            then (1 : ℚ) else 0 := by
      intro s a
      by_cases hw : winMLWR (s, a)
      · rw [ite_eq_left hw]
        let rOff (t : Fin m) (i : Fin n) : Fin K :=
          zmodToFin (castK (innerCoeff n k ℓ hn (a t) s i) + cK i)
        have hfac : stayProd s a =
            ∑ e : Fin m → Fin n → Fin (2 * B + 1),
              if (∀ t i, 0 ≤ ((rOff t i).val : ℤ) + noiseToInt (e t i) ∧
                         ((rOff t i).val : ℤ) + noiseToInt (e t i) < (K : ℤ))
              then noiseVecProb χ e else 0 :=
          (sum_noiseVecProb_stay χ rOff).symm
        rw [hfac]
        refine Finset.sum_le_sum fun e _ => ?_
        by_cases hst : ∀ t i, 0 ≤ ((rOff t i).val : ℤ) + noiseToInt (e t i) ∧
                              ((rOff t i).val : ℤ) + noiseToInt (e t i) < (K : ℤ)
        · rw [ite_eq_left hst]
          have hround_eq :
              roundAdv n k κ ℓ m c A (fun t => (a t, fun i =>
                innerCoeff n k ℓ hn (a t) s i +
                  ((noiseToInt (e t i) : ℤ) : ZMod (2 ^ k)))) = s := by
            unfold roundAdv
            have hsamples :
                (fun t => (a t, fun i => roundShift k κ c
                  (innerCoeff n k ℓ hn (a t) s i + ((noiseToInt (e t i) : ℤ) : ZMod (2 ^ k))))) =
                (fun t => (a t, fun i => roundShift k κ c (innerCoeff n k ℓ hn (a t) s i))) := by
              funext t
              congr 1
              funext i
              have hval_off :
                  (rOff t i).val = (innerCoeff n k ℓ hn (a t) s i + c).val % K := by
                have hmap : castK (innerCoeff n k ℓ hn (a t) s i) + cK i =
                    castK (innerCoeff n k ℓ hn (a t) s i + c) := by
                  simp only [cK, map_add]
                unfold rOff zmodToFin
                dsimp only
                rw [hmap]
                exact castHom_pow_val hκk (innerCoeff n k ℓ hn (a t) s i + c)
              have ⟨hlo, hhi⟩ := hst t i
              rw [hval_off] at hlo hhi
              exact roundShift_add_int_eq_of_stay hκk c (innerCoeff n k ℓ hn (a t) s i)
                (noiseToInt (e t i)) hlo hhi
            rw [hsamples]
            exact hw
          rw [ite_eq_left hround_eq, mul_one]
        · rw [ite_eq_right hst]
          refine mul_nonneg (noiseVecProb_nonneg χ e) ?_
          split_ifs <;> norm_num
      · rw [ite_eq_right hw]
        refine Finset.sum_nonneg fun e _ => mul_nonneg (noiseVecProb_nonneg χ e) ?_
        split_ifs <;> norm_num
    have hE_rew :
        ∑ ω ∈ E, Q ω ≤
        ∑ s : Fin ℓ → Rq n k, ψ.prob s *
          ((∑ a : Fin m → Fin ℓ → Rq n k,
              if winMLWR (s, a) then stayProd s a else 0) / M) := by
      have heq :
          ∑ ω ∈ E, Q ω =
          ∑ s : Fin ℓ → Rq n k,
            if isGoodSecret n k ℓ s
            then ψ.prob s * ((∑ a : Fin m → Fin ℓ → Rq n k,
              if winMLWR (s, a) then stayProd s a else 0) / M)
            else 0 := by
        rw [show (∑ ω ∈ E, Q ω) = ∑ ω : Ω, if isGoodSecret n k ℓ ω.1 ∧ winMLWR ω then Q ω else 0 by
          simp only [E, G, Finset.sum_filter, ite_and]]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun s _ => ?_
        by_cases hg : isGoodSecret n k ℓ s
        · rw [ite_eq_left hg]
          simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [hg, true_and, Q, P]
          by_cases hw : winMLWR (s, a)
          · rw [ite_eq_left hw, ite_eq_left hw]; ring
          · rw [ite_eq_right hw, ite_eq_right hw]; ring
        · rw [ite_eq_right hg]
          exact Finset.sum_eq_zero fun a _ => by simp only [hg, false_and, ↓reduceIte]
      rw [heq]
      refine Finset.sum_le_sum fun s _ => ?_
      by_cases hg : isGoodSecret n k ℓ s
      · rw [ite_eq_left hg]
      · rw [ite_eq_right hg]
        refine mul_nonneg (ψ.hnonneg s) (div_nonneg (Finset.sum_nonneg fun a _ => ?_) hMpos.le)
        split_ifs
        · exact (hstay_pos s a).le
        · exact le_rfl
    refine le_trans hE_rew ?_
    unfold advMLWE
    refine Finset.sum_le_sum fun s _ => ?_
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => hstay_le_mlwe s a) hMpos.le)
      (ψ.hnonneg s)
  -- Evaluate the Rényi partition sum on `G` using `parity_invisibility_rq_ideal`.
  let F (v : Fin n → ZMod K) : ℚ := ∏ i : Fin n, (pStay K B χ (zmodToFin (v i)))⁻¹ ^ (α - 1)
  have hF_inv : CoordReflectInvariant K n F := by
    intro i v
    unfold F
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hji : j = i
    · subst hji
      rw [Function.update_self, zmodToFin_neg_sub_one, pStay_reflect_symm]
    · rw [Function.update_of_ne hji]
  have hF_avg : (∑ v : Fin n → ZMod K, F v) / ((K : ℚ) ^ n) = (rhoAlpha K B α χ) ^ n := by
    unfold F rhoAlpha
    rw [← Fintype.prod_sum
      (fun (_ : Fin n) (z : ZMod K) => (pStay K B χ (zmodToFin z))⁻¹ ^ (α - 1)),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← div_pow]
    congr 2
    let ez : ZMod K ≃ Fin K :=
      { toFun := zmodToFin
        invFun := fun offset => (offset.val : ZMod K)
        left_inv := fun z => ZMod.natCast_zmod_val z
        right_inv := fun offset => Fin.ext (ZMod.val_natCast_of_lt offset.isLt) }
    exact Equiv.sum_comp ez (fun offset => (pStay K B χ offset)⁻¹ ^ (α - 1))
  have hG_ub :
      ∑ ω ∈ G, P ω ^ α * (Q ω)⁻¹ ^ (α - 1) ≤ (rhoAlpha K B α χ) ^ (2 ^ r * m) := by
    have hterm_eq : ∀ ω : Ω,
        P ω ^ α * (Q ω)⁻¹ ^ (α - 1) =
        ψ.prob ω.1 *
          ((∏ t : Fin m, F (fun i => castK (innerCoeff n k ℓ hn (ω.2 t) ω.1 i) + cK i)) / M) := by
      intro ω
      have hspos : 0 < stayProd ω.1 ω.2 := hstay_pos ω.1 ω.2
      have hprod_inv :
          (stayProd ω.1 ω.2)⁻¹ ^ (α - 1) =
          ∏ t : Fin m, F (fun i => castK (innerCoeff n k ℓ hn (ω.2 t) ω.1 i) + cK i) := by
        unfold stayProd F
        simp only [Finset.prod_inv_distrib, Finset.prod_pow]
      dsimp only [Q, P]
      rw [mul_inv, mul_pow, ← mul_assoc, hprod_inv]
      rcases eq_or_lt_of_le (ψ.hnonneg ω.1) with hψ0 | hψpos
      · rw [← hψ0, zero_div, zero_pow (by omega : α ≠ 0)]
        ring
      · have hPpos : 0 < ψ.prob ω.1 / M := div_pos hψpos hMpos
        have hpow : (ψ.prob ω.1 / M) ^ α = (ψ.prob ω.1 / M) * (ψ.prob ω.1 / M) ^ (α - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ α), pow_succ']
        rw [hpow, inv_pow]
        have hcancel : (ψ.prob ω.1 / M) ^ (α - 1) * ((ψ.prob ω.1 / M) ^ (α - 1))⁻¹ = 1 :=
          mul_inv_cancel₀ (pow_ne_zero (α - 1) hPpos.ne')
        calc (ψ.prob ω.1 / M) * (ψ.prob ω.1 / M) ^ (α - 1) * ((ψ.prob ω.1 / M) ^ (α - 1))⁻¹ *
              (∏ t : Fin m, F (fun i => castK (innerCoeff n k ℓ hn (ω.2 t) ω.1 i) + cK i))
            = (ψ.prob ω.1 / M) *
              ((ψ.prob ω.1 / M) ^ (α - 1) * ((ψ.prob ω.1 / M) ^ (α - 1))⁻¹) *
              (∏ t : Fin m,
                F (fun i => castK (innerCoeff n k ℓ hn (ω.2 t) ω.1 i) + cK i)) := by ring
          _ = (ψ.prob ω.1 / M) * 1 *
              (∏ t : Fin m, F (fun i => castK (innerCoeff n k ℓ hn (ω.2 t) ω.1 i) + cK i)) := by
                rw [hcancel]
          _ = ψ.prob ω.1 *
              ((∏ t : Fin m,
                F (fun i => castK (innerCoeff n k ℓ hn (ω.2 t) ω.1 i) + cK i)) / M) := by
                ring
    have hsum_rew :
        ∑ ω ∈ G, P ω ^ α * (Q ω)⁻¹ ^ (α - 1) =
        ∑ s : Fin ℓ → Rq n k,
          if isGoodSecret n k ℓ s
          then ψ.prob s * (rhoAlpha K B α χ) ^ (2 ^ r * m)
          else 0 := by
      rw [show (∑ ω ∈ G, P ω ^ α * (Q ω)⁻¹ ^ (α - 1)) =
        ∑ ω : Ω, if isGoodSecret n k ℓ ω.1 then P ω ^ α * (Q ω)⁻¹ ^ (α - 1) else 0 by
        simp only [G, Finset.sum_filter]]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hg : isGoodSecret n k ℓ s
      · rw [ite_eq_left hg]
        have hinner_eq :
            (∑ a : Fin m → Fin ℓ → Rq n k, P (s, a) ^ α * (Q (s, a))⁻¹ ^ (α - 1)) =
            ψ.prob s *
              ((∑ a : Fin m → Fin ℓ → Rq n k,
                ∏ t : Fin m, F (fun i => castK (innerCoeff n k ℓ hn (a t) s i) + cK i)) / M) := by
          simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [hterm_eq (s, a)]
          ring
        simp only [hg, ↓reduceIte]
        rw [hinner_eq]
        congr 1
        rw [avg_pi_prod m (fun a0 : Fin ℓ → Rq n k =>
          F (fun i => castK (innerCoeff n k ℓ hn a0 s i) + cK i))]
        have hpar := parity_invisibility_rq_ideal hκ1 hκk s hg F hF_inv cK
        have hpar' :
            (∑ a0 : Fin ℓ → Rq n k, F (fun i => castK (innerCoeff n k ℓ hn a0 s i) + cK i)) /
              (Fintype.card (Fin ℓ → Rq n k) : ℚ) =
            (∑ v : Fin n → ZMod K, F v) / ((K : ℚ) ^ n) := by
          simpa only [n, K, castK, innerCoeff, Nat.cast_pow, Nat.cast_ofNat] using hpar
        rw [hpar', hF_avg, ← pow_mul]
      · simp only [hg, ↓reduceIte, Finset.sum_const_zero]
    rw [hsum_rew]
    have hrho_nn : 0 ≤ rhoAlpha K B α χ :=
      div_nonneg (Finset.sum_nonneg fun offset _ =>
        pow_nonneg (inv_nonneg.mpr (pStay_nonneg K B χ offset)) (α - 1)) hKpos.le
    calc (∑ s : Fin ℓ → Rq n k,
            if isGoodSecret n k ℓ s then ψ.prob s * (rhoAlpha K B α χ) ^ (2 ^ r * m) else 0)
        ≤ ∑ s : Fin ℓ → Rq n k, ψ.prob s * (rhoAlpha K B α χ) ^ (2 ^ r * m) := by
            refine Finset.sum_le_sum fun s _ => ?_
            split_ifs
            · exact le_rfl
            · exact mul_nonneg (ψ.hnonneg s) (pow_nonneg hrho_nn _)
      _ = (∑ s : Fin ℓ → Rq n k, ψ.prob s) * (rhoAlpha K B α χ) ^ (2 ^ r * m) := by
            rw [← Finset.sum_mul]
      _ = (rhoAlpha K B α χ) ^ (2 ^ r * m) := by rw [ψ.hsum, one_mul]
  -- Combine the restricted Hölder, lower, upper, and partition-sum bounds.
  have hrho_nn : 0 ≤ rhoAlpha K B α χ :=
    div_nonneg (Finset.sum_nonneg fun offset _ =>
      pow_nonneg (inv_nonneg.mpr (pStay_nonneg K B χ offset)) (α - 1)) hKpos.le
  have hQ_sum_nn : 0 ≤ ∑ ω ∈ E, Q ω :=
    Finset.sum_nonneg fun ω _ =>
      mul_nonneg (div_nonneg (ψ.hnonneg ω.1) hMpos.le) (hstay_pos ω.1 ω.2).le
  calc (max 0 (advMLWR n k κ ℓ m ψ c A - pBad n k ℓ ψ)) ^ α
      ≤ (∑ ω ∈ E, P ω) ^ α := pow_le_pow_left₀ (le_max_left _ _) hP_lb α
    _ ≤ (∑ ω ∈ G, P ω ^ α * (Q ω)⁻¹ ^ (α - 1)) * (∑ ω ∈ E, Q ω) ^ (α - 1) := hholder
    _ ≤ (rhoAlpha K B α χ) ^ (2 ^ r * m) *
          (advMLWE n k ℓ m B ψ χ (roundAdv n k κ ℓ m c A)) ^ (α - 1) :=
        mul_le_mul hG_ub (pow_le_pow_left₀ hQ_sum_nn hQ_ub (α - 1))
          (pow_nonneg hQ_sum_nn _) (pow_nonneg hrho_nn _)

/-- `search_mlwe_to_mlwr_prob_le` specialized to `2 * B ≤ 2 ^ κ`, discharging stay-probability
positivity directly from `pStay_pos_of_two_mul_le`. -/
theorem search_mlwe_to_mlwr_prob_le_of_two_mul_le {r k κ ℓ m B α : ℕ}
    (hκ1 : 1 ≤ κ) (hκk : κ ≤ k) (hB : 2 * B ≤ 2 ^ κ) (hα : 2 ≤ α)
    (ψ : SecretPMF (2 ^ r) k ℓ) (χ : NoisePMF B) (c : ZMod (2 ^ k))
    (A : (Fin m → (Fin ℓ → Rq (2 ^ r) k) × (Fin (2 ^ r) → ZMod (2 ^ (k - κ)))) →
      (Fin ℓ → Rq (2 ^ r) k)) :
    (max 0 (advMLWR (2 ^ r) k κ ℓ m ψ c A - pBad (2 ^ r) k ℓ ψ)) ^ α ≤
      (rhoAlpha (2 ^ κ) B α χ) ^ (2 ^ r * m) *
        (advMLWE (2 ^ r) k ℓ m B ψ χ (roundAdv (2 ^ r) k κ ℓ m c A)) ^ (α - 1) :=
  search_mlwe_to_mlwr_prob_le hκ1 hκk hα ψ χ
    (fun offset => (pStay_pos_of_two_mul_le χ hB offset).2) c A

/-- Nonnegativity of `advMLWE`. -/
lemma advMLWE_nonneg {n k ℓ m B : ℕ} [NeZero n] (ψ : SecretPMF n k ℓ) (χ : NoisePMF B)
    (Badv : (Fin m → (Fin ℓ → Rq n k) × (Fin n → ZMod (2 ^ k))) → (Fin ℓ → Rq n k)) :
    0 ≤ advMLWE n k ℓ m B ψ χ Badv := by
  refine Finset.sum_nonneg fun s _ =>
    mul_nonneg (ψ.hnonneg s) (div_nonneg (Finset.sum_nonneg fun a _ =>
      Finset.sum_nonneg fun e _ => mul_nonneg (noiseVecProb_nonneg χ e) (by
        split_ifs <;> norm_num)) (Nat.cast_nonneg _))

/-- **Kopis-768 PK Search-MLWR capstone** (`n = 256, ℓ = 3, k = 13, κ = 3, m = 3, α = 4`,
`CBD₄` secret and `CBD₁` MLWE noise). Certifies `pBad = (1 / 2) ^ 768`,
`rhoAlpha 8 1 4 cbd1 = 145 / 108`, and the explicit pure-`ℚ` bound
`(max 0 (advMLWR - (1 / 2) ^ 768)) ^ 4 ≤ 2 ^ 327 * advMLWE ^ 3` for every adversary `A` and
rounding shift `c` (floor `c = 0` or Kopis nearest `c = 4`). -/
theorem kopis768_pk_search_mlwr_capstone (c : ZMod (2 ^ 13))
    (A : (Fin 3 → (Fin 3 → Rq 256 13) × (Fin 256 → ZMod (2 ^ 10))) → (Fin 3 → Rq 256 13)) :
    let ψ := prodSecretPMF 256 13 3 (noiseCoeffPMF 4 13 cbd4)
      (noiseCoeffPMF_nonneg 4 13 cbd4) (noiseCoeffPMF_sum 4 13 cbd4)
    pBad 256 13 3 ψ = (1 / 2 : ℚ) ^ 768 ∧
    rhoAlpha 8 1 4 cbd1 = 145 / 108 ∧
    (max 0 (advMLWR 256 13 3 3 3 ψ c A - (1 / 2 : ℚ) ^ 768)) ^ 4 ≤
      2 ^ 327 * (advMLWE 256 13 3 3 1 ψ cbd1 (roundAdv 256 13 3 3 3 c A)) ^ 3 := by
  intro ψ
  have hbad : pBad 256 13 3 ψ = (1 / 2 : ℚ) ^ 768 := pBad_cbd4_eq 256 13 3 (by omega)
  refine ⟨hbad, rho4_cbd1_K8_eq, ?_⟩
  have hred := search_mlwe_to_mlwr_prob_le_of_two_mul_le (r := 8) (k := 13) (κ := 3)
    (ℓ := 3) (m := 3) (B := 1) (α := 4)
    (by omega) (by omega) (by omega) (by omega) ψ cbd1 c A
  change (max 0 (advMLWR 256 13 3 3 3 ψ c A - pBad 256 13 3 ψ)) ^ 4 ≤
    (rhoAlpha 8 1 4 cbd1) ^ 768 *
      (advMLWE 256 13 3 3 1 ψ cbd1 (roundAdv 256 13 3 3 3 c A)) ^ 3 at hred
  rw [hbad] at hred
  refine le_trans hred ?_
  exact mul_le_mul_of_nonneg_right rho4_cbd1_K8_pow_768_le
    (pow_nonneg (advMLWE_nonneg ψ cbd1 (roundAdv 256 13 3 3 3 c A)) 3)

/-- **Kopis rank-7 `K = 8` Search-MLWR capstone** (`n = 256, ℓ = 7, m = 7, N = 1792, k = 13,
κ = 3, α = 4`, `CBD₄` secret and `CBD₁` MLWE noise). Certifies `pBad = (1 / 2) ^ 1792` and the
explicit pure-`ℚ` bound `(max 0 (advMLWR - (1 / 2) ^ 1792)) ^ 4 ≤ 2 ^ 763 * advMLWE ^ 3`. -/
theorem kopis_rank7_K8_search_mlwr_capstone (c : ZMod (2 ^ 13))
    (A : (Fin 7 → (Fin 7 → Rq 256 13) × (Fin 256 → ZMod (2 ^ 10))) → (Fin 7 → Rq 256 13)) :
    let ψ := prodSecretPMF 256 13 7 (noiseCoeffPMF 4 13 cbd4)
      (noiseCoeffPMF_nonneg 4 13 cbd4) (noiseCoeffPMF_sum 4 13 cbd4)
    pBad 256 13 7 ψ = (1 / 2 : ℚ) ^ 1792 ∧
    rhoAlpha 8 1 4 cbd1 = 145 / 108 ∧
    (max 0 (advMLWR 256 13 3 7 7 ψ c A - (1 / 2 : ℚ) ^ 1792)) ^ 4 ≤
      2 ^ 763 * (advMLWE 256 13 7 7 1 ψ cbd1 (roundAdv 256 13 3 7 7 c A)) ^ 3 := by
  intro ψ
  have hbad : pBad 256 13 7 ψ = (1 / 2 : ℚ) ^ 1792 := pBad_cbd4_eq 256 13 7 (by omega)
  refine ⟨hbad, rho4_cbd1_K8_eq, ?_⟩
  have hred := search_mlwe_to_mlwr_prob_le_of_two_mul_le (r := 8) (k := 13) (κ := 3)
    (ℓ := 7) (m := 7) (B := 1) (α := 4)
    (by omega) (by omega) (by omega) (by omega) ψ cbd1 c A
  change (max 0 (advMLWR 256 13 3 7 7 ψ c A - pBad 256 13 7 ψ)) ^ 4 ≤
    (rhoAlpha 8 1 4 cbd1) ^ 1792 *
      (advMLWE 256 13 7 7 1 ψ cbd1 (roundAdv 256 13 3 7 7 c A)) ^ 3 at hred
  rw [hbad] at hred
  refine le_trans hred ?_
  exact mul_le_mul_of_nonneg_right rho4_cbd1_K8_pow_1792_le
    (pow_nonneg (advMLWE_nonneg ψ cbd1 (roundAdv 256 13 3 7 7 c A)) 3)

/-- **Kopis rank-8 `K = 8` Search-MLWR capstone** (`n = 256, ℓ = 8, m = 8, N = 2048, k = 13,
κ = 3, α = 4`, `CBD₄` secret and `CBD₁` MLWE noise). Certifies `pBad = (1 / 2) ^ 2048` and the
explicit pure-`ℚ` bound `(max 0 (advMLWR - (1 / 2) ^ 2048)) ^ 4 ≤ 2 ^ 872 * advMLWE ^ 3`. -/
theorem kopis_rank8_K8_search_mlwr_capstone (c : ZMod (2 ^ 13))
    (A : (Fin 8 → (Fin 8 → Rq 256 13) × (Fin 256 → ZMod (2 ^ 10))) → (Fin 8 → Rq 256 13)) :
    let ψ := prodSecretPMF 256 13 8 (noiseCoeffPMF 4 13 cbd4)
      (noiseCoeffPMF_nonneg 4 13 cbd4) (noiseCoeffPMF_sum 4 13 cbd4)
    pBad 256 13 8 ψ = (1 / 2 : ℚ) ^ 2048 ∧
    rhoAlpha 8 1 4 cbd1 = 145 / 108 ∧
    (max 0 (advMLWR 256 13 3 8 8 ψ c A - (1 / 2 : ℚ) ^ 2048)) ^ 4 ≤
      2 ^ 872 * (advMLWE 256 13 8 8 1 ψ cbd1 (roundAdv 256 13 3 8 8 c A)) ^ 3 := by
  intro ψ
  have hbad : pBad 256 13 8 ψ = (1 / 2 : ℚ) ^ 2048 := pBad_cbd4_eq 256 13 8 (by omega)
  refine ⟨hbad, rho4_cbd1_K8_eq, ?_⟩
  have hred := search_mlwe_to_mlwr_prob_le_of_two_mul_le (r := 8) (k := 13) (κ := 3)
    (ℓ := 8) (m := 8) (B := 1) (α := 4)
    (by omega) (by omega) (by omega) (by omega) ψ cbd1 c A
  change (max 0 (advMLWR 256 13 3 8 8 ψ c A - pBad 256 13 8 ψ)) ^ 4 ≤
    (rhoAlpha 8 1 4 cbd1) ^ 2048 *
      (advMLWE 256 13 8 8 1 ψ cbd1 (roundAdv 256 13 3 8 8 c A)) ^ 3 at hred
  rw [hbad] at hred
  refine le_trans hred ?_
  exact mul_le_mul_of_nonneg_right rho4_cbd1_K8_pow_2048_le
    (pow_nonneg (advMLWE_nonneg ψ cbd1 (roundAdv 256 13 3 8 8 c A)) 3)

end ProbDefs

end SearchReduction

end MLWR
