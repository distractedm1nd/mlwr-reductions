module

public import MLWR.Barriers
public import MLWR.ParityInvisibility
public import MLWR.SearchReduction
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Multi-Ring Filtered Search-MLWE to Search-MLWR Reduction

This module extends the pure-`ℚ` Search-MLWE to Search-MLWR reduction from `MLWR.SearchReduction`
to arbitrary reflection-invariant per-ring acceptance filters `g : (Fin n → Fin K) → ℚ`, and
instantiates the framework with a concrete non-product dominating-set filter on `K = 8`.

## Overview

- **Coordinatewise reflection symmetry:** `FilterCoordReflectInvariant`,
  `noiseStayMatrix_reflect_symm`, `stayMass_noiseStayMatrix_reflect_symm`,
  `filterRenyiIntegrand_coordReflectInvariant`, and `avg_filterRenyiIntegrand_eq_filterZAlpha`
  lift reflection symmetry of `g` and `χ` to the Rényi-`α` integrand over `Fin n → ZMod K`.
- **Single-ring marginal acceptance:** `singleRingAcceptProb` and
  `goodSecret_singleRingAcceptProb_eq_gridMean` prove that every good secret accepts a single
  noisy MLWE ring sample with exact probability `gridMean g`.
- **Filtered multi-ring reduction:** `advMLWEAccepted`, `advMLWEFiltered`,
  `advMLWEFiltered_nonneg`, `advMLWEFiltered_le_one`, and `filtered_search_mlwe_to_mlwr_prob_le`
  bound `(max 0 (advMLWR - pBad)) ^ α` by
  `(filterZAlpha (noiseStayMatrix (2 ^ κ) B χ) α g) ^ m * advMLWEFiltered ^ (α - 1)`, modeling
  idealized sequential per-ring rejection sampling (expected `m / gridMean g` MLWE queries on
  every good secret).
- **Concrete non-product witness:** `isBadRes25`, `avoid25Count`, `avoid25Filter`,
  `avoid25Filter_reflect_invariant`, `avoid25_search_mlwe_to_mlwr_prob_le`, and
  `avoid25_n2_beats_direct_capstone` show that rejecting only when both coordinates fall in
  `{2, 5}` is parity-invisible and achieves `16134191 / 9483264 < (145 / 108) ^ 2` at `n = 2`
  (gross per-ring Rényi partition sum; query-complexity `1 / c` accounting is off-Lean).
-/

@[expose] public section

namespace MLWR

open scoped BigOperators

/-! ## Coordinatewise reflection-invariance and `noiseStayMatrix` symmetry -/

/-- Coordinatewise reflection invariance on `Fin n → Fin K`: reversing any single coordinate via
`Fin.rev` (equivalently `b_i ↦ K - 1 - b_i`) leaves `g` unchanged. -/
def FilterCoordReflectInvariant (K n : ℕ) (g : (Fin n → Fin K) → ℚ) : Prop :=
  ∀ (i : Fin n) (b : Fin n → Fin K), g (Function.update b i (Fin.rev (b i))) = g b

/-- Canonical equivalence between `ZMod K` and `Fin K` via `.val`. -/
private def zmodToFinEquiv (K : ℕ) [NeZero K] : ZMod K ≃ Fin K where
  toFun := zmodToFin
  invFun r := (r.val : ZMod K)
  left_inv z := ZMod.natCast_zmod_val z
  right_inv r := Fin.ext (ZMod.val_natCast_of_lt r.isLt)

/-- Involution on `Fin n → Fin K` reversing coordinate `i` via `Fin.rev`. -/
private def updateRevEquiv (K n : ℕ) (i : Fin n) : (Fin n → Fin K) ≃ (Fin n → Fin K) where
  toFun b := Function.update b i (Fin.rev (b i))
  invFun b := Function.update b i (Fin.rev (b i))
  left_inv b := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  right_inv b := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj]

/-- Evaluation rule for `updateRevEquiv`. -/
private lemma updateRevEquiv_apply (K n : ℕ) (i : Fin n) (b : Fin n → Fin K) :
    updateRevEquiv K n i b = Function.update b i (Fin.rev (b i)) := rfl

/-- Reflection symmetry of the 1D stay matrix: reversing both `r` and `b` leaves
`noiseStayMatrix K B χ r b` unchanged for symmetric noise `χ`. -/
lemma noiseStayMatrix_reflect_symm (K B : ℕ) (χ : NoisePMF B) (r b : Fin K) :
    noiseStayMatrix K B χ (Fin.rev r) (Fin.rev b) = noiseStayMatrix K B χ r b := by
  unfold noiseStayMatrix
  rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hr := r.isLt
  have hb := b.isLt
  have hiff :
      (((Fin.rev r).val : ℤ) + noiseToInt (Fin.rev i) = ((Fin.rev b).val : ℤ)) ↔
      ((r.val : ℤ) + noiseToInt i = (b.val : ℤ)) := by
    rw [noiseToInt_rev, Fin.val_rev, Fin.val_rev]
    omega
  simp only [Fin.revPerm_apply, χ.hsym, hiff]

/-- Reflection symmetry lifts through `stayMass`: if `g` is `FilterCoordReflectInvariant`, then
`stayMass (noiseStayMatrix K B χ) g` is also `FilterCoordReflectInvariant`. -/
theorem stayMass_noiseStayMatrix_reflect_symm {K B n : ℕ} (χ : NoisePMF B)
    (g : (Fin n → Fin K) → ℚ) (hg : FilterCoordReflectInvariant K n g) :
    FilterCoordReflectInvariant K n (stayMass (noiseStayMatrix K B χ) g) := by
  intro i r
  unfold stayMass
  rw [← Equiv.sum_comp (updateRevEquiv K n i)]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hk :
      kroneckerMatrix (noiseStayMatrix K B χ) (Function.update r i (Fin.rev (r i)))
        (updateRevEquiv K n i b) = kroneckerMatrix (noiseStayMatrix K B χ) r b := by
    unfold kroneckerMatrix
    rw [updateRevEquiv_apply]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self]
      exact noiseStayMatrix_reflect_symm K B χ (r j) (b j)
    · simp only [Function.update_of_ne hj]
  rw [hk, updateRevEquiv_apply]
  exact congrArg (kroneckerMatrix (noiseStayMatrix K B χ) r b * ·) (hg i b)

/-- Transport of reflection symmetry to `Fin n → ZMod K`: when `g` is
`FilterCoordReflectInvariant`, the Rényi-`α` integrand
`(gridMean g / stayMass (noiseStayMatrix K B χ) g (zmodToFin ∘ v)) ^ (α - 1)` is
`CoordReflectInvariant`. -/
lemma filterRenyiIntegrand_coordReflectInvariant {K B n α : ℕ} [NeZero K]
    (χ : NoisePMF B) (g : (Fin n → Fin K) → ℚ) (hg : FilterCoordReflectInvariant K n g) :
    CoordReflectInvariant K n (fun v : Fin n → ZMod K =>
      (gridMean g / stayMass (noiseStayMatrix K B χ) g (fun i => zmodToFin (v i))) ^ (α - 1)) := by
  intro i v
  have hvec :
      (fun j : Fin n => zmodToFin (Function.update v i (-(v i) - 1) j)) =
      Function.update (fun j : Fin n => zmodToFin (v j)) i (Fin.rev (zmodToFin (v i))) := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp [zmodToFin_neg_sub_one]
    · simp [Function.update_of_ne hj]
  dsimp only
  rw [hvec, stayMass_noiseStayMatrix_reflect_symm χ g hg i (fun j => zmodToFin (v j))]

/-- Uniform average over `Fin n → ZMod K` of the transported Rényi-`α` integrand equals
`filterZAlpha (noiseStayMatrix K B χ) α g`. -/
lemma avg_filterRenyiIntegrand_eq_filterZAlpha {K B n α : ℕ} [NeZero K]
    (χ : NoisePMF B) (g : (Fin n → Fin K) → ℚ) :
    (∑ v : Fin n → ZMod K,
        (gridMean g / stayMass (noiseStayMatrix K B χ) g (fun i => zmodToFin (v i))) ^ (α - 1)) /
      ((K : ℚ) ^ n) =
    filterZAlpha (noiseStayMatrix K B χ) α g := by
  unfold filterZAlpha
  congr 1
  let e : (Fin n → ZMod K) ≃ (Fin n → Fin K) :=
    Equiv.piCongrRight fun _ => zmodToFinEquiv K
  exact Equiv.sum_comp e (fun r => (gridMean g / stayMass (noiseStayMatrix K B χ) g r) ^ (α - 1))

/-! ## Single-ring marginal acceptance probability on good secrets -/

section FilteredMLWE

open scoped Classical

/-- Exact marginal acceptance probability of a single MLWE ring sample `(a0, a0·s + e0)` shifted by
`c` under acceptance filter `g`, for a fixed secret `s : Fin ℓ → Rq n k`. -/
noncomputable def singleRingAcceptProb (n k κ ℓ B : ℕ) [NeZero n] (hκk : κ ≤ k)
    (χ : NoisePMF B) (c : ZMod (2 ^ k)) (g : (Fin n → Fin (2 ^ κ)) → ℚ)
    (s : Fin ℓ → Rq n k) : ℚ :=
  (∑ a0 : Fin ℓ → Rq n k, ∑ e0 : Fin n → Fin (2 * B + 1),
      (∏ i : Fin n, χ.prob (e0 i)) *
        g (fun i => zmodToFin
          (ZMod.castHom (Nat.pow_dvd_pow 2 hκk) (ZMod (2 ^ κ))
            (innerCoeff n k ℓ (NeZero.pos n) a0 s i +
              ((noiseToInt (e0 i) : ℤ) : ZMod (2 ^ k)) + c)))) /
    (Fintype.card (Fin ℓ → Rq n k) : ℚ)

/-- **Exact single-ring marginal acceptance on good secrets.** For `1 ≤ κ ≤ k`, symmetric noise
`χ`, reflection-invariant filter `g`, and any good secret `s`, `singleRingAcceptProb` equals
`gridMean g` identically, independent of `s`, `χ`, and the shift `c`. Stepped through via
`parity_invisibility_rq_ideal` in the body. -/
theorem goodSecret_singleRingAcceptProb_eq_gridMean {r k κ ℓ B : ℕ}
    (hκ1 : 1 ≤ κ) (hκk : κ ≤ k) (χ : NoisePMF B) (c : ZMod (2 ^ k))
    (g : (Fin (2 ^ r) → Fin (2 ^ κ)) → ℚ)
    (hg : FilterCoordReflectInvariant (2 ^ κ) (2 ^ r) g)
    (s : Fin ℓ → Rq (2 ^ r) k) (hgood : isGoodSecret (2 ^ r) k ℓ s) :
    singleRingAcceptProb (2 ^ r) k κ ℓ B hκk χ c g s = gridMean g := by
  let n : ℕ := 2 ^ r
  let K : ℕ := 2 ^ κ
  have hn : 0 < n := pow_pos (by omega) r
  let castK : ZMod (2 ^ k) →+* ZMod K := ZMod.castHom (Nat.pow_dvd_pow 2 hκk) (ZMod K)
  let cK : Fin n → ZMod K := fun _ => castK c
  -- Marginalize over the noise vector `e0` for a fixed mod-`K` shifted inner product `u`.
  let h (u : Fin n → ZMod K) : ℚ :=
    ∑ e0 : Fin n → Fin (2 * B + 1),
      (∏ i : Fin n, χ.prob (e0 i)) *
        g (fun i => zmodToFin (u i + ((noiseToInt (e0 i) : ℤ) : ZMod K)))
  -- Reflection invariance of `h`: negate `e0 i` via `Fin.rev` when reflecting `u i`.
  have hh_inv : CoordReflectInvariant K n h := by
    intro i u
    unfold h
    rw [← Equiv.sum_comp (updateRevEquiv (2 * B + 1) n i)]
    refine Finset.sum_congr rfl fun e0 _ => ?_
    have hprob :
        (∏ j : Fin n, χ.prob (updateRevEquiv (2 * B + 1) n i e0 j)) =
        ∏ j : Fin n, χ.prob (e0 j) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [updateRevEquiv_apply]
      by_cases hj : j = i
      · subst hj
        simp [χ.hsym]
      · simp [Function.update_of_ne hj]
    have harg :
        (fun j : Fin n => zmodToFin
          (Function.update u i (-(u i) - 1) j +
            ((noiseToInt (updateRevEquiv (2 * B + 1) n i e0 j) : ℤ) : ZMod K))) =
        Function.update
          (fun j : Fin n => zmodToFin (u j + ((noiseToInt (e0 j) : ℤ) : ZMod K)))
          i (Fin.rev (zmodToFin (u i + ((noiseToInt (e0 i) : ℤ) : ZMod K)))) := by
      funext j
      rw [updateRevEquiv_apply]
      by_cases hj : j = i
      · subst hj
        simp only [Function.update_self, noiseToInt_rev, Int.cast_neg]
        have hring : -(u j) - 1 + -((noiseToInt (e0 j) : ℤ) : ZMod K) =
            -(u j + ((noiseToInt (e0 j) : ℤ) : ZMod K)) - 1 := by ring
        rw [hring, zmodToFin_neg_sub_one]
      · simp only [Function.update_of_ne hj]
    rw [hprob, harg, hg i _]
  -- Match `singleRingAcceptProb` to the uniform average of `h` along the shifted inner product.
  have hmatch :
      singleRingAcceptProb n k κ ℓ B hκk χ c g s =
      (∑ a0 : Fin ℓ → Rq n k,
        h (fun i => castK (innerCoeff n k ℓ hn a0 s i) + cK i)) /
      (Fintype.card (Fin ℓ → Rq n k) : ℚ) := by
    unfold singleRingAcceptProb h
    congr 1
    refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun e0 _ => ?_
    congr 1
    refine congrArg g (funext fun i => congrArg zmodToFin ?_)
    have hcast :
        castK (innerCoeff n k ℓ hn a0 s i + ((noiseToInt (e0 i) : ℤ) : ZMod (2 ^ k)) + c) =
        castK (innerCoeff n k ℓ hn a0 s i) + cK i + ((noiseToInt (e0 i) : ℤ) : ZMod K) := by
      simp only [cK, map_add, map_intCast]
      ring
    exact hcast
  -- Apply `parity_invisibility_rq_ideal`, swap sums, and shift `u ↦ u + e0` on `Fin n → ZMod K`.
  have hpar := parity_invisibility_rq_ideal hκ1 hκk s hgood h hh_inv cK
  have hpar' :
      (∑ a0 : Fin ℓ → Rq n k, h (fun i => castK (innerCoeff n k ℓ hn a0 s i) + cK i)) /
        (Fintype.card (Fin ℓ → Rq n k) : ℚ) =
      (∑ u : Fin n → ZMod K, h u) / ((K : ℚ) ^ n) := by
    simpa only [n, K, castK, innerCoeff, Nat.cast_pow, Nat.cast_ofNat] using hpar
  have hsum_h : (∑ u : Fin n → ZMod K, h u) = ∑ b : Fin n → Fin K, g b := by
    unfold h
    rw [Finset.sum_comm]
    have hshift : ∀ e0 : Fin n → Fin (2 * B + 1),
        (∑ u : Fin n → ZMod K,
          (∏ i : Fin n, χ.prob (e0 i)) *
            g (fun i => zmodToFin (u i + ((noiseToInt (e0 i) : ℤ) : ZMod K)))) =
        (∏ i : Fin n, χ.prob (e0 i)) * ∑ b : Fin n → Fin K, g b := by
      intro e0
      rw [← Finset.mul_sum]
      congr 1
      let shift : (Fin n → ZMod K) ≃ (Fin n → ZMod K) :=
        Equiv.addRight (fun i => ((noiseToInt (e0 i) : ℤ) : ZMod K))
      have hs1 :
          (∑ u : Fin n → ZMod K,
            g (fun i => zmodToFin (u i + ((noiseToInt (e0 i) : ℤ) : ZMod K)))) =
          ∑ v : Fin n → ZMod K, g (fun i => zmodToFin (v i)) :=
        Equiv.sum_comp shift (fun v => g (fun i => zmodToFin (v i)))
      rw [hs1]
      let efin : (Fin n → ZMod K) ≃ (Fin n → Fin K) :=
        Equiv.piCongrRight fun _ => zmodToFinEquiv K
      exact Equiv.sum_comp efin g
    simp_rw [hshift, ← Finset.sum_mul]
    have hprob_sum : (∑ e0 : Fin n → Fin (2 * B + 1), ∏ i : Fin n, χ.prob (e0 i)) = 1 := by
      rw [← Fintype.prod_sum (fun (_ : Fin n) (ei : Fin (2 * B + 1)) => χ.prob ei)]
      simp [χ.hsum]
    rw [hprob_sum, one_mul]
  rw [hmatch, hpar', hsum_h]
  rfl

/-! ## Filtered Search-MLWE experiment and multi-ring reduction -/

/-- Joint acceptance-and-win probability when `0 ≤ g ≤ 1` (and importance-weighted win mass for
general nonnegative `g`) that `m` independent MLWE samples `(a_t, a_t·s + e_t)` are simultaneously
accepted (weighted by `g` on each ring's shifted mod-`2 ^ κ` noisy residue vector) and adversary
`Badv` recovers `s`. -/
noncomputable def advMLWEAccepted (n k κ ℓ m B : ℕ) [NeZero n] (hκk : κ ≤ k)
    (ψ : SecretPMF n k ℓ) (χ : NoisePMF B) (c : ZMod (2 ^ k))
    (g : (Fin n → Fin (2 ^ κ)) → ℚ)
    (Badv : (Fin m → (Fin ℓ → Rq n k) × (Fin n → ZMod (2 ^ k))) → (Fin ℓ → Rq n k)) : ℚ :=
  ∑ s : Fin ℓ → Rq n k, ψ.prob s *
    ((∑ a : Fin m → Fin ℓ → Rq n k, ∑ e : Fin m → Fin n → Fin (2 * B + 1),
        noiseVecProb χ e *
          (∏ t : Fin m,
            g (fun i => zmodToFin
              (ZMod.castHom (Nat.pow_dvd_pow 2 hκk) (ZMod (2 ^ κ))
                (innerCoeff n k ℓ (NeZero.pos n) (a t) s i +
                  ((noiseToInt (e t i) : ℤ) : ZMod (2 ^ k)) + c)))) *
          if Badv (fun t => (a t, fun i =>
            innerCoeff n k ℓ (NeZero.pos n) (a t) s i +
              ((noiseToInt (e t i) : ℤ) : ZMod (2 ^ k)))) = s
          then (1 : ℚ) else 0) /
      (Fintype.card (Fin m → Fin ℓ → Rq n k) : ℚ))

/-- Conditional winning probability of `Badv` under sequential per-ring rejection sampling with
filter `g`: for each secret `s ~ ψ`, normalizes the `m`-ring accepted-and-win mass by the exact
per-secret `m`-ring acceptance rate `(singleRingAcceptProb ... s) ^ m` (which equals
`(gridMean g) ^ m` on every good secret by `goodSecret_singleRingAcceptProb_eq_gridMean`). -/
noncomputable def advMLWEFiltered (n k κ ℓ m B : ℕ) [NeZero n] (hκk : κ ≤ k)
    (ψ : SecretPMF n k ℓ) (χ : NoisePMF B) (c : ZMod (2 ^ k))
    (g : (Fin n → Fin (2 ^ κ)) → ℚ)
    (Badv : (Fin m → (Fin ℓ → Rq n k) × (Fin n → ZMod (2 ^ k))) → (Fin ℓ → Rq n k)) : ℚ :=
  ∑ s : Fin ℓ → Rq n k, ψ.prob s *
    (((∑ a : Fin m → Fin ℓ → Rq n k, ∑ e : Fin m → Fin n → Fin (2 * B + 1),
        noiseVecProb χ e *
          (∏ t : Fin m,
            g (fun i => zmodToFin
              (ZMod.castHom (Nat.pow_dvd_pow 2 hκk) (ZMod (2 ^ κ))
                (innerCoeff n k ℓ (NeZero.pos n) (a t) s i +
                  ((noiseToInt (e t i) : ℤ) : ZMod (2 ^ k)) + c)))) *
          if Badv (fun t => (a t, fun i =>
            innerCoeff n k ℓ (NeZero.pos n) (a t) s i +
              ((noiseToInt (e t i) : ℤ) : ZMod (2 ^ k)))) = s
          then (1 : ℚ) else 0) /
      (Fintype.card (Fin m → Fin ℓ → Rq n k) : ℚ)) /
      (singleRingAcceptProb n k κ ℓ B hκk χ c g s) ^ m)

/-- Nonnegativity of `singleRingAcceptProb` for any nonnegative filter `g`. -/
private lemma singleRingAcceptProb_nonneg {n k κ ℓ B : ℕ} [NeZero n] (hκk : κ ≤ k)
    (χ : NoisePMF B) (c : ZMod (2 ^ k)) (g : (Fin n → Fin (2 ^ κ)) → ℚ)
    (hg_nonneg : ∀ b, 0 ≤ g b) (s : Fin ℓ → Rq n k) :
    0 ≤ singleRingAcceptProb n k κ ℓ B hκk χ c g s := by
  unfold singleRingAcceptProb
  refine div_nonneg (Finset.sum_nonneg fun a0 _ => Finset.sum_nonneg fun e0 _ => ?_)
    (Nat.cast_nonneg _)
  exact mul_nonneg (Finset.prod_nonneg fun i _ => χ.hnonneg (e0 i)) (hg_nonneg _)

/-- Averaging a product over `m` independent draws factors into the `m`-th power of the
single-draw average. -/
private lemma avg_pi_prod_filter {α : Type*} [Fintype α] (m : ℕ) (f : α → ℚ) :
    (∑ a : Fin m → α, ∏ t : Fin m, f (a t)) / (Fintype.card (Fin m → α) : ℚ) =
      ((∑ x : α, f x) / (Fintype.card α : ℚ)) ^ m := by
  rw [← Fintype.prod_sum (fun (_ : Fin m) (x : α) => f x),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Nat.cast_pow, div_pow]

/-- Nonnegativity of `advMLWEFiltered` for any nonnegative filter `g`. -/
lemma advMLWEFiltered_nonneg {n k κ ℓ m B : ℕ} [NeZero n] (hκk : κ ≤ k)
    (ψ : SecretPMF n k ℓ) (χ : NoisePMF B) (c : ZMod (2 ^ k))
    (g : (Fin n → Fin (2 ^ κ)) → ℚ) (hg_nonneg : ∀ b, 0 ≤ g b)
    (Badv : (Fin m → (Fin ℓ → Rq n k) × (Fin n → ZMod (2 ^ k))) → (Fin ℓ → Rq n k)) :
    0 ≤ advMLWEFiltered n k κ ℓ m B hκk ψ χ c g Badv := by
  unfold advMLWEFiltered
  refine Finset.sum_nonneg fun s _ => mul_nonneg (ψ.hnonneg s) (div_nonneg (div_nonneg
    (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun e _ =>
      mul_nonneg (mul_nonneg (noiseVecProb_nonneg χ e)
        (Finset.prod_nonneg fun t _ => hg_nonneg _)) (by split_ifs <;> norm_num))
    (Nat.cast_nonneg _))
    (pow_nonneg (singleRingAcceptProb_nonneg hκk χ c g hg_nonneg s) m))

/-- `advMLWEFiltered` is bounded above by `1` for every nonnegative filter `g`, without needing
`g ≤ 1`, because each secret's accepted-and-win mass is at most its total acceptance mass
`(singleRingAcceptProb ... s) ^ m`. -/
theorem advMLWEFiltered_le_one {n k κ ℓ m B : ℕ} [NeZero n] (hκk : κ ≤ k)
    (ψ : SecretPMF n k ℓ) (χ : NoisePMF B) (c : ZMod (2 ^ k))
    (g : (Fin n → Fin (2 ^ κ)) → ℚ) (hg_nonneg : ∀ b, 0 ≤ g b)
    (Badv : (Fin m → (Fin ℓ → Rq n k) × (Fin n → ZMod (2 ^ k))) → (Fin ℓ → Rq n k)) :
    advMLWEFiltered n k κ ℓ m B hκk ψ χ c g Badv ≤ 1 := by
  unfold advMLWEFiltered
  calc (∑ s : Fin ℓ → Rq n k, ψ.prob s *
          (((∑ a : Fin m → Fin ℓ → Rq n k, ∑ e : Fin m → Fin n → Fin (2 * B + 1),
              noiseVecProb χ e *
                (∏ t : Fin m,
                  g (fun i => zmodToFin
                    (ZMod.castHom (Nat.pow_dvd_pow 2 hκk) (ZMod (2 ^ κ))
                      (innerCoeff n k ℓ (NeZero.pos n) (a t) s i +
                        ((noiseToInt (e t i) : ℤ) : ZMod (2 ^ k)) + c)))) *
                if Badv (fun t => (a t, fun i =>
                  innerCoeff n k ℓ (NeZero.pos n) (a t) s i +
                    ((noiseToInt (e t i) : ℤ) : ZMod (2 ^ k)))) = s
                then (1 : ℚ) else 0) /
            (Fintype.card (Fin m → Fin ℓ → Rq n k) : ℚ)) /
            (singleRingAcceptProb n k κ ℓ B hκk χ c g s) ^ m))
      ≤ ∑ s : Fin ℓ → Rq n k, ψ.prob s * 1 := by
          refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (ψ.hnonneg s)
          -- Drop the winning indicator to bound the numerator by `(singleRingAcceptProb s) ^ m`.
          have hnum_le :
              (∑ a : Fin m → Fin ℓ → Rq n k, ∑ e : Fin m → Fin n → Fin (2 * B + 1),
                  noiseVecProb χ e *
                    (∏ t : Fin m,
                      g (fun i => zmodToFin
                        (ZMod.castHom (Nat.pow_dvd_pow 2 hκk) (ZMod (2 ^ κ))
                          (innerCoeff n k ℓ (NeZero.pos n) (a t) s i +
                            ((noiseToInt (e t i) : ℤ) : ZMod (2 ^ k)) + c)))) *
                    if Badv (fun t => (a t, fun i =>
                      innerCoeff n k ℓ (NeZero.pos n) (a t) s i +
                        ((noiseToInt (e t i) : ℤ) : ZMod (2 ^ k)))) = s
                    then (1 : ℚ) else 0) /
                (Fintype.card (Fin m → Fin ℓ → Rq n k) : ℚ) ≤
              (singleRingAcceptProb n k κ ℓ B hκk χ c g s) ^ m := by
            have hdrop :
                (∑ a : Fin m → Fin ℓ → Rq n k, ∑ e : Fin m → Fin n → Fin (2 * B + 1),
                    noiseVecProb χ e *
                      (∏ t : Fin m,
                        g (fun i => zmodToFin
                          (ZMod.castHom (Nat.pow_dvd_pow 2 hκk) (ZMod (2 ^ κ))
                            (innerCoeff n k ℓ (NeZero.pos n) (a t) s i +
                              ((noiseToInt (e t i) : ℤ) : ZMod (2 ^ k)) + c)))) *
                      if Badv (fun t => (a t, fun i =>
                        innerCoeff n k ℓ (NeZero.pos n) (a t) s i +
                          ((noiseToInt (e t i) : ℤ) : ZMod (2 ^ k)))) = s
                      then (1 : ℚ) else 0) ≤
                ∑ a : Fin m → Fin ℓ → Rq n k, ∑ e : Fin m → Fin n → Fin (2 * B + 1),
                    noiseVecProb χ e *
                      ∏ t : Fin m,
                        g (fun i => zmodToFin
                          (ZMod.castHom (Nat.pow_dvd_pow 2 hκk) (ZMod (2 ^ κ))
                            (innerCoeff n k ℓ (NeZero.pos n) (a t) s i +
                              ((noiseToInt (e t i) : ℤ) : ZMod (2 ^ k)) + c))) := by
              refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun e _ => ?_
              have hnn : 0 ≤ noiseVecProb χ e *
                  ∏ t : Fin m, g (fun i => zmodToFin
                    (ZMod.castHom (Nat.pow_dvd_pow 2 hκk) (ZMod (2 ^ κ))
                      (innerCoeff n k ℓ (NeZero.pos n) (a t) s i +
                        ((noiseToInt (e t i) : ℤ) : ZMod (2 ^ k)) + c))) :=
                mul_nonneg (noiseVecProb_nonneg χ e) (Finset.prod_nonneg fun t _ => hg_nonneg _)
              split_ifs
              · linarith
              · linarith
            have hfact :
                (∑ a : Fin m → Fin ℓ → Rq n k, ∑ e : Fin m → Fin n → Fin (2 * B + 1),
                    noiseVecProb χ e *
                      ∏ t : Fin m,
                        g (fun i => zmodToFin
                          (ZMod.castHom (Nat.pow_dvd_pow 2 hκk) (ZMod (2 ^ κ))
                            (innerCoeff n k ℓ (NeZero.pos n) (a t) s i +
                              ((noiseToInt (e t i) : ℤ) : ZMod (2 ^ k)) + c)))) /
                  (Fintype.card (Fin m → Fin ℓ → Rq n k) : ℚ) =
                (singleRingAcceptProb n k κ ℓ B hκk χ c g s) ^ m := by
              have hinner : ∀ a : Fin m → Fin ℓ → Rq n k,
                  (∑ e : Fin m → Fin n → Fin (2 * B + 1),
                      noiseVecProb χ e *
                        ∏ t : Fin m,
                          g (fun i => zmodToFin
                            (ZMod.castHom (Nat.pow_dvd_pow 2 hκk) (ZMod (2 ^ κ))
                              (innerCoeff n k ℓ (NeZero.pos n) (a t) s i +
                                ((noiseToInt (e t i) : ℤ) : ZMod (2 ^ k)) + c)))) =
                  ∏ t : Fin m, ∑ e0 : Fin n → Fin (2 * B + 1),
                    (∏ i : Fin n, χ.prob (e0 i)) *
                      g (fun i => zmodToFin
                        (ZMod.castHom (Nat.pow_dvd_pow 2 hκk) (ZMod (2 ^ κ))
                          (innerCoeff n k ℓ (NeZero.pos n) (a t) s i +
                            ((noiseToInt (e0 i) : ℤ) : ZMod (2 ^ k)) + c))) := by
                intro a
                have hprod_mul : ∀ e : Fin m → Fin n → Fin (2 * B + 1),
                    noiseVecProb χ e *
                      ∏ t : Fin m,
                        g (fun i => zmodToFin
                          (ZMod.castHom (Nat.pow_dvd_pow 2 hκk) (ZMod (2 ^ κ))
                            (innerCoeff n k ℓ (NeZero.pos n) (a t) s i +
                              ((noiseToInt (e t i) : ℤ) : ZMod (2 ^ k)) + c))) =
                    ∏ t : Fin m,
                      (∏ i : Fin n, χ.prob (e t i)) *
                        g (fun i => zmodToFin
                          (ZMod.castHom (Nat.pow_dvd_pow 2 hκk) (ZMod (2 ^ κ))
                            (innerCoeff n k ℓ (NeZero.pos n) (a t) s i +
                              ((noiseToInt (e t i) : ℤ) : ZMod (2 ^ k)) + c))) := by
                  intro e
                  unfold noiseVecProb
                  rw [← Finset.prod_mul_distrib]
                simp_rw [hprod_mul]
                exact (Fintype.prod_sum (fun (t : Fin m) (e0 : Fin n → Fin (2 * B + 1)) =>
                  (∏ i : Fin n, χ.prob (e0 i)) *
                    g (fun i => zmodToFin
                      (ZMod.castHom (Nat.pow_dvd_pow 2 hκk) (ZMod (2 ^ κ))
                        (innerCoeff n k ℓ (NeZero.pos n) (a t) s i +
                          ((noiseToInt (e0 i) : ℤ) : ZMod (2 ^ k)) + c))))).symm
              simp_rw [hinner]
              exact avg_pi_prod_filter m (fun a0 : Fin ℓ → Rq n k =>
                ∑ e0 : Fin n → Fin (2 * B + 1),
                  (∏ i : Fin n, χ.prob (e0 i)) *
                    g (fun i => zmodToFin
                      (ZMod.castHom (Nat.pow_dvd_pow 2 hκk) (ZMod (2 ^ κ))
                        (innerCoeff n k ℓ (NeZero.pos n) a0 s i +
                          ((noiseToInt (e0 i) : ℤ) : ZMod (2 ^ k)) + c))))
            rw [← hfact]
            exact div_le_div_of_nonneg_right hdrop (Nat.cast_nonneg _)
          have hden_nn : 0 ≤ (singleRingAcceptProb n k κ ℓ B hκk χ c g s) ^ m :=
            pow_nonneg (singleRingAcceptProb_nonneg hκk χ c g hg_nonneg s) m
          rcases eq_or_lt_of_le hden_nn with hden0 | hden_pos
          · rw [← hden0, div_zero]
            norm_num
          · exact (div_le_one hden_pos).mpr hnum_le
    _ = 1 := by simp [ψ.hsum]

/-- When an integer error `e` does not wrap modulo `2 ^ κ`, the canonical representative of the
noisy mod-`2 ^ κ` residue equals the unperturbed residue representative plus `e`. -/
private lemma zmodToFin_castHom_add_int_val {k κ : ℕ} (hκk : κ ≤ k)
    (c z : ZMod (2 ^ k)) (e : ℤ)
    (hlo : 0 ≤ ((zmodToFin (ZMod.castHom (Nat.pow_dvd_pow 2 hκk) (ZMod (2 ^ κ)) (z + c))).val : ℤ)
      + e)
    (hhi : ((zmodToFin (ZMod.castHom (Nat.pow_dvd_pow 2 hκk) (ZMod (2 ^ κ)) (z + c))).val : ℤ)
      + e < ((2 ^ κ : ℕ) : ℤ)) :
    ((zmodToFin (ZMod.castHom (Nat.pow_dvd_pow 2 hκk) (ZMod (2 ^ κ))
        (z + (e : ZMod (2 ^ k)) + c))).val : ℤ) =
      ((zmodToFin (ZMod.castHom (Nat.pow_dvd_pow 2 hκk) (ZMod (2 ^ κ)) (z + c))).val : ℤ) + e := by
  let castK : ZMod (2 ^ k) →+* ZMod (2 ^ κ) := ZMod.castHom (Nat.pow_dvd_pow 2 hκk) (ZMod (2 ^ κ))
  let r : Fin (2 ^ κ) := zmodToFin (castK (z + c))
  have hlo' : 0 ≤ (r.val : ℤ) + e := hlo
  have hhi' : (r.val : ℤ) + e < ((2 ^ κ : ℕ) : ℤ) := hhi
  have hcast : castK (z + (e : ZMod (2 ^ k)) + c) = (((r.val : ℤ) + e).toNat : ZMod (2 ^ κ)) := by
    have hadd : z + (e : ZMod (2 ^ k)) + c = (z + c) + (e : ZMod (2 ^ k)) := by ring
    have hto : ((((r.val : ℤ) + e).toNat : ℕ) : ℤ) = (r.val : ℤ) + e := Int.toNat_of_nonneg hlo'
    calc castK (z + (e : ZMod (2 ^ k)) + c)
        = castK (z + c) + (e : ZMod (2 ^ κ)) := by rw [hadd, map_add, map_intCast]
      _ = ((r.val : ℕ) : ZMod (2 ^ κ)) + (e : ZMod (2 ^ κ)) := by
            rw [show (r.val : ℕ) = (castK (z + c)).val from rfl, ZMod.natCast_zmod_val]
      _ = (((r.val : ℤ) + e : ℤ) : ZMod (2 ^ κ)) := by rw [Int.cast_add, Int.cast_natCast]
      _ = (((((r.val : ℤ) + e).toNat : ℕ) : ℤ) : ZMod (2 ^ κ)) := by rw [hto]
      _ = ((((r.val : ℤ) + e).toNat : ℕ) : ZMod (2 ^ κ)) := by rw [Int.cast_natCast]
  have hlt : ((r.val : ℤ) + e).toNat < 2 ^ κ := by omega
  change ((castK (z + (e : ZMod (2 ^ k)) + c)).val : ℤ) = (r.val : ℤ) + e
  rw [hcast, ZMod.val_natCast_of_lt hlt, Int.toNat_of_nonneg hlo']

/-- Single-ring stay-filter identity: summing the noise probability times `g (obs e0)` over all
no-carry noise vectors `e0` equals `stayMass (noiseStayMatrix K B χ) g r`. -/
private lemma sum_ringNoise_stay_filter {n K B : ℕ} (χ : NoisePMF B)
    (g : (Fin n → Fin K) → ℚ) (r : Fin n → Fin K)
    (obs : (Fin n → Fin (2 * B + 1)) → Fin n → Fin K)
    (hobs : ∀ e0,
      (∀ i, 0 ≤ ((r i).val : ℤ) + noiseToInt (e0 i) ∧
            ((r i).val : ℤ) + noiseToInt (e0 i) < (K : ℤ)) →
      ∀ i, ((obs e0 i).val : ℤ) = ((r i).val : ℤ) + noiseToInt (e0 i)) :
    (∑ e0 : Fin n → Fin (2 * B + 1),
      if (∀ i, 0 ≤ ((r i).val : ℤ) + noiseToInt (e0 i) ∧
               ((r i).val : ℤ) + noiseToInt (e0 i) < (K : ℤ))
      then (∏ i : Fin n, χ.prob (e0 i)) * g (obs e0) else 0) =
    stayMass (noiseStayMatrix K B χ) g r := by
  symm
  unfold stayMass kroneckerMatrix noiseStayMatrix
  have hprod : ∀ b : Fin n → Fin K,
      (∏ i : Fin n, ∑ ei : Fin (2 * B + 1),
        if ((r i).val : ℤ) + noiseToInt ei = ((b i).val : ℤ) then χ.prob ei else 0) =
      ∑ e0 : Fin n → Fin (2 * B + 1),
        ∏ i : Fin n,
          if ((r i).val : ℤ) + noiseToInt (e0 i) = ((b i).val : ℤ) then χ.prob (e0 i) else 0 :=
    fun b => Fintype.prod_sum fun i ei =>
      if ((r i).val : ℤ) + noiseToInt ei = ((b i).val : ℤ) then χ.prob ei else 0
  simp_rw [hprod, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e0 _ => ?_
  by_cases hst : ∀ i, 0 ≤ ((r i).val : ℤ) + noiseToInt (e0 i) ∧
                      ((r i).val : ℤ) + noiseToInt (e0 i) < (K : ℤ)
  · rw [ite_eq_left hst, Finset.sum_eq_single (obs e0)]
    · congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [ite_eq_left (hobs e0 hst i).symm]
    · intro b _ hne
      have hex : ∃ i, b i ≠ obs e0 i := by
        by_contra hall
        push Not at hall
        exact hne (funext hall)
      rcases hex with ⟨i0, hi0⟩
      have hneq : ((r i0).val : ℤ) + noiseToInt (e0 i0) ≠ ((b i0).val : ℤ) := by
        rw [← hobs e0 hst i0]
        intro hval
        exact hi0 (Fin.ext (by omega)).symm
      rw [Finset.prod_eq_zero (Finset.mem_univ i0) (ite_eq_right hneq), zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · rw [ite_eq_right hst]
    refine Finset.sum_eq_zero fun b _ => ?_
    push Not at hst
    rcases hst with ⟨i0, hi0⟩
    have hneq : ((r i0).val : ℤ) + noiseToInt (e0 i0) ≠ ((b i0).val : ℤ) := by
      have hb := (b i0).isLt
      intro hval
      have hge : 0 ≤ ((r i0).val : ℤ) + noiseToInt (e0 i0) := by omega
      have hlt := hi0 hge
      omega
    rw [Finset.prod_eq_zero (Finset.mem_univ i0) (ite_eq_right hneq), zero_mul]

/-- Multi-ring stay-filter factorization: summing `noiseVecProb χ e * ∏ t, g (obs t (e t))` over
all `m × n` no-carry noise matrices equals `∏ t, stayMass (noiseStayMatrix K B χ) g (r t)`. -/
private lemma sum_noiseVecProb_stay_filter {n m K B : ℕ} (χ : NoisePMF B)
    (g : (Fin n → Fin K) → ℚ) (r : Fin m → Fin n → Fin K)
    (obs : Fin m → (Fin n → Fin (2 * B + 1)) → Fin n → Fin K)
    (hobs : ∀ t e0,
      (∀ i, 0 ≤ ((r t i).val : ℤ) + noiseToInt (e0 i) ∧
            ((r t i).val : ℤ) + noiseToInt (e0 i) < (K : ℤ)) →
      ∀ i, ((obs t e0 i).val : ℤ) = ((r t i).val : ℤ) + noiseToInt (e0 i)) :
    (∑ e : Fin m → Fin n → Fin (2 * B + 1),
      if (∀ t i, 0 ≤ ((r t i).val : ℤ) + noiseToInt (e t i) ∧
                 ((r t i).val : ℤ) + noiseToInt (e t i) < (K : ℤ))
      then noiseVecProb χ e * (∏ t : Fin m, g (obs t (e t))) else 0) =
    ∏ t : Fin m, stayMass (noiseStayMatrix K B χ) g (r t) := by
  have hrew :
      (∑ e : Fin m → Fin n → Fin (2 * B + 1),
        if (∀ t i, 0 ≤ ((r t i).val : ℤ) + noiseToInt (e t i) ∧
                   ((r t i).val : ℤ) + noiseToInt (e t i) < (K : ℤ))
        then noiseVecProb χ e * (∏ t : Fin m, g (obs t (e t))) else 0) =
      ∑ e : Fin m → Fin n → Fin (2 * B + 1),
        ∏ t : Fin m,
          if (∀ i, 0 ≤ ((r t i).val : ℤ) + noiseToInt (e t i) ∧
                   ((r t i).val : ℤ) + noiseToInt (e t i) < (K : ℤ))
          then (∏ i : Fin n, χ.prob (e t i)) * g (obs t (e t)) else 0 := by
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hall : ∀ t i, 0 ≤ ((r t i).val : ℤ) + noiseToInt (e t i) ∧
                           ((r t i).val : ℤ) + noiseToInt (e t i) < (K : ℤ)
    · rw [ite_eq_left hall]
      unfold noiseVecProb
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun t _ => ?_
      rw [ite_eq_left (hall t)]
    · rw [ite_eq_right hall]
      push Not at hall
      rcases hall with ⟨t0, i0, hbad⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ t0) ?_
      have hnot : ¬(∀ i, 0 ≤ ((r t0 i).val : ℤ) + noiseToInt (e t0 i) ∧
                         ((r t0 i).val : ℤ) + noiseToInt (e t0 i) < (K : ℤ)) :=
        fun h => not_lt.mpr (hbad (h i0).1) (h i0).2
      rw [ite_eq_right hnot]
  rw [hrew, ← Fintype.prod_sum (fun (t : Fin m) (e0 : Fin n → Fin (2 * B + 1)) =>
    if (∀ i, 0 ≤ ((r t i).val : ℤ) + noiseToInt (e0 i) ∧
             ((r t i).val : ℤ) + noiseToInt (e0 i) < (K : ℤ))
    then (∏ i : Fin n, χ.prob (e0 i)) * g (obs t e0) else 0)]
  refine Finset.prod_congr rfl fun t _ =>
    sum_ringNoise_stay_filter χ g (r t) (obs t) (hobs t)

/-- **Filtered Search-MLWE to Search-MLWR reduction.** Over any power-of-two cyclotomic ring
`Rq (2 ^ r) k` (`1 ≤ κ ≤ k`), symmetric noise `χ : NoisePMF B`, secret law `ψ`, integer `2 ≤ α`,
rounding shift `c`, and nonnegative reflection-invariant filter `g` with positive `gridMean g`
and positive `stayMass` everywhere:
`(max 0 (advMLWR - pBad)) ^ α ≤ filterZAlpha ^ m * (advMLWEFiltered (roundAdv c A)) ^ (α - 1)`.
Stepped through via `holder_rat_restricted` and `parity_invisibility_rq_ideal` in the body. -/
theorem filtered_search_mlwe_to_mlwr_prob_le {r k κ ℓ m B α : ℕ}
    (hκ1 : 1 ≤ κ) (hκk : κ ≤ k) (hα : 2 ≤ α)
    (ψ : SecretPMF (2 ^ r) k ℓ) (χ : NoisePMF B) (c : ZMod (2 ^ k))
    (g : (Fin (2 ^ r) → Fin (2 ^ κ)) → ℚ)
    (hg_nonneg : ∀ b, 0 ≤ g b)
    (hmean : 0 < gridMean g)
    (hinv : FilterCoordReflectInvariant (2 ^ κ) (2 ^ r) g)
    (hpos : ∀ offset : Fin (2 ^ r) → Fin (2 ^ κ),
      0 < stayMass (noiseStayMatrix (2 ^ κ) B χ) g offset)
    (A : (Fin m → (Fin ℓ → Rq (2 ^ r) k) × (Fin (2 ^ r) → ZMod (2 ^ (k - κ)))) →
      (Fin ℓ → Rq (2 ^ r) k)) :
    (max 0 (advMLWR (2 ^ r) k κ ℓ m ψ c A - pBad (2 ^ r) k ℓ ψ)) ^ α ≤
      (filterZAlpha (noiseStayMatrix (2 ^ κ) B χ) α g) ^ m *
        (advMLWEFiltered (2 ^ r) k κ ℓ m B hκk ψ χ c g
          (roundAdv (2 ^ r) k κ ℓ m c A)) ^ (α - 1) := by
  let n : ℕ := 2 ^ r
  let K : ℕ := 2 ^ κ
  have hn : 0 < n := pow_pos (by omega) r
  let castK : ZMod (2 ^ k) →+* ZMod K := ZMod.castHom (Nat.pow_dvd_pow 2 hκk) (ZMod K)
  let cK : Fin n → ZMod K := fun _ => castK c
  let M : ℚ := (Fintype.card (Fin m → Fin ℓ → Rq n k) : ℚ)
  have hMpos : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  let rOff (s : Fin ℓ → Rq n k) (a : Fin m → Fin ℓ → Rq n k) (t : Fin m) (i : Fin n) : Fin K :=
    zmodToFin (castK (innerCoeff n k ℓ hn (a t) s i) + cK i)
  -- Per-instance normalized staying ratio across the `m` ring samples.
  let stayRatio (s : Fin ℓ → Rq n k) (a : Fin m → Fin ℓ → Rq n k) : ℚ :=
    ∏ t : Fin m, (stayMass (noiseStayMatrix K B χ) g (rOff s a t) / gridMean g)
  have hstay_pos : ∀ s a, 0 < stayRatio s a := fun s a =>
    Finset.prod_pos fun t _ => div_pos (hpos (rOff s a t)) hmean
  -- Sample space `Ω = (s, a)`, good-secret region `G`, and winning-on-good event `E`.
  let Ω := (Fin ℓ → Rq n k) × (Fin m → Fin ℓ → Rq n k)
  let winMLWR (ω : Ω) : Prop :=
    A (fun t => (ω.2 t, fun i => roundShift k κ c (innerCoeff n k ℓ hn (ω.2 t) ω.1 i))) = ω.1
  let G : Finset Ω := Finset.univ.filter fun ω => isGoodSecret n k ℓ ω.1
  let E : Finset Ω := G.filter fun ω => winMLWR ω
  let P (ω : Ω) : ℚ := ψ.prob ω.1 / M
  let Q (ω : Ω) : ℚ := P ω * stayRatio ω.1 ω.2
  -- Apply `holder_rat_restricted` on `E ⊆ G`.
  have hholder :
      (∑ ω ∈ E, P ω) ^ α ≤
        (∑ ω ∈ G, P ω ^ α * (Q ω)⁻¹ ^ (α - 1)) * (∑ ω ∈ E, Q ω) ^ (α - 1) := by
    refine holder_rat_restricted P Q G E ?_ ?_ (Finset.filter_subset _ _) ?_ hα
    · intro ω _; exact div_nonneg (ψ.hnonneg ω.1) hMpos.le
    · intro ω _; exact mul_nonneg (div_nonneg (ψ.hnonneg ω.1) hMpos.le) (hstay_pos ω.1 ω.2).le
    · intro ω _ hQ0
      exact (mul_eq_zero.mp hQ0).resolve_right (hstay_pos ω.1 ω.2).ne'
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
  -- Upper bound `∑ ω ∈ E, Q ω` by `advMLWEFiltered (roundAdv c A)`.
  have hQ_ub :
      ∑ ω ∈ E, Q ω ≤
        advMLWEFiltered n k κ ℓ m B hκk ψ χ c g (roundAdv n k κ ℓ m c A) := by
    have hstay_le_acc : ∀ (s : Fin ℓ → Rq n k) (a : Fin m → Fin ℓ → Rq n k),
        (if winMLWR (s, a)
         then ∏ t : Fin m, stayMass (noiseStayMatrix K B χ) g (rOff s a t)
         else 0) ≤
        ∑ e : Fin m → Fin n → Fin (2 * B + 1),
          noiseVecProb χ e *
            (∏ t : Fin m,
              g (fun i => zmodToFin
                (castK (innerCoeff n k ℓ hn (a t) s i +
                  ((noiseToInt (e t i) : ℤ) : ZMod (2 ^ k)) + c)))) *
            if roundAdv n k κ ℓ m c A (fun t => (a t, fun i =>
              innerCoeff n k ℓ hn (a t) s i + ((noiseToInt (e t i) : ℤ) : ZMod (2 ^ k)))) = s
            then (1 : ℚ) else 0 := by
      intro s a
      let obs (t : Fin m) (e0 : Fin n → Fin (2 * B + 1)) (i : Fin n) : Fin K :=
        zmodToFin (castK (innerCoeff n k ℓ hn (a t) s i +
          ((noiseToInt (e0 i) : ℤ) : ZMod (2 ^ k)) + c))
      by_cases hw : winMLWR (s, a)
      · rw [ite_eq_left hw]
        have hobs_stay : ∀ t e0,
            (∀ i, 0 ≤ ((rOff s a t i).val : ℤ) + noiseToInt (e0 i) ∧
                  ((rOff s a t i).val : ℤ) + noiseToInt (e0 i) < (K : ℤ)) →
            ∀ i, ((obs t e0 i).val : ℤ) = ((rOff s a t i).val : ℤ) + noiseToInt (e0 i) := by
          intro t e0 hst i
          have hr_eq : rOff s a t i = zmodToFin (castK (innerCoeff n k ℓ hn (a t) s i + c)) := by
            unfold rOff
            simp only [cK, map_add]
          have ⟨hlo, hhi⟩ := hst i
          rw [hr_eq] at hlo hhi ⊢
          exact zmodToFin_castHom_add_int_val hκk c (innerCoeff n k ℓ hn (a t) s i)
            (noiseToInt (e0 i)) hlo hhi
        have hfac :
            (∏ t : Fin m, stayMass (noiseStayMatrix K B χ) g (rOff s a t)) =
            ∑ e : Fin m → Fin n → Fin (2 * B + 1),
              if (∀ t i, 0 ≤ ((rOff s a t i).val : ℤ) + noiseToInt (e t i) ∧
                         ((rOff s a t i).val : ℤ) + noiseToInt (e t i) < (K : ℤ))
              then noiseVecProb χ e * (∏ t : Fin m, g (obs t (e t))) else 0 :=
          (sum_noiseVecProb_stay_filter χ g (rOff s a) obs hobs_stay).symm
        rw [hfac]
        refine Finset.sum_le_sum fun e _ => ?_
        by_cases hst : ∀ t i, 0 ≤ ((rOff s a t i).val : ℤ) + noiseToInt (e t i) ∧
                              ((rOff s a t i).val : ℤ) + noiseToInt (e t i) < (K : ℤ)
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
                  (rOff s a t i).val = (innerCoeff n k ℓ hn (a t) s i + c).val % K := by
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
          refine mul_nonneg (mul_nonneg (noiseVecProb_nonneg χ e)
            (Finset.prod_nonneg fun t _ => hg_nonneg _)) ?_
          split_ifs <;> norm_num
      · rw [ite_eq_right hw]
        refine Finset.sum_nonneg fun e _ =>
          mul_nonneg (mul_nonneg (noiseVecProb_nonneg χ e)
            (Finset.prod_nonneg fun t _ => hg_nonneg _)) ?_
        split_ifs <;> norm_num
    have hstayRatio_eq : ∀ s a,
        stayRatio s a =
          (∏ t : Fin m, stayMass (noiseStayMatrix K B χ) g (rOff s a t)) / (gridMean g) ^ m := by
      intro s a
      unfold stayRatio
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hE_eq :
        ∑ ω ∈ E, Q ω =
        ∑ s : Fin ℓ → Rq n k,
          if isGoodSecret n k ℓ s
          then ψ.prob s *
            (((∑ a : Fin m → Fin ℓ → Rq n k,
                if winMLWR (s, a)
                then ∏ t : Fin m, stayMass (noiseStayMatrix K B χ) g (rOff s a t)
                else 0) / M) /
              (gridMean g) ^ m)
          else 0 := by
      rw [show (∑ ω ∈ E, Q ω) = ∑ ω : Ω, if isGoodSecret n k ℓ ω.1 ∧ winMLWR ω then Q ω else 0 by
        simp only [E, G, Finset.sum_filter, ite_and]]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hg : isGoodSecret n k ℓ s
      · rw [ite_eq_left hg]
        simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [hg, true_and, Q, P, hstayRatio_eq, div_eq_mul_inv]
        by_cases hw : winMLWR (s, a)
        · rw [ite_eq_left hw, ite_eq_left hw]; ring
        · rw [ite_eq_right hw, ite_eq_right hw]; ring
      · rw [ite_eq_right hg]
        exact Finset.sum_eq_zero fun a _ => by simp only [hg, false_and, ↓reduceIte]
    rw [hE_eq]
    unfold advMLWEFiltered
    refine Finset.sum_le_sum fun s _ => ?_
    by_cases hg : isGoodSecret n k ℓ s
    · rw [ite_eq_left hg]
      have hacc_eq : singleRingAcceptProb n k κ ℓ B hκk χ c g s = gridMean g :=
        goodSecret_singleRingAcceptProb_eq_gridMean hκ1 hκk χ c g hinv s hg
      rw [hacc_eq]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right
          (div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => hstay_le_acc s a) hMpos.le)
          (pow_nonneg hmean.le m))
        (ψ.hnonneg s)
    · rw [ite_eq_right hg]
      refine mul_nonneg (ψ.hnonneg s) (div_nonneg (div_nonneg
        (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun e _ =>
          mul_nonneg (mul_nonneg (noiseVecProb_nonneg χ e)
            (Finset.prod_nonneg fun t _ => hg_nonneg _)) (by split_ifs <;> norm_num))
        hMpos.le)
        (pow_nonneg (singleRingAcceptProb_nonneg hκk χ c g hg_nonneg s) m))
  -- Evaluate the Rényi partition sum on `G` using `parity_invisibility_rq_ideal`.
  let F (v : Fin n → ZMod K) : ℚ :=
    (gridMean g / stayMass (noiseStayMatrix K B χ) g (fun i => zmodToFin (v i))) ^ (α - 1)
  have hF_inv : CoordReflectInvariant K n F :=
    filterRenyiIntegrand_coordReflectInvariant χ g hinv
  have hF_avg : (∑ v : Fin n → ZMod K, F v) / ((K : ℚ) ^ n) =
      filterZAlpha (noiseStayMatrix K B χ) α g :=
    avg_filterRenyiIntegrand_eq_filterZAlpha χ g
  have hZ_nn : 0 ≤ filterZAlpha (noiseStayMatrix K B χ) α g :=
    div_nonneg (Finset.sum_nonneg fun r0 _ =>
      pow_nonneg (div_nonneg hmean.le (hpos r0).le) (α - 1)) (by positivity)
  have hG_ub :
      ∑ ω ∈ G, P ω ^ α * (Q ω)⁻¹ ^ (α - 1) ≤
        (filterZAlpha (noiseStayMatrix K B χ) α g) ^ m := by
    have hterm_eq : ∀ ω : Ω,
        P ω ^ α * (Q ω)⁻¹ ^ (α - 1) =
        ψ.prob ω.1 *
          ((∏ t : Fin m, F (fun i => castK (innerCoeff n k ℓ hn (ω.2 t) ω.1 i) + cK i)) / M) := by
      intro ω
      have hprod_inv :
          (stayRatio ω.1 ω.2)⁻¹ ^ (α - 1) =
          ∏ t : Fin m, F (fun i => castK (innerCoeff n k ℓ hn (ω.2 t) ω.1 i) + cK i) := by
        unfold stayRatio F rOff
        rw [← Finset.prod_inv_distrib, ← Finset.prod_pow]
        refine Finset.prod_congr rfl fun t _ => ?_
        rw [inv_div]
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
          then ψ.prob s * (filterZAlpha (noiseStayMatrix K B χ) α g) ^ m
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
        rw [avg_pi_prod_filter m (fun a0 : Fin ℓ → Rq n k =>
          F (fun i => castK (innerCoeff n k ℓ hn a0 s i) + cK i))]
        have hpar := parity_invisibility_rq_ideal hκ1 hκk s hg F hF_inv cK
        have hpar' :
            (∑ a0 : Fin ℓ → Rq n k, F (fun i => castK (innerCoeff n k ℓ hn a0 s i) + cK i)) /
              (Fintype.card (Fin ℓ → Rq n k) : ℚ) =
            (∑ v : Fin n → ZMod K, F v) / ((K : ℚ) ^ n) := by
          simpa only [n, K, castK, innerCoeff, Nat.cast_pow, Nat.cast_ofNat] using hpar
        rw [hpar', hF_avg]
      · simp only [hg, ↓reduceIte, Finset.sum_const_zero]
    rw [hsum_rew]
    calc (∑ s : Fin ℓ → Rq n k,
            if isGoodSecret n k ℓ s
            then ψ.prob s * (filterZAlpha (noiseStayMatrix K B χ) α g) ^ m
            else 0)
        ≤ ∑ s : Fin ℓ → Rq n k, ψ.prob s * (filterZAlpha (noiseStayMatrix K B χ) α g) ^ m := by
            refine Finset.sum_le_sum fun s _ => ?_
            split_ifs
            · exact le_rfl
            · exact mul_nonneg (ψ.hnonneg s) (pow_nonneg hZ_nn m)
      _ = (∑ s : Fin ℓ → Rq n k, ψ.prob s) * (filterZAlpha (noiseStayMatrix K B χ) α g) ^ m := by
            rw [← Finset.sum_mul]
      _ = (filterZAlpha (noiseStayMatrix K B χ) α g) ^ m := by rw [ψ.hsum, one_mul]
  -- Combine the restricted Hölder, lower, upper, and partition-sum bounds.
  have hQ_sum_nn : 0 ≤ ∑ ω ∈ E, Q ω :=
    Finset.sum_nonneg fun ω _ =>
      mul_nonneg (div_nonneg (ψ.hnonneg ω.1) hMpos.le) (hstay_pos ω.1 ω.2).le
  calc (max 0 (advMLWR n k κ ℓ m ψ c A - pBad n k ℓ ψ)) ^ α
      ≤ (∑ ω ∈ E, P ω) ^ α := pow_le_pow_left₀ (le_max_left _ _) hP_lb α
    _ ≤ (∑ ω ∈ G, P ω ^ α * (Q ω)⁻¹ ^ (α - 1)) * (∑ ω ∈ E, Q ω) ^ (α - 1) := hholder
    _ ≤ (filterZAlpha (noiseStayMatrix K B χ) α g) ^ m *
          (advMLWEFiltered n k κ ℓ m B hκk ψ χ c g
            (roundAdv n k κ ℓ m c A)) ^ (α - 1) :=
        mul_le_mul hG_ub (pow_le_pow_left₀ hQ_sum_nn hQ_ub (α - 1))
          (pow_nonneg hQ_sum_nn _) (pow_nonneg hZ_nn m)

end FilteredMLWE

/-! ## Concrete `avoid {2, 5}` non-product dominating-set filter -/

/-- Indicator for the reflection-symmetric residue pair `{2, 5} ⊆ Fin 8`. -/
def isBadRes25 (r : Fin 8) : Bool :=
  r.val == 2 || r.val == 5

/-- Number of coordinates in `b : Fin n → Fin 8` landing in `{2, 5}`. -/
def avoid25Count {n : ℕ} (b : Fin n → Fin 8) : ℕ :=
  (Finset.univ.filter fun i => isBadRes25 (b i)).card

/-- Non-product dominating-set acceptance filter on `Fin n → Fin 8`: accepts (`1`) whenever at
most `τ` coordinates fall in `{2, 5}`, and rejects (`0`) otherwise. -/
def avoid25Filter {n : ℕ} (τ : ℕ) (b : Fin n → Fin 8) : ℚ :=
  if avoid25Count b ≤ τ then 1 else 0

/-- Every value of `avoid25Filter` is nonnegative. -/
lemma avoid25Filter_nonneg {n : ℕ} (τ : ℕ) (b : Fin n → Fin 8) :
    0 ≤ avoid25Filter τ b := by
  unfold avoid25Filter
  split_ifs <;> norm_num

/-- Every value of `avoid25Filter` is at most `1`. -/
lemma avoid25Filter_le_one {n : ℕ} (τ : ℕ) (b : Fin n → Fin 8) :
    avoid25Filter τ b ≤ 1 := by
  unfold avoid25Filter
  split_ifs <;> norm_num

/-- `isBadRes25` is invariant under `Fin.rev` on `Fin 8` because `7 - 2 = 5` and `7 - 5 = 2`. -/
private lemma isBadRes25_rev (r : Fin 8) : isBadRes25 (Fin.rev r) = isBadRes25 r := by
  fin_cases r <;> decide

/-- **Reflection invariance of `avoid25Filter`.** Reversing any coordinate via `Fin.rev`
preserves `isBadRes25`, hence preserves `avoid25Count` and `avoid25Filter τ`. -/
theorem avoid25Filter_reflect_invariant {n : ℕ} (τ : ℕ) :
    FilterCoordReflectInvariant 8 n (avoid25Filter τ) := by
  intro i b
  unfold avoid25Filter avoid25Count
  have hfilt :
      (Finset.univ.filter fun j : Fin n => isBadRes25 (Function.update b i (Fin.rev (b i)) j)) =
      Finset.univ.filter fun j : Fin n => isBadRes25 (b j) := by
    refine Finset.filter_congr fun j _ => ?_
    by_cases hj : j = i
    · subst hj
      simp [isBadRes25_rev]
    · simp [Function.update_of_ne hj]
  rw [hfilt]

/-- `avoid25Filter τ` has strictly positive mean for every dimension `n` and threshold `τ`,
because the all-zero vector has `avoid25Count = 0 ≤ τ`. -/
lemma avoid25Filter_gridMean_pos {n : ℕ} (τ : ℕ) :
    0 < gridMean (avoid25Filter (n := n) τ) := by
  unfold gridMean
  refine div_pos ?_ (by positivity)
  have hzero : avoid25Filter (n := n) τ (fun _ => 0) = 1 := by
    unfold avoid25Filter avoid25Count isBadRes25
    simp
  have hle : (1 : ℚ) ≤ ∑ b : Fin n → Fin 8, avoid25Filter τ b := by
    rw [← hzero]
    exact Finset.single_le_sum (fun b _ => avoid25Filter_nonneg τ b) (Finset.mem_univ _)
  linarith

/-- Dominating-set witness map on `Fin 8`: sends `2 ↦ 1`, `5 ↦ 4`, and fixes every residue
outside `{2, 5}` so that every residue has a `CBD₁`-reachable neighbor outside `{2, 5}`. -/
private def domNeighbor25 (r : Fin 8) : Fin 8 :=
  if r.val == 2 then 1 else if r.val == 5 then 4 else r

/-- Every image of `domNeighbor25` lies outside `{2, 5}` and is reachable under `CBD₁` with
strictly positive stay-matrix probability. -/
private lemma domNeighbor25_spec (r : Fin 8) :
    isBadRes25 (domNeighbor25 r) = false ∧
      0 < noiseStayMatrix 8 1 cbd1 r (domNeighbor25 r) := by
  fin_cases r <;>
    simp [domNeighbor25, isBadRes25, noiseStayMatrix, Fin.sum_univ_three, noiseToInt, cbd1]

/-- `avoid25Filter τ` has strictly positive `stayMass` at every offset `r : Fin n → Fin 8`
for every threshold `τ`, because `{0, 1, 3, 4, 6, 7}` is a dominating set of the `CBD₁`
transition graph on `Fin 8`. -/
lemma avoid25Filter_stayMass_pos {n : ℕ} (τ : ℕ) (r : Fin n → Fin 8) :
    0 < stayMass (noiseStayMatrix 8 1 cbd1) (avoid25Filter τ) r := by
  let b0 : Fin n → Fin 8 := fun i => domNeighbor25 (r i)
  have hb0_acc : avoid25Filter τ b0 = 1 := by
    unfold avoid25Filter avoid25Count
    have hemp : (Finset.univ.filter fun i : Fin n => isBadRes25 (b0 i)) = ∅ := by
      ext i
      simp [b0, (domNeighbor25_spec (r i)).1]
    simp [hemp]
  have hb0_pos : 0 < kroneckerMatrix (noiseStayMatrix 8 1 cbd1) r b0 * avoid25Filter τ b0 := by
    rw [hb0_acc, mul_one]
    exact Finset.prod_pos fun i _ => (domNeighbor25_spec (r i)).2
  exact lt_of_lt_of_le hb0_pos
    (Finset.single_le_sum
      (fun b _ => mul_nonneg (kroneckerMatrix_nonneg (noiseStayMatrix_nonneg 8 1 cbd1) r b)
        (avoid25Filter_nonneg τ b))
      (Finset.mem_univ b0))

/-- `filtered_search_mlwe_to_mlwr_prob_le` specialized to `κ = 3`, `B = 1`, `χ = cbd1`, and
`g = avoid25Filter τ` for arbitrary threshold `τ`. -/
theorem avoid25_search_mlwe_to_mlwr_prob_le {r k ℓ m α : ℕ}
    (hk : 3 ≤ k) (hα : 2 ≤ α)
    (ψ : SecretPMF (2 ^ r) k ℓ) (c : ZMod (2 ^ k)) (τ : ℕ)
    (A : (Fin m → (Fin ℓ → Rq (2 ^ r) k) × (Fin (2 ^ r) → ZMod (2 ^ (k - 3)))) →
      (Fin ℓ → Rq (2 ^ r) k)) :
    (max 0 (advMLWR (2 ^ r) k 3 ℓ m ψ c A - pBad (2 ^ r) k ℓ ψ)) ^ α ≤
      (filterZAlpha (noiseStayMatrix 8 1 cbd1) α (avoid25Filter (n := 2 ^ r) τ)) ^ m *
        (advMLWEFiltered (2 ^ r) k 3 ℓ m 1 hk ψ cbd1 c (avoid25Filter (n := 2 ^ r) τ)
          (roundAdv (2 ^ r) k 3 ℓ m c A)) ^ (α - 1) :=
  filtered_search_mlwe_to_mlwr_prob_le (κ := 3) (by omega) hk hα ψ cbd1 c
    (avoid25Filter (n := 2 ^ r) τ)
    (avoid25Filter_nonneg τ) (avoid25Filter_gridMean_pos τ)
    (avoid25Filter_reflect_invariant τ) (avoid25Filter_stayMass_pos τ) A

/-- Equivalence between `Fin 2 → Fin 8` and `Fin 8 × Fin 8`. -/
private def fin2EquivProd : (Fin 2 → Fin 8) ≃ Fin 8 × Fin 8 where
  toFun b := (b 0, b 1)
  invFun p := ![p.1, p.2]
  left_inv b := by
    funext i
    fin_cases i <;> rfl
  right_inv p := rfl

/-- Total `CBD₁` stay-matrix transition mass from `r0 : Fin 8` into `{2, 5}`. -/
private def bad25Mass (r0 : Fin 8) : ℚ :=
  noiseStayMatrix 8 1 cbd1 r0 2 + noiseStayMatrix 8 1 cbd1 r0 5

/-- Explicit values of `bad25Mass` on `Fin 8`: `1 / 2` on `{2, 5}`, `1 / 4` on
`{1, 3, 4, 6}`, and `0` on `{0, 7}`. -/
private lemma bad25Mass_val (r0 : Fin 8) :
    bad25Mass r0 =
      if r0.val = 2 ∨ r0.val = 5 then 1 / 2
      else if r0.val = 1 ∨ r0.val = 3 ∨ r0.val = 4 ∨ r0.val = 6 then 1 / 4
      else 0 := by
  fin_cases r0 <;>
    simp [bad25Mass, noiseStayMatrix, Fin.sum_univ_three, noiseToInt, cbd1]

/-- Closed form for `avoid25Filter 1` on `n = 2`: accepts every pair except when both
coordinates land in `{2, 5}`. -/
private lemma avoid25Filter_n2_tau1_eq (b : Fin 2 → Fin 8) :
    avoid25Filter (n := 2) 1 b =
      1 - (if isBadRes25 (b 0) then (1 : ℚ) else 0) *
          (if isBadRes25 (b 1) then (1 : ℚ) else 0) := by
  unfold avoid25Filter avoid25Count
  have hcard :
      (Finset.univ.filter fun i : Fin 2 => isBadRes25 (b i)).card =
        (if isBadRes25 (b 0) then 1 else 0) + (if isBadRes25 (b 1) then 1 else 0) := by
    rw [Finset.card_filter, Fin.sum_univ_two]
  rw [hcard]
  cases h0 : isBadRes25 (b 0) <;> cases h1 : isBadRes25 (b 1) <;> norm_num

/-- Closed form for `stayMass` of `avoid25Filter 1` on `n = 2`: equals
`pStay (r 0) * pStay (r 1) - bad25Mass (r 0) * bad25Mass (r 1)`. -/
private lemma stayMass_avoid25_n2_tau1_eq (r : Fin 2 → Fin 8) :
    stayMass (noiseStayMatrix 8 1 cbd1) (avoid25Filter 1) r =
      pStay 8 1 cbd1 (r 0) * pStay 8 1 cbd1 (r 1) - bad25Mass (r 0) * bad25Mass (r 1) := by
  unfold stayMass kroneckerMatrix
  have hsum_bad : ∀ r0 : Fin 8,
      (∑ b0 : Fin 8, noiseStayMatrix 8 1 cbd1 r0 b0 * (if isBadRes25 b0 then (1 : ℚ) else 0)) =
      bad25Mass r0 := by
    intro r0
    unfold bad25Mass
    rw [Fin.sum_univ_eight]
    simp only [isBadRes25]
    norm_num
  have hrew :
      (∑ b : Fin 2 → Fin 8,
        (∏ i : Fin 2, noiseStayMatrix 8 1 cbd1 (r i) (b i)) * avoid25Filter 1 b) =
      ∑ p : Fin 8 × Fin 8,
        (noiseStayMatrix 8 1 cbd1 (r 0) p.1 * noiseStayMatrix 8 1 cbd1 (r 1) p.2) *
          (1 - (if isBadRes25 p.1 then (1 : ℚ) else 0) *
               (if isBadRes25 p.2 then (1 : ℚ) else 0)) := by
    refine (Finset.sum_congr rfl fun b _ => ?_).trans
      (Equiv.sum_comp fin2EquivProd
        (fun p : Fin 8 × Fin 8 =>
          (noiseStayMatrix 8 1 cbd1 (r 0) p.1 * noiseStayMatrix 8 1 cbd1 (r 1) p.2) *
            (1 - (if isBadRes25 p.1 then (1 : ℚ) else 0) *
                 (if isBadRes25 p.2 then (1 : ℚ) else 0))))
    rw [Fin.prod_univ_two, avoid25Filter_n2_tau1_eq]
    rfl
  rw [hrew, Fintype.sum_prod_type]
  have hsplit :
      (∑ b0 : Fin 8, ∑ b1 : Fin 8,
        (noiseStayMatrix 8 1 cbd1 (r 0) b0 * noiseStayMatrix 8 1 cbd1 (r 1) b1) *
          (1 - (if isBadRes25 b0 then (1 : ℚ) else 0) *
               (if isBadRes25 b1 then (1 : ℚ) else 0))) =
      (∑ b0 : Fin 8, noiseStayMatrix 8 1 cbd1 (r 0) b0) *
        (∑ b1 : Fin 8, noiseStayMatrix 8 1 cbd1 (r 1) b1) -
      (∑ b0 : Fin 8, noiseStayMatrix 8 1 cbd1 (r 0) b0 *
        (if isBadRes25 b0 then (1 : ℚ) else 0)) *
      (∑ b1 : Fin 8, noiseStayMatrix 8 1 cbd1 (r 1) b1 *
        (if isBadRes25 b1 then (1 : ℚ) else 0)) := by
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b0 _ => ?_
      rw [Finset.mul_sum]
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b0 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b1 _ => ?_
      ring
  rw [hsplit, sum_noiseStayMatrix_eq_pStay, sum_noiseStayMatrix_eq_pStay, hsum_bad, hsum_bad]

/-- **Concrete `n = 2` non-product beats-direct capstone.** At `n = 2`, `K = 8`, `B = 1`,
`χ = cbd1`, `α = 4`, and `τ = 1`, the parity-invisible filter `avoid25Filter 1` has exact mean
`15 / 16`, strictly positive staying mass at every offset, exact Rényi-`4` partition sum
`16134191 / 9483264`, and strictly lowers the per-ring Rényi partition sum below direct rounding
`(rhoAlpha 8 1 4 cbd1) ^ 2` (gross per-ring divergence; query-complexity `1 / c` is off-Lean). -/
theorem avoid25_n2_beats_direct_capstone :
    gridMean (avoid25Filter (n := 2) 1) = 15 / 16 ∧
    (∀ r : Fin 2 → Fin 8, 0 < stayMass (noiseStayMatrix 8 1 cbd1) (avoid25Filter 1) r) ∧
    filterZAlpha (noiseStayMatrix 8 1 cbd1) 4 (avoid25Filter (n := 2) 1) = 16134191 / 9483264 ∧
    filterZAlpha (noiseStayMatrix 8 1 cbd1) 4 (avoid25Filter (n := 2) 1) <
      (rhoAlpha 8 1 4 cbd1) ^ 2 := by
  have hmean : gridMean (avoid25Filter (n := 2) 1) = 15 / 16 := by
    unfold gridMean
    have hsum :
        (∑ b : Fin 2 → Fin 8, avoid25Filter (n := 2) 1 b) =
        ∑ p : Fin 8 × Fin 8,
          (1 - (if isBadRes25 p.1 then (1 : ℚ) else 0) *
               (if isBadRes25 p.2 then (1 : ℚ) else 0)) := by
      refine (Finset.sum_congr rfl fun b _ => avoid25Filter_n2_tau1_eq b).trans ?_
      exact Equiv.sum_comp fin2EquivProd
        (fun p : Fin 8 × Fin 8 =>
          1 - (if isBadRes25 p.1 then (1 : ℚ) else 0) *
              (if isBadRes25 p.2 then (1 : ℚ) else 0))
    rw [hsum, Fintype.sum_prod_type]
    have hbad : (∑ x : Fin 8, if isBadRes25 x then (1 : ℚ) else 0) = 2 := by
      rw [Fin.sum_univ_eight]
      simp [isBadRes25]
      norm_num
    have hinner : ∀ x : Fin 8,
        (∑ y : Fin 8,
          (1 - (if isBadRes25 x then (1 : ℚ) else 0) *
               (if isBadRes25 y then (1 : ℚ) else 0))) =
        8 - (if isBadRes25 x then (1 : ℚ) else 0) * 2 := by
      intro x
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Finset.mul_sum, hbad]
      norm_num
    simp_rw [hinner]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Finset.sum_mul, hbad]
    norm_num
  have hpos : ∀ r : Fin 2 → Fin 8,
      0 < stayMass (noiseStayMatrix 8 1 cbd1) (avoid25Filter 1) r :=
    avoid25Filter_stayMass_pos 1
  -- Evaluate each row sum over `r1 : Fin 8` using the closed form for `stayMass`.
  have hrow : ∀ r0 : Fin 8,
      (∑ r1 : Fin 8,
        ((15 / 16 : ℚ) /
          (pStay 8 1 cbd1 r0 * pStay 8 1 cbd1 r1 - bad25Mass r0 * bad25Mass r1)) ^ 3) =
        if r0.val = 0 ∨ r0.val = 7 then 18125 / 864
        else if r0.val = 2 ∨ r0.val = 5 then 69875 / 5488
        else 113779 / 10976 := by
    intro r0
    fin_cases r0 <;>
      (rw [Fin.sum_univ_eight]
       simp only [pStay_cbd1_val (by omega : 2 ≤ 8), bad25Mass_val]
       norm_num)
  have hz : filterZAlpha (noiseStayMatrix 8 1 cbd1) 4 (avoid25Filter (n := 2) 1) =
      16134191 / 9483264 := by
    unfold filterZAlpha
    rw [hmean]
    have hsum :
        (∑ r : Fin 2 → Fin 8,
          ((15 / 16 : ℚ) / stayMass (noiseStayMatrix 8 1 cbd1) (avoid25Filter 1) r) ^ (4 - 1)) =
        ∑ p : Fin 8 × Fin 8,
          ((15 / 16 : ℚ) /
            (pStay 8 1 cbd1 p.1 * pStay 8 1 cbd1 p.2 - bad25Mass p.1 * bad25Mass p.2)) ^ 3 := by
      refine (Finset.sum_congr rfl fun r _ => ?_).trans
        (Equiv.sum_comp fin2EquivProd
          (fun p : Fin 8 × Fin 8 =>
            ((15 / 16 : ℚ) /
              (pStay 8 1 cbd1 p.1 * pStay 8 1 cbd1 p.2 - bad25Mass p.1 * bad25Mass p.2)) ^ 3))
      rw [stayMass_avoid25_n2_tau1_eq r]
      rfl
    rw [hsum, Fintype.sum_prod_type]
    simp_rw [hrow]
    rw [Fin.sum_univ_eight]
    norm_num
  refine ⟨hmean, hpos, hz, ?_⟩
  rw [hz, rho4_cbd1_K8_eq]
  norm_num

end MLWR
