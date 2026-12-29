module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import MLWR.Power2Ring

/-!
# Ideal pushforward and reflection-symmetric parity-invisibility

This file establishes rounding identities in `ZMod (K * p)`, uniform pushforward averaging for
finite additive group homomorphisms, and the coordinatewise reflection-invisibility theorem over
`Fin n → ZMod K`.

## Overview

- **Rounding in `ZMod (K * p)`:** `roundFloor`, `roundNear`, and `intraBinOffset`, together with
  `roundNear_eq_floor_add` and `roundFloor_add_int_eq_iff` characterizing when an integer error
  `|e| < K` leaves a rounded value unchanged (including wrap-around modulo `K * p`).
- **Pushforward averaging:** `inner_prod_pushforward_uniform` equates the uniform average of a
  function composed with an additive homomorphism `φ : A →+ B` to its uniform average over
  `Finset.univ.image φ` (equal to `(φ.range : Set B).toFinset` by `image_univ_eq_range_toFinset`).
- **Parity-invisibility:** `parity_invisibility_general` shows that for even `K`, any additive
  subgroup `J ≤ (Fin n → ZMod K)` containing all doubled vectors `2 • r`, any coset shift `c`,
  and any `CoordReflectInvariant` function `F : (Fin n → ZMod K) → ℚ`, the uniform average of `F`
  over `c + J` equals its uniform average over the full space. `parity_invisibility_prod`
  specializes this to product functions, and `modK_ideal_contains_two` together with
  `parity_invisibility_rq_ideal` bridges the result to ideals of `Rq (2 ^ r) k` from
  `MLWR.Power2Ring`.

## Proof route

1. Decompose `Fin n → ZMod K` into parity fibers via the mod-`2` reduction on each coordinate.
2. Each coordinate reflection `r_i ↦ -r_i - 1` swaps parity in coordinate `i` and preserves `F`,
   so flipping any subset of coordinates gives a bijection between parity fibers preserving both
   cardinality and the sum of `F`.
3. Because `J` contains `2 • r` for every `r`, any coset `c + J` is a nonempty union of complete
   parity fibers, so its average equals the single-fiber average and hence the global average.
-/

@[expose] public section

namespace MLWR

/-! ## Rounding in `ZMod (K * p)` -/

/-- Floor rounding from `ZMod (K * p)` to `ZMod p`, dividing the canonical representative
`z.val` by the bin width `K`. -/
def roundFloor (K p : ℕ) (z : ZMod (K * p)) : ZMod p :=
  ((z.val / K : ℕ) : ZMod p)

/-- Nearest rounding from `ZMod (K * p)` to `ZMod p`, implemented by shifting by `K / 2` before
applying `roundFloor`. -/
def roundNear (K p : ℕ) (z : ZMod (K * p)) : ZMod p :=
  roundFloor K p (z + ((K / 2 : ℕ) : ZMod (K * p)))

/-- Intra-bin offset of `z : ZMod (K * p)` in `ZMod K`, defined as reduction modulo `K`. -/
def intraBinOffset (K p : ℕ) (z : ZMod (K * p)) : ZMod K :=
  ZMod.castHom (dvd_mul_right K p) (ZMod K) z

/-- The canonical representative of `intraBinOffset K p z` equals `z.val % K`. -/
theorem intraBinOffset_val (K p : ℕ) [NeZero K] [NeZero p] (z : ZMod (K * p)) :
    (intraBinOffset K p z).val = z.val % K := by
  unfold intraBinOffset
  have hcast : ZMod.castHom (dvd_mul_right K p) (ZMod K) z = ((z.val : ℕ) : ZMod K) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val z]
    rw [map_natCast]
  rw [hcast, ZMod.val_natCast]

/-- Shifting a sample by `K / 2` turns `roundNear` into `roundFloor` with the same additive
error `e`. -/
theorem roundNear_eq_floor_add (K p : ℕ) (z e : ZMod (K * p)) :
    roundNear K p (z + e) = roundFloor K p ((z + ((K / 2 : ℕ) : ZMod (K * p))) + e) := by
  unfold roundNear
  rw [add_right_comm]

/-- Adding `K / 2` shifts `intraBinOffset` by `(K / 2 : ZMod K)`. -/
theorem intraBinOffset_add_half (K p : ℕ) (z : ZMod (K * p)) :
    intraBinOffset K p (z + ((K / 2 : ℕ) : ZMod (K * p))) =
      intraBinOffset K p z + ((K / 2 : ℕ) : ZMod K) := by
  unfold intraBinOffset
  rw [map_add, map_natCast]

/-- Floor-rounding stability: for `0 < K`, `2 ≤ p`, and an integer error `e` with `|e| < K`,
adding `e` preserves `roundFloor K p z` if and only if `(z.val % K : ℤ) + e` stays in `[0, K)`.
Wrap-around modulo `K * p` shifts the quotient by `±1` mod `p`, which is nonzero for `2 ≤ p`. -/
theorem roundFloor_add_int_eq_iff {K p : ℕ} (hK : 0 < K) (hp : 2 ≤ p)
    (z : ZMod (K * p)) (e : ℤ) (he : |e| < (K : ℤ)) :
    roundFloor K p (z + (e : ZMod (K * p))) = roundFloor K p z ↔
      0 ≤ (z.val % K : ℤ) + e ∧ (z.val % K : ℤ) + e < (K : ℤ) := by
  have hKp : 0 < K * p := Nat.mul_pos hK (by omega)
  have : NeZero (K * p) := ⟨by omega⟩
  set q : ℕ := z.val / K with hq_def_nat
  set r : ℕ := z.val % K with hr_def_nat
  have hz_lt : z.val < K * p := ZMod.val_lt z
  have hdiv : z.val = K * q + r := (Nat.div_add_mod z.val K).symm
  have hrem_lt : r < K := Nat.mod_lt z.val hK
  have hq_lt : q < p := Nat.div_lt_of_lt_mul hz_lt
  have hcast_eq : (z + (e : ZMod (K * p))) = (((z.val : ℤ) + e : ℤ) : ZMod (K * p)) := by
    rw [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hval_int : ((z + (e : ZMod (K * p))).val : ℤ) = ((z.val : ℤ) + e) % ((K * p : ℕ) : ℤ) := by
    rw [hcast_eq, ZMod.val_intCast]
  have hKpZ : ((K * p : ℕ) : ℤ) = (K : ℤ) * (p : ℤ) := by push_cast; rfl
  have hrZ : (z.val % K : ℤ) = (r : ℤ) := by
    rw [hr_def_nat]; exact (Int.natCast_emod z.val K).symm
  have hdz : (z.val : ℤ) = (K : ℤ) * (q : ℤ) + (r : ℤ) := by exact_mod_cast hdiv
  have hhe := abs_lt.mp he
  have h1_ne_zero : (1 : ZMod p) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_zero, ZMod.val_one'' (by omega : p ≠ 1)] at hv
    exact Nat.one_ne_zero hv
  have hq_def : roundFloor K p z = ((q : ℕ) : ZMod p) := by
    rw [roundFloor, ← hq_def_nat]
  have hz'_def : roundFloor K p (z + (e : ZMod (K * p))) =
      (((z + (e : ZMod (K * p))).val / K : ℕ) : ZMod p) := rfl
  rw [hrZ]
  -- Split on whether the intra-bin sum stays in `[0, K)`, underflows, or overflows.
  by_cases hlow : (r : ℤ) + e < 0
  · have hnot : ¬ (0 ≤ (r : ℤ) + e ∧ (r : ℤ) + e < (K : ℤ)) := by omega
    refine ⟨fun heq => False.elim ?_, fun h => (hnot h).elim⟩
    rw [hz'_def, hq_def] at heq
    have hs_nonneg : 0 ≤ (K : ℤ) + (r : ℤ) + e := by omega
    have hs_lt : ((K : ℤ) + (r : ℤ) + e).toNat < K := by omega
    by_cases hq0 : q = 0
    · have hmod : ((z.val : ℤ) + e) % ((K * p : ℕ) : ℤ) =
          (K : ℤ) * ((p - 1 : ℕ) : ℤ) + ((K : ℤ) + (r : ℤ) + e) := by
        have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
        have hz0 : (z.val : ℤ) = (r : ℤ) := by rw [hdz, hq0]; simp
        have hstep : (z.val : ℤ) + e + (K : ℤ) * (p : ℤ) =
            (K : ℤ) * ((p - 1 : ℕ) : ℤ) + ((K : ℤ) + (r : ℤ) + e) := by
          rw [hp1, hz0]; ring
        rw [hKpZ, ← Int.add_emod_right ((z.val : ℤ) + e) ((K : ℤ) * (p : ℤ)), hstep,
          Int.emod_eq_of_lt]
        · have h0 : (0 : ℤ) ≤ (K : ℤ) * ((p - 1 : ℕ) : ℤ) :=
            Int.mul_nonneg (by omega) (by omega)
          omega
        · have h1 : (K : ℤ) * ((p - 1 : ℕ) : ℤ) + (K : ℤ) = (K : ℤ) * (p : ℤ) := by
            rw [hp1]; ring
          omega
      have hval' : (z + (e : ZMod (K * p))).val =
          K * (p - 1) + ((K : ℤ) + (r : ℤ) + e).toNat := by
        have hcast_rhs : ((K * (p - 1) + ((K : ℤ) + (r : ℤ) + e).toNat : ℕ) : ℤ) =
            (K : ℤ) * ((p - 1 : ℕ) : ℤ) + ((K : ℤ) + (r : ℤ) + e) := by
          push_cast; rw [Int.toNat_of_nonneg hs_nonneg]
        exact Int.ofNat.inj ((hval_int.trans hmod).trans hcast_rhs.symm)
      have hdiv' : (z + (e : ZMod (K * p))).val / K = p - 1 := by
        rw [hval', Nat.mul_add_div hK, Nat.div_eq_of_lt hs_lt, add_zero]
      rw [hdiv', hq0] at heq
      have hcast_pm1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
        have : ((p - 1 : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p) = 0 := by
          rw [← Nat.cast_add, show p - 1 + 1 = p by omega, ZMod.natCast_self]
        rw [Nat.cast_one] at this
        exact eq_neg_of_add_eq_zero_left this
      rw [hcast_pm1, Nat.cast_zero] at heq
      exact h1_ne_zero (neg_eq_zero.mp heq)
    · have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero hq0
      have hmod : ((z.val : ℤ) + e) % ((K * p : ℕ) : ℤ) =
          (K : ℤ) * ((q - 1 : ℕ) : ℤ) + ((K : ℤ) + (r : ℤ) + e) := by
        have hq1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
        have hstep : (z.val : ℤ) + e =
            (K : ℤ) * ((q - 1 : ℕ) : ℤ) + ((K : ℤ) + (r : ℤ) + e) := by
          rw [hq1, hdz]; ring
        rw [hKpZ, hstep, Int.emod_eq_of_lt]
        · have h0 : (0 : ℤ) ≤ (K : ℤ) * ((q - 1 : ℕ) : ℤ) :=
            Int.mul_nonneg (by omega) (by omega)
          have h1 : (0 : ℤ) ≤ (K : ℤ) + (r : ℤ) + e := hs_nonneg
          linarith
        · have h1 : (K : ℤ) * ((q - 1 : ℕ) : ℤ) + (K : ℤ) = (K : ℤ) * (q : ℤ) := by
            rw [hq1]; ring
          have h2 : (K : ℤ) * (q : ℤ) ≤ (K : ℤ) * (p : ℤ) :=
            Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
          omega
      have hval' : (z + (e : ZMod (K * p))).val =
          K * (q - 1) + ((K : ℤ) + (r : ℤ) + e).toNat := by
        have hcast_rhs : ((K * (q - 1) + ((K : ℤ) + (r : ℤ) + e).toNat : ℕ) : ℤ) =
            (K : ℤ) * ((q - 1 : ℕ) : ℤ) + ((K : ℤ) + (r : ℤ) + e) := by
          push_cast; rw [Int.toNat_of_nonneg hs_nonneg]
        exact Int.ofNat.inj ((hval_int.trans hmod).trans hcast_rhs.symm)
      have hdiv' : (z + (e : ZMod (K * p))).val / K = q - 1 := by
        rw [hval', Nat.mul_add_div hK, Nat.div_eq_of_lt hs_lt, add_zero]
      rw [hdiv'] at heq
      have hadd := congrArg (fun x : ZMod p => x + 1) heq
      have hsub : ((q - 1 : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p) = ((q : ℕ) : ZMod p) := by
        rw [← Nat.cast_add, show q - 1 + 1 = q by omega]
      rw [Nat.cast_one] at hsub
      rw [hsub] at hadd
      exact h1_ne_zero (add_left_cancel (a := (q : ZMod p)) (by simpa using hadd.symm))
  · by_cases hhigh : (r : ℤ) + e < (K : ℤ)
    · have hok : 0 ≤ (r : ℤ) + e ∧ (r : ℤ) + e < (K : ℤ) := by omega
      refine ⟨fun _ => hok, fun _ => ?_⟩
      rw [hz'_def, hq_def]
      have hs_nonneg : 0 ≤ (r : ℤ) + e := by omega
      have hs_lt : ((r : ℤ) + e).toNat < K := by omega
      have hmod : ((z.val : ℤ) + e) % ((K * p : ℕ) : ℤ) = (K : ℤ) * (q : ℤ) + ((r : ℤ) + e) := by
        have hstep : (z.val : ℤ) + e = (K : ℤ) * (q : ℤ) + ((r : ℤ) + e) := by rw [hdz]; ring
        rw [hKpZ, hstep, Int.emod_eq_of_lt]
        · have h0 : (0 : ℤ) ≤ (K : ℤ) * (q : ℤ) :=
            Int.mul_nonneg (Int.natCast_nonneg K) (Int.natCast_nonneg q)
          exact Int.add_nonneg h0 hs_nonneg
        · have h1 : (K : ℤ) * ((q : ℤ) + 1) ≤ (K : ℤ) * (p : ℤ) :=
            Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
          have h2 : (K : ℤ) * ((q : ℤ) + 1) = (K : ℤ) * (q : ℤ) + (K : ℤ) := by ring
          linarith
      have hval' : (z + (e : ZMod (K * p))).val = K * q + ((r : ℤ) + e).toNat := by
        have hcast_rhs : ((K * q + ((r : ℤ) + e).toNat : ℕ) : ℤ) =
            (K : ℤ) * (q : ℤ) + ((r : ℤ) + e) := by
          push_cast; rw [Int.toNat_of_nonneg hs_nonneg]
        exact Int.ofNat.inj ((hval_int.trans hmod).trans hcast_rhs.symm)
      have hdiv' : (z + (e : ZMod (K * p))).val / K = q := by
        rw [hval', Nat.mul_add_div hK, Nat.div_eq_of_lt hs_lt, add_zero]
      rw [hdiv']
    · have hnot : ¬ (0 ≤ (r : ℤ) + e ∧ (r : ℤ) + e < (K : ℤ)) := by omega
      refine ⟨fun heq => False.elim ?_, fun h => (hnot h).elim⟩
      rw [hz'_def, hq_def] at heq
      have hs_nonneg : 0 ≤ (r : ℤ) + e - (K : ℤ) := by omega
      have hs_lt : ((r : ℤ) + e - (K : ℤ)).toNat < K := by omega
      by_cases hqmax : q + 1 = p
      · have hmod : ((z.val : ℤ) + e) % ((K * p : ℕ) : ℤ) = (r : ℤ) + e - (K : ℤ) := by
          have hqp : (q : ℤ) + 1 = (p : ℤ) := by exact_mod_cast hqmax
          have hstep : (z.val : ℤ) + e = ((r : ℤ) + e - (K : ℤ)) + (K : ℤ) * (p : ℤ) := by
            have hKmul : (K : ℤ) * (q : ℤ) + (K : ℤ) = (K : ℤ) * (p : ℤ) := by
              rw [← hqp]; ring
            omega
          rw [hKpZ, hstep, Int.add_emod_right, Int.emod_eq_of_lt]
          · exact hs_nonneg
          · have : (K : ℤ) ≤ (K : ℤ) * (p : ℤ) :=
              le_mul_of_one_le_right (by omega) (by omega)
            omega
        have hval' : (z + (e : ZMod (K * p))).val = ((r : ℤ) + e - (K : ℤ)).toNat := by
          have hcast_rhs : (((r : ℤ) + e - (K : ℤ)).toNat : ℤ) = (r : ℤ) + e - (K : ℤ) :=
            Int.toNat_of_nonneg hs_nonneg
          exact Int.ofNat.inj ((hval_int.trans hmod).trans hcast_rhs.symm)
        have hdiv' : (z + (e : ZMod (K * p))).val / K = 0 := by
          rw [hval', Nat.div_eq_of_lt hs_lt]
        rw [hdiv', Nat.cast_zero] at heq
        have hcast_pm1 : ((q : ℕ) : ZMod p) = -1 := by
          have : ((q : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p) = 0 := by
            rw [← Nat.cast_add, hqmax, ZMod.natCast_self]
          rw [Nat.cast_one] at this
          exact eq_neg_of_add_eq_zero_left this
        rw [hcast_pm1] at heq
        exact h1_ne_zero (neg_eq_zero.mp heq.symm)
      · have hq_next : q + 1 < p := by omega
        have hmod : ((z.val : ℤ) + e) % ((K * p : ℕ) : ℤ) =
            (K : ℤ) * ((q + 1 : ℕ) : ℤ) + ((r : ℤ) + e - (K : ℤ)) := by
          have hstep : (z.val : ℤ) + e =
              (K : ℤ) * ((q + 1 : ℕ) : ℤ) + ((r : ℤ) + e - (K : ℤ)) := by
            push_cast; rw [hdz]; ring
          rw [hKpZ, hstep, Int.emod_eq_of_lt]
          · have h0 : (0 : ℤ) ≤ (K : ℤ) * ((q + 1 : ℕ) : ℤ) :=
              Int.mul_nonneg (Int.natCast_nonneg K) (Int.natCast_nonneg (q + 1))
            exact Int.add_nonneg h0 hs_nonneg
          · have h1 : (K : ℤ) * ((q + 1 : ℕ) : ℤ) + (K : ℤ) ≤ (K : ℤ) * (p : ℤ) := by
              have : (K : ℤ) * (((q + 1 : ℕ) : ℤ) + 1) ≤ (K : ℤ) * (p : ℤ) :=
                Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
              calc (K : ℤ) * ((q + 1 : ℕ) : ℤ) + (K : ℤ)
                  = (K : ℤ) * (((q + 1 : ℕ) : ℤ) + 1) := by ring
                _ ≤ (K : ℤ) * (p : ℤ) := this
            linarith
        have hval' : (z + (e : ZMod (K * p))).val =
            K * (q + 1) + ((r : ℤ) + e - (K : ℤ)).toNat := by
          have hcast_rhs : ((K * (q + 1) + ((r : ℤ) + e - (K : ℤ)).toNat : ℕ) : ℤ) =
              (K : ℤ) * ((q + 1 : ℕ) : ℤ) + ((r : ℤ) + e - (K : ℤ)) := by
            push_cast; rw [Int.toNat_of_nonneg hs_nonneg]
          exact Int.ofNat.inj ((hval_int.trans hmod).trans hcast_rhs.symm)
        have hdiv' : (z + (e : ZMod (K * p))).val / K = q + 1 := by
          rw [hval', Nat.mul_add_div hK, Nat.div_eq_of_lt hs_lt, add_zero]
        rw [hdiv', Nat.cast_add, Nat.cast_one] at heq
        exact h1_ne_zero (add_left_cancel (a := (q : ZMod p)) (by simpa using heq))

/-- Nearest-rounding stability: `roundNear K p (z + e) = roundNear K p z` if and only if
the shifted intra-bin offset plus `e` stays in `[0, K)`. -/
theorem roundNear_add_int_eq_iff {K p : ℕ} (hK : 0 < K) (hp : 2 ≤ p)
    (z : ZMod (K * p)) (e : ℤ) (he : |e| < (K : ℤ)) :
    roundNear K p (z + (e : ZMod (K * p))) = roundNear K p z ↔
      0 ≤ ((z + ((K / 2 : ℕ) : ZMod (K * p))).val % K : ℤ) + e ∧
      ((z + ((K / 2 : ℕ) : ZMod (K * p))).val % K : ℤ) + e < (K : ℤ) := by
  rw [roundNear_eq_floor_add]
  exact roundFloor_add_int_eq_iff hK hp (z + ((K / 2 : ℕ) : ZMod (K * p))) e he

/-! ## Finite uniform averages and pushforward -/

/-- Uniform average of a rational-valued function over a finite set `S`. -/
def finsetAvg {α : Type*} (S : Finset α) (f : α → ℚ) : ℚ :=
  (∑ x ∈ S, f x) / (S.card : ℚ)

/-- Coordinatewise reflection invariance on `Fin n → ZMod K`: applying `r_i ↦ -r_i - 1`
(equivalently `K - 1 - r_i`) to any single coordinate leaves `F` unchanged. -/
def CoordReflectInvariant (K n : ℕ) (F : (Fin n → ZMod K) → ℚ) : Prop :=
  ∀ (i : Fin n) (r : Fin n → ZMod K), F (Function.update r i (-(r i) - 1)) = F r

/-- Uniform pushforward along an additive group homomorphism: for any `φ : A →+ B` between
finite additive commutative groups, the uniform average of `f ∘ φ` over `A` equals the uniform
average of `f` over `Finset.univ.image φ`. Every fiber over `b ∈ φ.range` is a coset of `φ.ker`
and therefore has the same size; `image_univ_eq_range_toFinset` identifies the image with
`(φ.range : Set B).toFinset` when membership is decidable. -/
theorem inner_prod_pushforward_uniform {A B : Type*}
    [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B] [DecidableEq B]
    (φ : A →+ B) (f : B → ℚ) :
    (∑ a : A, f (φ a)) / (Fintype.card A : ℚ) =
      (∑ b ∈ Finset.univ.image φ, f b) / ((Finset.univ.image φ).card : ℚ) := by
  -- Every nonempty fiber `{a | φ a = b}` bijects with `{k | φ k = 0}` via `k ↦ a₀ + k`.
  have hfiber_card : ∀ b ∈ Finset.univ.image φ,
      (Finset.univ.filter (fun a : A => φ a = b)).card =
        (Finset.univ.filter (fun k : A => φ k = 0)).card := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨a₀, _, rfl⟩
    refine Finset.card_bij (fun a _ => a - a₀) ?_ ?_ ?_
    · intro a ha
      have hφa : φ a = φ a₀ := (Finset.mem_filter.mp ha).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [map_sub, hφa, sub_self]⟩
    · intro a₁ _ a₂ _ h
      exact sub_left_injective h
    · intro k hk
      have hφk : φ k = 0 := (Finset.mem_filter.mp hk).2
      refine ⟨a₀ + k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, add_sub_cancel_left a₀ k⟩
      rw [map_add, hφk, add_zero]
  have hker_pos : 0 < (Finset.univ.filter (fun k : A => φ k = 0)).card :=
    Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, map_zero φ⟩⟩
  have hsum : ∑ a : A, f (φ a) =
      ((Finset.univ.filter (fun k : A => φ k = 0)).card : ℚ) *
        ∑ b ∈ Finset.univ.image φ, f b := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image φ)
      (g := φ) (fun a _ => Finset.mem_image_of_mem φ (Finset.mem_univ a)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    calc
      ∑ a ∈ Finset.univ.filter (fun a : A => φ a = b), f (φ a)
          = ∑ _a ∈ Finset.univ.filter (fun a : A => φ a = b), f b :=
            Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2]
      _ = ((Finset.univ.filter (fun a : A => φ a = b)).card : ℚ) * f b := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ = ((Finset.univ.filter (fun k : A => φ k = 0)).card : ℚ) * f b := by
            rw [hfiber_card b hb]
  have hcard : (Fintype.card A : ℚ) =
      ((Finset.univ.filter (fun k : A => φ k = 0)).card : ℚ) *
        ((Finset.univ.image φ).card : ℚ) := by
    have h1 := (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image φ)
      (g := φ) (f := fun _ => (1 : ℚ))
      (fun a _ => Finset.mem_image_of_mem φ (Finset.mem_univ a))).symm
    have hleft : ∑ _a : A, (1 : ℚ) = (Fintype.card A : ℚ) := by simp
    rw [hleft] at h1
    rw [h1]
    calc
      ∑ b ∈ Finset.univ.image φ, ∑ _a ∈ Finset.univ.filter (fun a : A => φ a = b), (1 : ℚ)
          = ∑ b ∈ Finset.univ.image φ, ((Finset.univ.filter (fun a : A => φ a = b)).card : ℚ) := by
            simp
      _ = ∑ _b ∈ Finset.univ.image φ, ((Finset.univ.filter (fun k : A => φ k = 0)).card : ℚ) :=
            Finset.sum_congr rfl fun b hb => by exact_mod_cast hfiber_card b hb
      _ = ((Finset.univ.filter (fun k : A => φ k = 0)).card : ℚ) *
            ((Finset.univ.image φ).card : ℚ) := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hker_ne : ((Finset.univ.filter (fun k : A => φ k = 0)).card : ℚ) ≠ 0 := by
    exact_mod_cast hker_pos.ne'
  rw [hsum, hcard, mul_div_mul_left _ _ hker_ne]

/-- Equivalence between `Finset.univ.image φ` and `(φ.range : Set B).toFinset` when membership in
`φ.range` is decidable. -/
theorem image_univ_eq_range_toFinset {A B : Type*}
    [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B] [DecidableEq B]
    (φ : A →+ B) [DecidablePred (· ∈ φ.range)] :
    Finset.univ.image φ = (φ.range : Set B).toFinset := by
  ext b
  constructor
  · intro hb
    rcases Finset.mem_image.mp hb with ⟨a, _, rfl⟩
    exact Set.mem_toFinset.mpr ⟨a, rfl⟩
  · intro hb
    rcases Set.mem_toFinset.mp hb with ⟨a, rfl⟩
    exact Finset.mem_image_of_mem φ (Finset.mem_univ a)

/-! ## Generalized reflection-symmetric parity-invisibility -/

/-- Parity projection from `ZMod K` to `ZMod 2` for even `K`. -/
private def parityHom (K : ℕ) (hEven : 2 ∣ K) : ZMod K →+* ZMod 2 :=
  ZMod.castHom hEven (ZMod 2)

/-- Coordinatewise parity vector of `r : Fin n → ZMod K`. -/
private def parityVec {K n : ℕ} (hEven : 2 ∣ K) (r : Fin n → ZMod K) : Fin n → ZMod 2 :=
  fun i => parityHom K hEven (r i)

/-- The set of vectors in `Fin n → ZMod K` having a fixed parity vector `ε`. -/
private def parityFiber {K n : ℕ} [NeZero K] (hEven : 2 ∣ K) (ε : Fin n → ZMod 2) :
    Finset (Fin n → ZMod K) :=
  Finset.univ.filter (fun r => parityVec hEven r = ε)

/-- Coordinatewise reflection `x ↦ -x - 1` flips parity modulo `2`. -/
private lemma parityHom_reflect {K : ℕ} (hEven : 2 ∣ K) (x : ZMod K) :
    parityHom K hEven (-x - 1) = parityHom K hEven x + 1 := by
  rw [map_sub, map_neg, map_one]
  generalize parityHom K hEven x = y
  fin_cases y <;> decide

/-- Reflection `x ↦ -x - 1` is an involution on `ZMod K`. -/
private lemma reflect_involutive {K : ℕ} (x : ZMod K) :
    -(-x - 1) - 1 = x := by
  ring

/-- Elements of `ZMod K` with parity `0` are multiples of `2` for even `K`. -/
private lemma exists_two_mul_of_parity_zero {K : ℕ} [NeZero K] (hEven : 2 ∣ K)
    (x : ZMod K) (hx : parityHom K hEven x = 0) :
    ∃ t : ZMod K, 2 * t = x := by
  have hcast : ((x.val : ℕ) : ZMod 2) = 0 := by
    have : parityHom K hEven ((x.val : ℕ) : ZMod K) = 0 := by
      rwa [ZMod.natCast_zmod_val]
    simpa [parityHom, map_natCast] using this
  have h2dvd : 2 ∣ x.val := (ZMod.natCast_eq_zero_iff x.val 2).mp hcast
  rcases h2dvd with ⟨m, hm⟩
  refine ⟨(m : ZMod K), ?_⟩
  rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_mul, ← hm, ZMod.natCast_zmod_val]

/-- Flipping coordinate `i` via `r_i ↦ -r_i - 1` maps `parityFiber ε` bijectively onto
`parityFiber (Function.update ε i (ε i + 1))` and preserves any `CoordReflectInvariant`
function. -/
private lemma sum_parityFiber_update {K n : ℕ} [NeZero K] (hEven : 2 ∣ K)
    {F : (Fin n → ZMod K) → ℚ} (hF : CoordReflectInvariant K n F)
    (ε : Fin n → ZMod 2) (i : Fin n) :
    ∑ r ∈ parityFiber hEven (Function.update ε i (ε i + 1)), F r =
      ∑ r ∈ parityFiber hEven ε, F r := by
  symm
  refine Finset.sum_bij (fun r _ => Function.update r i (-(r i) - 1)) ?_ ?_ ?_ ?_
  · intro r hr
    have hpar : parityVec hEven r = ε := (Finset.mem_filter.mp hr).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    funext j
    by_cases hj : j = i
    · subst hj
      have hj_eq : parityHom K hEven (r j) = ε j := congrFun hpar j
      simp [parityVec, parityHom_reflect, hj_eq]
    · simp [parityVec, Function.update_of_ne hj, ← hpar]
  · intro r₁ _ r₂ _ h
    funext j
    by_cases hj : j = i
    · subst hj
      have hi := congrFun h j
      simp only [Function.update_self] at hi
      have := congrArg (fun x : ZMod K => -x - 1) hi
      simpa [reflect_involutive] using this
    · have hj_eq := congrFun h j
      simpa [Function.update_of_ne hj] using hj_eq
  · intro r' hr'
    have hpar' : parityVec hEven r' = Function.update ε i (ε i + 1) :=
      (Finset.mem_filter.mp hr').2
    refine ⟨Function.update r' i (-(r' i) - 1), ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      funext j
      by_cases hj : j = i
      · subst hj
        have hi : parityHom K hEven (r' j) = ε j + 1 := by
          have := congrFun hpar' j
          simpa [parityVec] using this
        simp only [parityVec, Function.update_self, parityHom_reflect, hi]
        have hadd : ∀ y : ZMod 2, y + 1 + 1 = y := by decide
        exact hadd (ε j)
      · have hj_eq : parityHom K hEven (r' j) = ε j := by
          have := congrFun hpar' j
          simpa [parityVec, Function.update_of_ne hj] using this
        simpa [parityVec, Function.update_of_ne hj] using hj_eq
    · funext j
      by_cases hj : j = i
      · subst hj
        simp
      · simp [Function.update_of_ne hj]
  · intro r _
    exact (hF i r).symm

/-- Flipping any finite set of coordinates `s` preserves the sum of `F` over a parity fiber. -/
private lemma sum_parityFiber_flipSet {K n : ℕ} [NeZero K] (hEven : 2 ∣ K)
    {F : (Fin n → ZMod K) → ℚ} (hF : CoordReflectInvariant K n F)
    (ε : Fin n → ZMod 2) (s : Finset (Fin n)) :
    ∑ r ∈ parityFiber hEven (fun i => if i ∈ s then ε i + 1 else ε i), F r =
      ∑ r ∈ parityFiber hEven ε, F r := by
  induction s using Finset.cons_induction with
  | empty =>
    simp
  | cons a s ha ih =>
    have hupd : (fun i => if i ∈ Finset.cons a s ha then ε i + 1 else ε i) =
        Function.update (fun i => if i ∈ s then ε i + 1 else ε i) a
          ((fun i => if i ∈ s then ε i + 1 else ε i) a + 1) := by
      funext i
      by_cases hi : i = a
      · subst hi
        simp [ha]
      · simp [hi]
    rw [hupd, sum_parityFiber_update hEven hF, ih]

/-- All parity fibers have the exact same sum for any `CoordReflectInvariant` function `F`. -/
private lemma sum_parityFiber_eq {K n : ℕ} [NeZero K] (hEven : 2 ∣ K)
    {F : (Fin n → ZMod K) → ℚ} (hF : CoordReflectInvariant K n F)
    (ε₁ ε₂ : Fin n → ZMod 2) :
    ∑ r ∈ parityFiber hEven ε₁, F r = ∑ r ∈ parityFiber hEven ε₂, F r := by
  let s : Finset (Fin n) := Finset.univ.filter (fun i => ε₁ i ≠ ε₂ i)
  have heq : ε₁ = fun i => if i ∈ s then ε₂ i + 1 else ε₂ i := by
    funext i
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hi : ε₁ i = ε₂ i
    · simp [hi]
    · simp only [hi, ite_true, ne_eq, not_false_eq_true]
      have hne_add : ∀ a b : ZMod 2, a ≠ b → a = b + 1 := by decide
      exact hne_add (ε₁ i) (ε₂ i) hi
  rw [heq]
  exact sum_parityFiber_flipSet hEven hF ε₂ s

/-- All parity fibers have the exact same cardinality. -/
private lemma card_parityFiber_eq {K n : ℕ} [NeZero K] (hEven : 2 ∣ K)
    (ε₁ ε₂ : Fin n → ZMod 2) :
    (parityFiber hEven ε₁).card = (parityFiber hEven ε₂).card := by
  have hconst : CoordReflectInvariant K n (fun _ => (1 : ℚ)) := fun _ _ => rfl
  have h := sum_parityFiber_eq hEven hconst ε₁ ε₂
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h

/-- **Generalized parity-invisibility.** For even `K > 0`, any additive subgroup `J` of
`Fin n → ZMod K` containing every doubled vector `fun i => 2 * r i`, any coset shift `c`, and
any `CoordReflectInvariant` function `F`, the uniform average of `F` over `c + J` equals its
uniform average over all of `Fin n → ZMod K`. -/
theorem parity_invisibility_general {K n : ℕ} [NeZero K] (hEven : 2 ∣ K)
    (J : AddSubgroup (Fin n → ZMod K)) [DecidablePred (· ∈ J)]
    (hTwo : ∀ r : Fin n → ZMod K, (fun i => 2 * r i) ∈ J)
    (c : Fin n → ZMod K)
    (F : (Fin n → ZMod K) → ℚ) (hF : CoordReflectInvariant K n F) :
    finsetAvg ((Finset.univ.filter (· ∈ J)).image (c + ·)) F =
      (∑ r : Fin n → ZMod K, F r) / (Fintype.card (Fin n → ZMod K) : ℚ) := by
  set S : Finset (Fin n → ZMod K) := (Finset.univ.filter (· ∈ J)).image (c + ·) with hS_def
  set E : Finset (Fin n → ZMod 2) := S.image (parityVec hEven) with hE_def
  -- Because `J` contains all doubled vectors, `S` is a union of complete parity fibers.
  have hS_fiber_eq : ∀ ε ∈ E, S.filter (fun r => parityVec hEven r = ε) = parityFiber hEven ε := by
    intro ε hε
    ext r
    simp only [Finset.mem_filter, parityFiber, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro hr
    rcases Finset.mem_image.mp hε with ⟨r', hr', hr'_par⟩
    rcases Finset.mem_image.mp hr' with ⟨j, hj_mem, rfl⟩
    have hj : j ∈ J := (Finset.mem_filter.mp hj_mem).2
    have hdiff_par : ∀ i : Fin n, parityHom K hEven (r i - (c + j) i) = 0 := by
      intro i
      rw [map_sub]
      have hri : parityHom K hEven (r i) = ε i := congrFun hr i
      have hci : parityHom K hEven ((c + j) i) = ε i := congrFun hr'_par i
      rw [hri, hci, sub_self]
    have hdiff_two : ∀ i : Fin n, ∃ t : ZMod K, 2 * t = r i - (c + j) i :=
      fun i => exists_two_mul_of_parity_zero hEven _ (hdiff_par i)
    choose t ht using hdiff_two
    have htJ : (r - (c + j)) ∈ J := by
      have : r - (c + j) = fun i => 2 * t i := by funext i; exact (ht i).symm
      rw [this]
      exact hTwo t
    refine Finset.mem_image.mpr ⟨(r - (c + j)) + j, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, J.add_mem htJ hj⟩
    · funext i
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
  have hS_sum : ∑ r ∈ S, F r = (E.card : ℚ) * ∑ r ∈ parityFiber hEven 0, F r := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := E) (g := parityVec hEven)
      (fun r hr => Finset.mem_image_of_mem _ hr)]
    calc
      ∑ ε ∈ E, ∑ r ∈ S.filter (fun r => parityVec hEven r = ε), F r
          = ∑ ε ∈ E, ∑ r ∈ parityFiber hEven ε, F r :=
            Finset.sum_congr rfl fun ε hε => by rw [hS_fiber_eq ε hε]
      _ = ∑ _ε ∈ E, ∑ r ∈ parityFiber hEven 0, F r :=
            Finset.sum_congr rfl fun ε _ => sum_parityFiber_eq hEven hF ε 0
      _ = (E.card : ℚ) * ∑ r ∈ parityFiber hEven 0, F r := by
            simp [Finset.sum_const, nsmul_eq_mul]
  have hS_card : (S.card : ℚ) = (E.card : ℚ) * ((parityFiber (n := n) hEven 0).card : ℚ) := by
    have h1 := (Finset.sum_fiberwise_of_maps_to (s := S) (t := E) (g := parityVec hEven)
      (f := fun _ => (1 : ℚ)) (fun r hr => Finset.mem_image_of_mem _ hr)).symm
    have hleft : ∑ _r ∈ S, (1 : ℚ) = (S.card : ℚ) := by simp
    rw [hleft] at h1
    rw [h1]
    calc
      ∑ ε ∈ E, ∑ _r ∈ S.filter (fun r => parityVec hEven r = ε), (1 : ℚ)
          = ∑ ε ∈ E, ((parityFiber (n := n) hEven ε).card : ℚ) :=
            Finset.sum_congr rfl fun ε hε => by rw [hS_fiber_eq ε hε]; simp
      _ = ∑ _ε ∈ E, ((parityFiber (n := n) hEven 0).card : ℚ) :=
            Finset.sum_congr rfl fun ε _ => by exact_mod_cast card_parityFiber_eq hEven ε 0
      _ = (E.card : ℚ) * ((parityFiber (n := n) hEven 0).card : ℚ) := by
            simp [Finset.sum_const, nsmul_eq_mul]
  have hall_sum : ∑ r : Fin n → ZMod K, F r =
      (Fintype.card (Fin n → ZMod 2) : ℚ) * ∑ r ∈ parityFiber hEven 0, F r := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := parityVec hEven) (fun _ _ => Finset.mem_univ _)]
    calc
      ∑ ε : Fin n → ZMod 2, ∑ r ∈ parityFiber hEven ε, F r
          = ∑ _ε : Fin n → ZMod 2, ∑ r ∈ parityFiber hEven 0, F r :=
            Finset.sum_congr rfl fun ε _ => sum_parityFiber_eq hEven hF ε 0
      _ = (Fintype.card (Fin n → ZMod 2) : ℚ) * ∑ r ∈ parityFiber hEven 0, F r := by
            simp [Finset.sum_const, nsmul_eq_mul]
  have hall_card : (Fintype.card (Fin n → ZMod K) : ℚ) =
      (Fintype.card (Fin n → ZMod 2) : ℚ) * ((parityFiber (n := n) hEven 0).card : ℚ) := by
    have h1 := (Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Fin n → ZMod K)))
      (t := (Finset.univ : Finset (Fin n → ZMod 2)))
      (g := parityVec hEven) (f := fun _ => (1 : ℚ)) (fun _ _ => Finset.mem_univ _)).symm
    have hleft : ∑ _r : Fin n → ZMod K, (1 : ℚ) = (Fintype.card (Fin n → ZMod K) : ℚ) := by simp
    rw [hleft] at h1
    rw [h1]
    calc
      ∑ ε : Fin n → ZMod 2, ∑ _r ∈ parityFiber hEven ε, (1 : ℚ)
          = ∑ ε : Fin n → ZMod 2, ((parityFiber (n := n) hEven ε).card : ℚ) := by simp
      _ = ∑ _ε : Fin n → ZMod 2, ((parityFiber (n := n) hEven 0).card : ℚ) :=
            Finset.sum_congr rfl fun ε _ => by exact_mod_cast card_parityFiber_eq hEven ε 0
      _ = (Fintype.card (Fin n → ZMod 2) : ℚ) * ((parityFiber (n := n) hEven 0).card : ℚ) := by
            simp [Finset.sum_const, nsmul_eq_mul]
  have hc_mem : c ∈ S := by
    refine Finset.mem_image.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, J.zero_mem⟩, add_zero c⟩
  have hE_ne : (E.card : ℚ) ≠ 0 := by
    have : 0 < E.card := Finset.card_pos.mpr ⟨parityVec hEven c, Finset.mem_image_of_mem _ hc_mem⟩
    exact_mod_cast this.ne'
  have hU_ne : (Fintype.card (Fin n → ZMod 2) : ℚ) ≠ 0 := by
    have : 0 < Fintype.card (Fin n → ZMod 2) := Fintype.card_pos_iff.mpr ⟨0⟩
    exact_mod_cast this.ne'
  unfold finsetAvg
  rw [hS_sum, hS_card, hall_sum, hall_card,
    mul_div_mul_left _ _ hE_ne, mul_div_mul_left _ _ hU_ne]

/-- Product corollary of `parity_invisibility_general`: for a single-coordinate function
`f : ZMod K → ℚ` satisfying `f (-r - 1) = f r`, the uniform average of `∏ i, f (r i)` over any
coset `c + J` with `2 • ⊤ ≤ J` equals `((∑ t : ZMod K, f t) / K) ^ n`. -/
theorem parity_invisibility_prod {K n : ℕ} [NeZero K] (hEven : 2 ∣ K)
    (J : AddSubgroup (Fin n → ZMod K)) [DecidablePred (· ∈ J)]
    (hTwo : ∀ r : Fin n → ZMod K, (fun i => 2 * r i) ∈ J)
    (c : Fin n → ZMod K)
    (f : ZMod K → ℚ) (hf : ∀ r : ZMod K, f (-r - 1) = f r) :
    finsetAvg ((Finset.univ.filter (· ∈ J)).image (c + ·)) (fun r => ∏ i : Fin n, f (r i)) =
      ((∑ t : ZMod K, f t) / (K : ℚ)) ^ n := by
  have hF : CoordReflectInvariant K n (fun r => ∏ i : Fin n, f (r i)) := by
    intro i r
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j = i
    · subst hj
      simp [hf (r j)]
    · simp [Function.update_of_ne hj]
  rw [parity_invisibility_general hEven J hTwo c _ hF]
  have hsum : (∑ r : Fin n → ZMod K, ∏ i : Fin n, f (r i)) = (∑ t : ZMod K, f t) ^ n := by
    have hps := Fintype.prod_sum (fun (_ : Fin n) (t : ZMod K) => f t)
    simpa [Finset.prod_const, Finset.card_univ] using hps.symm
  have hcard : Fintype.card (Fin n → ZMod K) = K ^ n := by
    simp [Fintype.card_pi, ZMod.card]
  rw [hsum, hcard, Nat.cast_pow, div_pow]

/-! ## Bridge to `Rq (2 ^ r) k` ideals -/

/-- Additive projection from `Rq n k` to coordinate vectors modulo `2 ^ κ`, composing
`coeffEquiv` with coordinatewise reduction from `ZMod (2 ^ k)` to `ZMod (2 ^ κ)`. -/
noncomputable def modKCoordHom (n k κ : ℕ) (hn : 0 < n) (hκ : κ ≤ k) :
    Rq n k →+ (Fin n → ZMod (2 ^ κ)) where
  toFun f i := ZMod.castHom (Nat.pow_dvd_pow 2 hκ) (ZMod (2 ^ κ)) (coeffEquiv n k hn f i)
  map_zero' := by funext i; simp
  map_add' f g := by funext i; simp [map_add]

/-- Any ideal `I` of `Rq n k` containing `(2)` projects modulo `2 ^ κ` to an additive subgroup
of `Fin n → ZMod (2 ^ κ)` containing every doubled vector `fun i => 2 * v i`. -/
theorem modK_ideal_contains_two {n k κ : ℕ} (hn : 0 < n) (hκ : κ ≤ k)
    (I : Ideal (Rq n k)) (h2 : Ideal.span {(2 : Rq n k)} ≤ I) :
    ∀ v : Fin n → ZMod (2 ^ κ),
      (fun i => 2 * v i) ∈ I.toAddSubgroup.map (modKCoordHom n k κ hn hκ) := by
  intro v
  let t : Fin n → ZMod (2 ^ k) := fun i => ((v i).val : ZMod (2 ^ k))
  let f : Rq n k := (coeffEquiv n k hn).symm t
  have h2f : 2 * f ∈ I := h2 (Ideal.mem_span_singleton.mpr ⟨f, rfl⟩)
  refine ⟨2 * f, h2f, ?_⟩
  funext i
  change ZMod.castHom (Nat.pow_dvd_pow 2 hκ) (ZMod (2 ^ κ)) (coeffEquiv n k hn (2 * f) i) =
    2 * v i
  rw [coeffEquiv_two_mul, map_mul, map_ofNat]
  have hcoeff : coeffEquiv n k hn f i = t i := by
    exact congrFun ((coeffEquiv n k hn).apply_symm_apply t) i
  rw [hcoeff]
  change 2 * ZMod.castHom (Nat.pow_dvd_pow 2 hκ) (ZMod (2 ^ κ)) ((v i).val : ZMod (2 ^ k)) =
    2 * v i
  rw [map_natCast, ZMod.natCast_zmod_val]

/-- **Parity-invisibility for `Rq (2 ^ r) k` ideals.** For any good secret `s` (at least one
coordinate outside `(2)`), `1 ≤ κ ≤ k`, any `CoordReflectInvariant` function `F` on
`Fin (2 ^ r) → ZMod (2 ^ κ)`, and any shift `c`, the uniform average over `a : Fin ℓ → Rq (2 ^ r) k`
of `F` applied to the shifted mod-`2 ^ κ` coordinates of `∑ j, a j * s j` equals the uniform
average of `F` over all of `Fin (2 ^ r) → ZMod (2 ^ κ)`. -/
theorem parity_invisibility_rq_ideal {r k ℓ κ : ℕ}
    (hr : 1 ≤ r) (hκ1 : 1 ≤ κ) (hκk : κ ≤ k)
    (s : Fin ℓ → Rq (2 ^ r) k) (hgood : isGoodSecret (2 ^ r) k ℓ s)
    (F : (Fin (2 ^ r) → ZMod (2 ^ κ)) → ℚ)
    (hF : CoordReflectInvariant (2 ^ κ) (2 ^ r) F)
    (c : Fin (2 ^ r) → ZMod (2 ^ κ)) :
    (∑ a : Fin ℓ → Rq (2 ^ r) k,
        F (fun i =>
          ZMod.castHom (Nat.pow_dvd_pow 2 hκk) (ZMod (2 ^ κ))
            (coeffEquiv (2 ^ r) k (Nat.pos_of_ne_zero (pow_ne_zero r two_ne_zero))
              (∑ j : Fin ℓ, a j * s j) i) + c i)) /
      (Fintype.card (Fin ℓ → Rq (2 ^ r) k) : ℚ) =
    (∑ v : Fin (2 ^ r) → ZMod (2 ^ κ), F v) / ((2 ^ κ : ℚ) ^ (2 ^ r)) := by
  classical
  have hn : 0 < 2 ^ r := Nat.pos_of_ne_zero (pow_ne_zero r two_ne_zero)
  have hk : 1 ≤ k := le_trans hκ1 hκk
  have hEven : 2 ∣ 2 ^ κ := dvd_pow_self 2 (by omega)
  let φ : (Fin ℓ → Rq (2 ^ r) k) →+ (Fin (2 ^ r) → ZMod (2 ^ κ)) :=
    { toFun := fun a => modKCoordHom (2 ^ r) k κ hn hκk (∑ j : Fin ℓ, a j * s j)
      map_zero' := by simp
      map_add' := fun a b => by
        have hsum : ∑ j : Fin ℓ, (a + b) j * s j =
            (∑ j : Fin ℓ, a j * s j) + (∑ j : Fin ℓ, b j * s j) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by simp [add_mul]
        rw [hsum, map_add] }
  -- The image `φ.range` matches the mod-`2 ^ κ` image of `secretIdeal (2 ^ r) k ℓ s`.
  have hrange_eq : φ.range =
      (secretIdeal (2 ^ r) k ℓ s).toAddSubgroup.map (modKCoordHom (2 ^ r) k κ hn hκk) := by
    ext v
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨∑ j : Fin ℓ, a j * s j, Ideal.mem_span_range_iff_exists_fun.mpr ⟨a, rfl⟩, rfl⟩
    · rintro ⟨f, hf, rfl⟩
      rcases Ideal.mem_span_range_iff_exists_fun.mp hf with ⟨a, rfl⟩
      exact ⟨a, rfl⟩
  have hTwo : ∀ v : Fin (2 ^ r) → ZMod (2 ^ κ), (fun i => 2 * v i) ∈ φ.range := by
    rw [hrange_eq]
    exact modK_ideal_contains_two hn hκk (secretIdeal (2 ^ r) k ℓ s)
      (two_mem_secretIdeal_of_isGoodSecret r k ℓ hr hk s hgood)
  -- Push the uniform average forward onto `φ.range`, then shift by `c`.
  have hpush := inner_prod_pushforward_uniform φ (fun v => F (v + c))
  have himg_eq : Finset.univ.image φ = Finset.univ.filter (· ∈ φ.range) := by
    ext v
    simp [AddMonoidHom.mem_range]
  have hsum_shift : ∑ v ∈ Finset.univ.filter (· ∈ φ.range), F (v + c) =
      ∑ v ∈ (Finset.univ.filter (· ∈ φ.range)).image (c + ·), F v := by
    symm
    exact Finset.sum_image (fun x _ y _ h => add_left_cancel h) |>.trans
      (Finset.sum_congr rfl fun v _ => by rw [add_comm])
  have hcard_shift : ((Finset.univ.filter (· ∈ φ.range)).image (c + ·)).card =
      (Finset.univ.filter (· ∈ φ.range)).card :=
    Finset.card_image_of_injective _ (add_right_injective c)
  have hgen := parity_invisibility_general hEven φ.range hTwo c F hF
  unfold finsetAvg at hgen
  have hcard_full : Fintype.card (Fin (2 ^ r) → ZMod (2 ^ κ)) = (2 ^ κ) ^ (2 ^ r) := by
    simp [Fintype.card_pi, ZMod.card]
  have hleft_eq : (∑ a : Fin ℓ → Rq (2 ^ r) k,
        F (fun i =>
          ZMod.castHom (Nat.pow_dvd_pow 2 hκk) (ZMod (2 ^ κ))
            (coeffEquiv (2 ^ r) k hn (∑ j : Fin ℓ, a j * s j) i) + c i)) =
      ∑ a : Fin ℓ → Rq (2 ^ r) k, F (φ a + c) := rfl
  rw [hleft_eq, hpush, himg_eq, hsum_shift, ← hcard_shift, hgen, hcard_full]
  push_cast
  rfl

end MLWR
