module

public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Power-of-two cyclotomic quotient rings modulo powers of two

This module formalizes the finite chain ring `R_{2^k} = ℤ_{2^k}[x]/(x^n + 1)` as `AdjoinRoot`
and establishes the algebraic structure needed for parity-invisibility reductions over power-of-two
cyclotomic rings:

- **Coefficient coordinates:** `coeffEquiv`, `card_Rq`, and `mem_span_two_iff_even_coeffs` identify
  `Rq n k` with `Fin n → ZMod (2 ^ k)` and characterize `(2)` by even coefficients.
- **Augmentation character:** `epsHom` evaluates polynomials at `1` modulo `2`, and
  `epsHom_coeff_sum` equates it to the parity sum of coefficients.
- **Chain-ring structure at `n = 2 ^ r`:** `two_mem_span_X_sub_one`,
  `ker_epsHom_eq_span_X_sub_one`, `isUnit_iff_epsHom_eq_one`, and `X_sub_one_pow_eq_two_mul_unit`
  show that `ker epsHom = (x - 1)` is the unique maximal ideal and `(x - 1) ^ (2 ^ r) = 2 * u`
  for a unit `u`.
- **Good-secret dichotomy:** `two_mem_secretIdeal_of_isGoodSecret` shows that any secret vector
  with at least one entry outside `(2)` generates an ideal containing `(2)`.

## Proof route

1. Construct an integer polynomial `H` with `(X - 1) ^ (2 ^ r) - (X ^ (2 ^ r) + 1) = 2 * H` and
   `H.eval 1 = -1` by Frobenius reduction modulo `2` (`exists_poly_X_sub_one_pow_sub_modulus`,
   *proven*).
2. Image `u` of `H` in `Rq (2 ^ r) k` gives `(x - 1) ^ (2 ^ r) = 2 * u`, so `x - 1` is nilpotent
   and `2 ∈ (x - 1)` (*proven*, without assuming `IsUnit u`).
3. Deduce `ker epsHom = (x - 1)` and `IsUnit f ↔ epsHom f = 1`, which in turn gives `IsUnit u`
   (*proven*).
4. Step `m` upward from `0` to `2 ^ r` to show every `x ∉ (2)` has the form `(x - 1) ^ m * w` with
   `m < 2 ^ r` and `IsUnit w`, hence `2 ∈ (x)` (*proven*).

## Design notes

`coeffEquiv` handles `k = 0` by a subsingleton branch so its signature requires only `0 < n`;
all augmentation and ideal-structure statements require `1 ≤ k` so `ZMod (2 ^ k)` is nontrivial
and admits the canonical projection `ZMod.castHom` to `ZMod 2`.
-/

@[expose] public section

namespace MLWR

open Polynomial

/-- The cyclotomic quotient ring `ℤ_{2^k}[x] / (x^n + 1)` represented via `AdjoinRoot`. -/
abbrev Rq (n k : ℕ) : Type :=
  AdjoinRoot (Polynomial.X ^ n + 1 : Polynomial (ZMod (2 ^ k)))

/-- `ZMod (2 ^ k)` is nontrivial when `1 ≤ k`. -/
private lemma nontrivial_zmod_two_pow {k : ℕ} (hk : 1 ≤ k) : Nontrivial (ZMod (2 ^ k)) := by
  have hgt : 1 < 2 ^ k := by
    calc 1 < 2 ^ 1 := by decide
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  exact ZMod.nontrivial_iff.mpr (by omega)

/-- Every element of `ZMod 2` is either `0` or `1`. -/
private lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- `Rq n 0` is a subsingleton because its base ring `ZMod 1` is a subsingleton. -/
private lemma subsingleton_Rq_zero (n : ℕ) : Subsingleton (Rq n 0) := by
  have hsub : Subsingleton (ZMod (2 ^ 0)) := by
    change Subsingleton (ZMod 1)
    infer_instance
  refine ⟨fun a b => ?_⟩
  have h10 : (1 : Rq n 0) = 0 := by
    rw [← map_one (algebraMap (ZMod (2 ^ 0)) (Rq n 0)),
      ← map_zero (algebraMap (ZMod (2 ^ 0)) (Rq n 0))]
    exact congrArg _ (hsub.elim (1 : ZMod (2 ^ 0)) 0)
  calc a = a * 1 := (mul_one a).symm
    _ = a * 0 := by rw [h10]
    _ = 0 := mul_zero a
    _ = b * 0 := (mul_zero b).symm
    _ = b * 1 := by rw [h10]
    _ = b := mul_one b

/-- Coordinate equivalence between `Rq n k` and length-`n` coefficient vectors over `ZMod (2 ^ k)`,
built from `AdjoinRoot.powerBasis'` and `Polynomial.monic_X_pow_add_C`. For `k = 0` both sides are
subsingletons. -/
noncomputable def coeffEquiv (n k : ℕ) (hn : 0 < n) :
    Rq n k ≃ₗ[ZMod (2 ^ k)] (Fin n → ZMod (2 ^ k)) :=
  match k with
  | 0 =>
    letI : Subsingleton (ZMod (2 ^ 0)) := by
      change Subsingleton (ZMod 1)
      infer_instance
    letI : Subsingleton (Rq n 0) :=
      ⟨fun a b => by
        have h10 : (1 : Rq n 0) = 0 := by
          rw [← map_one (algebraMap (ZMod (2 ^ 0)) (Rq n 0)),
            ← map_zero (algebraMap (ZMod (2 ^ 0)) (Rq n 0))]
          exact congrArg _ (Subsingleton.elim (1 : ZMod (2 ^ 0)) 0)
        calc a = a * 1 := (mul_one a).symm
          _ = a * 0 := by rw [h10]
          _ = 0 := mul_zero a
          _ = b * 0 := (mul_zero b).symm
          _ = b * 1 := by rw [h10]
          _ = b := mul_one b⟩
    { toFun := fun _ _ => 0
      invFun := fun _ => 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => funext fun _ => Subsingleton.elim _ _
      map_add' := fun _ _ => funext fun _ => Subsingleton.elim _ _
      map_smul' := fun _ _ => funext fun _ => Subsingleton.elim _ _ }
  | k + 1 =>
    let hmonic : (Polynomial.X ^ n + 1 : Polynomial (ZMod (2 ^ (k + 1)))).Monic := by
      simpa using
        Polynomial.monic_X_pow_add_C (R := ZMod (2 ^ (k + 1))) (a := (1 : ZMod (2 ^ (k + 1)))) hn.ne'
    let hdeg : (Polynomial.X ^ n + 1 : Polynomial (ZMod (2 ^ (k + 1)))).natDegree = n := by
      have : Nontrivial (ZMod (2 ^ (k + 1))) := nontrivial_zmod_two_pow (Nat.succ_pos k)
      simp
    ((AdjoinRoot.powerBasis' hmonic).basis.equivFun).trans
      (LinearEquiv.funCongrLeft (ZMod (2 ^ (k + 1))) (ZMod (2 ^ (k + 1))) (finCongr hdeg.symm))

/-- `Rq n k` is finite whenever `n ≠ 0`, transported along `coeffEquiv`. -/
noncomputable instance instFintypeRq (n k : ℕ) [NeZero n] : Fintype (Rq n k) :=
  Fintype.ofEquiv (Fin n → ZMod (2 ^ k)) (coeffEquiv n k (NeZero.pos n)).symm.toEquiv

/-- `Rq n k` has decidable equality whenever `n ≠ 0`, transported along `coeffEquiv`. -/
noncomputable instance instDecidableEqRq (n k : ℕ) [NeZero n] : DecidableEq (Rq n k) :=
  (coeffEquiv n k (NeZero.pos n)).toEquiv.decidableEq

/-- The cardinality of `Rq n k` is `(2 ^ k) ^ n` for nonzero `n`. -/
theorem card_Rq (n k : ℕ) [NeZero n] : Fintype.card (Rq n k) = (2 ^ k) ^ n := by
  have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  calc Fintype.card (Rq n k)
      = Fintype.card (Fin n → ZMod (2 ^ k)) :=
        Fintype.card_congr (coeffEquiv n k (NeZero.pos n)).toEquiv
    _ = (2 ^ k) ^ n := by simp [ZMod.card]

/-- Reconstructing an element of `Rq n k` from its coefficient vector sums `c i • x^i`. -/
theorem coeffEquiv_symm_apply (n k : ℕ) (hn : 0 < n) (c : Fin n → ZMod (2 ^ k)) :
    (coeffEquiv n k hn).symm c =
      ∑ i : Fin n,
        c i • (AdjoinRoot.root (Polynomial.X ^ n + 1 : Polynomial (ZMod (2 ^ k)))) ^ (i : ℕ) := by
  cases k with
  | zero => exact (subsingleton_Rq_zero n).elim _ _
  | succ k =>
    -- Unfold `coeffEquiv` and rewrite the power-basis elements as powers of `root`.
    have hmonic : (Polynomial.X ^ n + 1 : Polynomial (ZMod (2 ^ (k + 1)))).Monic := by
      simpa using
        Polynomial.monic_X_pow_add_C (R := ZMod (2 ^ (k + 1))) (a := (1 : ZMod (2 ^ (k + 1)))) hn.ne'
    have hdeg : (Polynomial.X ^ n + 1 : Polynomial (ZMod (2 ^ (k + 1)))).natDegree = n := by
      have : Nontrivial (ZMod (2 ^ (k + 1))) := nontrivial_zmod_two_pow (Nat.succ_pos k)
      simp
    let pb := AdjoinRoot.powerBasis' hmonic
    change (pb.basis.equivFun.symm (c ∘ finCongr hdeg)) = _
    rw [Module.Basis.equivFun_symm_apply]
    refine Fintype.sum_equiv (finCongr hdeg) _ _ fun i => ?_
    change c (finCongr hdeg i) • pb.basis i =
      c (finCongr hdeg i) • (AdjoinRoot.root _) ^ ((finCongr hdeg i : Fin n) : ℕ)
    rw [pb.basis_eq_pow i]
    rfl

/-- Mapping a basis power `x^i` (`i < n`) through `coeffEquiv` yields the `i`-th indicator. -/
theorem coeffEquiv_root_pow (n k : ℕ) (hn : 0 < n) (hk : 1 ≤ k) (i j : Fin n) :
    coeffEquiv n k hn
        ((AdjoinRoot.root (Polynomial.X ^ n + 1 : Polynomial (ZMod (2 ^ k)))) ^ (i : ℕ)) j =
      if j = i then 1 else 0 := by
  have _ := hk
  have heq :
      (AdjoinRoot.root (Polynomial.X ^ n + 1 : Polynomial (ZMod (2 ^ k)))) ^ (i : ℕ) =
      (coeffEquiv n k hn).symm (Pi.single i 1) := by
    rw [coeffEquiv_symm_apply, Finset.sum_eq_single i]
    · simp
    · intro l _ hl
      simp [Pi.single_eq_of_ne hl]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [heq, LinearEquiv.apply_symm_apply]
  simp [Pi.single_apply]

/-- For a polynomial of degree strictly below `n`, `coeffEquiv` reads off its raw coefficients. -/
theorem coeffEquiv_mk_eq_coeff (n k : ℕ) (hn : 0 < n) (hk : 1 ≤ k)
    (p : Polynomial (ZMod (2 ^ k))) (hp : p.natDegree < n) (i : Fin n) :
    coeffEquiv n k hn
        (AdjoinRoot.mk (Polynomial.X ^ n + 1 : Polynomial (ZMod (2 ^ k))) p) i =
      p.coeff i := by
  have _ := hk
  have hsum : AdjoinRoot.mk (Polynomial.X ^ n + 1 : Polynomial (ZMod (2 ^ k))) p =
      (coeffEquiv n k hn).symm (fun j => p.coeff j) := by
    rw [coeffEquiv_symm_apply]
    have hp_eq : p = ∑ j : Fin n, Polynomial.C (p.coeff j) * Polynomial.X ^ (j : ℕ) := by
      ext m
      rw [Polynomial.finsetSum_coeff]
      by_cases hm : m < n
      · rw [Finset.sum_eq_single ⟨m, hm⟩]
        · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        · intro j _ hj
          have hne : m ≠ (j : ℕ) := fun h => hj (Fin.ext h.symm)
          simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
        · intro h
          simp at h
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hp (not_lt.mp hm))]
        refine (Finset.sum_eq_zero fun j _ => ?_).symm
        have hne : m ≠ (j : ℕ) := by omega
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
    conv_lhs => rw [hp_eq]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, Algebra.smul_def]
    rfl
  rw [hsum, LinearEquiv.apply_symm_apply]

/-- A scalar `a : ZMod (2 ^ k)` sits in coordinate `0` under `coeffEquiv`. -/
theorem coeffEquiv_algebraMap (n k : ℕ) (hn : 0 < n) (hk : 1 ≤ k)
    (a : ZMod (2 ^ k)) (i : Fin n) :
    coeffEquiv n k hn (algebraMap (ZMod (2 ^ k)) (Rq n k) a) i =
      if (i : ℕ) = 0 then a else 0 := by
  have hdeg : (Polynomial.C a).natDegree < n := by
    rw [Polynomial.natDegree_C]
    exact hn
  change coeffEquiv n k hn
      (AdjoinRoot.mk (Polynomial.X ^ n + 1 : Polynomial (ZMod (2 ^ k))) (Polynomial.C a)) i = _
  rw [coeffEquiv_mk_eq_coeff n k hn hk (Polynomial.C a) hdeg i, Polynomial.coeff_C]

/-- Multiplication by `2` acts coordinatewise under `coeffEquiv`. -/
theorem coeffEquiv_two_mul (n k : ℕ) (hn : 0 < n) (f : Rq n k) (i : Fin n) :
    coeffEquiv n k hn (2 * f) i = 2 * coeffEquiv n k hn f i := by
  have htwo : (2 : Rq n k) * f = (2 : ZMod (2 ^ k)) • f := by
    rw [Algebra.smul_def, map_ofNat]
  rw [htwo, map_smul, Pi.smul_apply, smul_eq_mul]

/-- The augmentation homomorphism `Rq n k →+* ZMod 2` sending `x ↦ 1` and reducing coefficients
modulo `2`. -/
noncomputable def epsHom (n k : ℕ) (hk : 1 ≤ k) : Rq n k →+* ZMod 2 :=
  AdjoinRoot.lift (ZMod.castHom (dvd_pow_self 2 (by omega)) (ZMod 2)) (1 : ZMod 2) (by
    rw [eval₂_add, eval₂_X_pow, eval₂_one, one_pow]
    decide)

/-- On the quotient image of a polynomial `p`, `epsHom` evaluates `p` at `1` modulo `2`. -/
theorem epsHom_mk (n k : ℕ) (hk : 1 ≤ k) (p : Polynomial (ZMod (2 ^ k))) :
    epsHom n k hk (AdjoinRoot.mk (Polynomial.X ^ n + 1 : Polynomial (ZMod (2 ^ k))) p) =
      ZMod.castHom (dvd_pow_self 2 (by omega)) (ZMod 2) (p.eval 1) := by
  simp only [epsHom, AdjoinRoot.lift_mk]
  rw [Polynomial.eval₂_eq_eval_map]
  have h1 : (1 : ZMod 2) =
      ZMod.castHom (dvd_pow_self 2 (Nat.pos_iff_ne_zero.mp hk)) (ZMod 2) 1 := (map_one _).symm
  rw [h1, Polynomial.eval_map_apply]

/-- `epsHom` sends the adjoined root `x` to `1`. -/
theorem epsHom_root (n k : ℕ) (hk : 1 ≤ k) :
    epsHom n k hk (AdjoinRoot.root (Polynomial.X ^ n + 1 : Polynomial (ZMod (2 ^ k)))) = 1 := by
  simp [epsHom]

/-- `epsHom` equals the sum of all polynomial coefficients reduced modulo `2`. -/
theorem epsHom_coeff_sum (n k : ℕ) (hn : 0 < n) (hk : 1 ≤ k) (f : Rq n k) :
    epsHom n k hk f =
      ∑ i : Fin n, ZMod.castHom (dvd_pow_self 2 (by omega)) (ZMod 2) (coeffEquiv n k hn f i) := by
  have hf := (coeffEquiv n k hn).symm_apply_apply f
  conv_lhs => rw [← hf, coeffEquiv_symm_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow, epsHom_root, one_pow, mul_one]
  change epsHom n k hk
      (AdjoinRoot.mk (Polynomial.X ^ n + 1 : Polynomial (ZMod (2 ^ k)))
        (Polynomial.C (coeffEquiv n k hn f i))) = _
  rw [epsHom_mk, Polynomial.eval_C]

/-- In `ZMod (2 ^ k)` (`1 ≤ k`), an element is divisible by `2` iff it reduces to `0` mod `2`. -/
private lemma zmod_two_pow_dvd_two_iff {k : ℕ} (hk : 1 ≤ k) (a : ZMod (2 ^ k)) :
    (∃ b : ZMod (2 ^ k), a = 2 * b) ↔
      ZMod.castHom (dvd_pow_self 2 (Nat.pos_iff_ne_zero.mp hk)) (ZMod 2) a = 0 := by
  have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  constructor
  · rintro ⟨b, rfl⟩
    rw [map_mul, map_ofNat]
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2, zero_mul]
  · intro ha
    have hmod : (a.val : ZMod 2) = 0 := by
      have hcast : ZMod.castHom (dvd_pow_self 2 (Nat.pos_iff_ne_zero.mp hk)) (ZMod 2)
          ((a.val : ℕ) : ZMod (2 ^ k)) = 0 := by
        simpa [ZMod.natCast_zmod_val] using ha
      simpa [map_natCast] using hcast
    have hdvd : 2 ∣ a.val := (ZMod.natCast_eq_zero_iff a.val 2).mp hmod
    obtain ⟨m, hm⟩ := hdvd
    refine ⟨(m : ZMod (2 ^ k)), ?_⟩
    have hval : ((a.val : ℕ) : ZMod (2 ^ k)) = a := ZMod.natCast_zmod_val a
    rw [← hval, hm, Nat.cast_mul, Nat.cast_ofNat]

/-- An element of `Rq n k` lies in the principal ideal `(2)` iff every coefficient is even. -/
theorem mem_span_two_iff_even_coeffs (n k : ℕ) (hn : 0 < n) (hk : 1 ≤ k) (f : Rq n k) :
    f ∈ Ideal.span {(2 : Rq n k)} ↔
      ∀ i : Fin n,
        ZMod.castHom (dvd_pow_self 2 (by omega)) (ZMod 2) (coeffEquiv n k hn f i) = 0 := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨g, rfl⟩ i
    rw [coeffEquiv_two_mul]
    exact (zmod_two_pow_dvd_two_iff hk _).mp ⟨coeffEquiv n k hn g i, rfl⟩
  · intro heven
    have hex : ∀ i : Fin n, ∃ b : ZMod (2 ^ k), coeffEquiv n k hn f i = 2 * b :=
      fun i => (zmod_two_pow_dvd_two_iff hk _).mpr (heven i)
    choose b hb using hex
    refine ⟨(coeffEquiv n k hn).symm b, ?_⟩
    apply (coeffEquiv n k hn).injective
    ext i
    rw [coeffEquiv_two_mul, LinearEquiv.apply_symm_apply, hb i]

/-- In `ℤ[X]`, `(X - 1) ^ (2 ^ r) - (X ^ (2 ^ r) + 1)` equals `2 * H` for an integer polynomial
`H` with `H.eval 1 = -1`. -/
private lemma exists_poly_X_sub_one_pow_sub_modulus (r : ℕ) :
    ∃ H : Polynomial ℤ,
      (Polynomial.X - 1 : Polynomial ℤ) ^ (2 ^ r) - (Polynomial.X ^ (2 ^ r) + 1) =
        Polynomial.C 2 * H ∧
      H.eval 1 = -1 := by
  set Q : Polynomial ℤ :=
    (Polynomial.X - 1 : Polynomial ℤ) ^ (2 ^ r) - (Polynomial.X ^ (2 ^ r) + 1) with hQ_def
  -- Reduce `Q` modulo `2`; Frobenius kills `(X - 1) ^ (2 ^ r) - (X ^ (2 ^ r) + 1)`.
  have hQ_mod2 : Q.map (Int.castRingHom (ZMod 2)) = 0 := by
    simp only [hQ_def, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add,
      Polynomial.map_one, Polynomial.map_X]
    rw [sub_pow_char_pow (R := (ZMod 2)[X]) (p := 2) (n := r), one_pow]
    have h2 : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2
    calc (Polynomial.X ^ (2 ^ r) - 1) - (Polynomial.X ^ (2 ^ r) + 1)
        = -(2 : (ZMod 2)[X]) := by ring
      _ = 0 := by rw [h2, neg_zero]
  -- Every coefficient of `Q` is even in `ℤ`, so divide each coefficient by `2`.
  have heven : ∀ i : ℕ, (2 : ℤ) ∣ Q.coeff i := by
    intro i
    have hi : ((Q.coeff i : ℤ) : ZMod 2) = 0 := by
      have := congrArg (fun p => p.coeff i) hQ_mod2
      simpa [Polynomial.coeff_map] using this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (Q.coeff i) 2).mp hi
  let H : Polynomial ℤ := ∑ i ∈ Q.support, Polynomial.monomial i (Q.coeff i / 2)
  have hQ_eq : Q = Polynomial.C 2 * H := by
    ext i
    rw [Polynomial.coeff_C_mul, show H.coeff i = ∑ j ∈ Q.support,
      (Polynomial.monomial j (Q.coeff j / 2)).coeff i from Polynomial.finsetSum_coeff _ _ _]
    by_cases hi : i ∈ Q.support
    · rw [Finset.sum_eq_single i]
      · simp [Int.mul_ediv_cancel' (heven i)]
      · intro j _ hj
        simp [Polynomial.coeff_monomial, hj]
      · intro h
        exact absurd hi h
    · have hzero : Q.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
      have hsum0 : ∑ j ∈ Q.support, (Polynomial.monomial j (Q.coeff j / 2)).coeff i = 0 :=
        Finset.sum_eq_zero fun j hj => by
          have hne : j ≠ i := fun h => hi (h ▸ hj)
          simp [Polynomial.coeff_monomial, hne]
      rw [hzero, hsum0, mul_zero]
  -- Evaluate `Q = 2 * H` at `1` to get `2 * H.eval 1 = -2`, hence `H.eval 1 = -1`.
  have hH_eval : H.eval 1 = -1 := by
    have hev := congrArg (Polynomial.eval 1) hQ_eq
    have hpow : (0 : ℤ) ^ (2 ^ r) = 0 := zero_pow (pow_ne_zero r (by decide))
    simp only [hQ_def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      sub_self, one_pow, hpow] at hev
    omega
  exact ⟨H, hQ_eq, hH_eval⟩

/-- In `Rq (2 ^ r) k` (`1 ≤ k`), `(x - 1) ^ (2 ^ r) = 2 * u` for some `u` with `epsHom u = 1`. -/
private lemma exists_X_sub_one_pow_eq_two_mul_odd (r k : ℕ) (hk : 1 ≤ k) :
    ∃ u : Rq (2 ^ r) k,
      epsHom (2 ^ r) k hk u = 1 ∧
      (AdjoinRoot.root (Polynomial.X ^ (2 ^ r) + 1 : Polynomial (ZMod (2 ^ k))) - 1) ^ (2 ^ r) =
        2 * u := by
  obtain ⟨H, hQ, hHeval⟩ := exists_poly_X_sub_one_pow_sub_modulus r
  let Hq : Polynomial (ZMod (2 ^ k)) := H.map (Int.castRingHom (ZMod (2 ^ k)))
  let u : Rq (2 ^ r) k :=
    AdjoinRoot.mk (Polynomial.X ^ (2 ^ r) + 1 : Polynomial (ZMod (2 ^ k))) Hq
  refine ⟨u, ?_, ?_⟩
  · rw [epsHom_mk]
    have heval : Hq.eval 1 = (-1 : ZMod (2 ^ k)) := by
      show (H.map (Int.castRingHom (ZMod (2 ^ k)))).eval 1 = -1
      rw [← map_one (Int.castRingHom (ZMod (2 ^ k))), Polynomial.eval_map_apply, hHeval]
      simp
    rw [heval, map_neg, map_one]
    decide
  · have hmap := congrArg
      (fun p => AdjoinRoot.mk (Polynomial.X ^ (2 ^ r) + 1 : Polynomial (ZMod (2 ^ k)))
        (p.map (Int.castRingHom (ZMod (2 ^ k))))) hQ
    have hmod0 :
        AdjoinRoot.mk (Polynomial.X ^ (2 ^ r) + 1 : Polynomial (ZMod (2 ^ k)))
          (Polynomial.X ^ (2 ^ r) + 1 : Polynomial (ZMod (2 ^ k))) = 0 :=
      AdjoinRoot.mk_self
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_one,
      Polynomial.map_X, Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom,
      Int.cast_ofNat, map_sub, map_pow, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at hmap
    rw [hmod0, sub_zero] at hmap
    simpa [u, map_ofNat] using hmap

/-- In `Rq (2 ^ r) k` (`1 ≤ r`, `1 ≤ k`), `2` lies in the principal ideal `(x - 1)`. -/
theorem two_mem_span_X_sub_one (r k : ℕ) (hr : 1 ≤ r) (hk : 1 ≤ k) :
    (2 : Rq (2 ^ r) k) ∈
      Ideal.span {AdjoinRoot.root (Polynomial.X ^ (2 ^ r) + 1 : Polynomial (ZMod (2 ^ k))) - 1} := by
  have _ := hk
  set π : Rq (2 ^ r) k :=
    AdjoinRoot.root (Polynomial.X ^ (2 ^ r) + 1 : Polynomial (ZMod (2 ^ k))) - 1
  obtain ⟨H, hQ, hHeval⟩ := exists_poly_X_sub_one_pow_sub_modulus r
  -- Factor `H - C (H.eval 1) = (X - 1) * K` in `ℤ[X]`.
  obtain ⟨K, hK⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (p := H) (a := (1 : ℤ))
  have hH_split : H = (Polynomial.X - 1) * K - 1 := by
    have : H - Polynomial.C (-1) = (Polynomial.X - 1) * K := by
      simpa [hHeval] using hK
    calc H = (H - Polynomial.C (-1)) + Polynomial.C (-1) := (sub_add_cancel _ _).symm
      _ = (Polynomial.X - 1) * K - 1 := by rw [this]; simp [sub_eq_add_neg]
  -- Map `(X - 1) ^ (2 ^ r) = 2 * ((X - 1) * K - 1)` to `Rq (2 ^ r) k` and solve for `2`.
  let φ : Polynomial ℤ →+* Rq (2 ^ r) k :=
    (AdjoinRoot.mk (Polynomial.X ^ (2 ^ r) + 1 : Polynomial (ZMod (2 ^ k)))).comp
      (Polynomial.mapRingHom (Int.castRingHom (ZMod (2 ^ k))))
  have hphi_mod : φ (Polynomial.X ^ (2 ^ r) + 1) = 0 := by
    change AdjoinRoot.mk (Polynomial.X ^ (2 ^ r) + 1 : Polynomial (ZMod (2 ^ k)))
      ((Polynomial.X ^ (2 ^ r) + 1 : Polynomial ℤ).map (Int.castRingHom (ZMod (2 ^ k)))) = 0
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
    exact AdjoinRoot.mk_self
  have hphi_eq : π ^ (2 ^ r) = 2 * (π * φ K - 1) := by
    have h1 := congrArg φ hQ
    rw [hH_split] at h1
    simp only [map_sub, map_pow, map_mul, map_one, hphi_mod, sub_zero, map_ofNat] at h1
    have hX : φ Polynomial.X =
        AdjoinRoot.root (Polynomial.X ^ (2 ^ r) + 1 : Polynomial (ZMod (2 ^ k))) := by
      simp [φ]
    simpa [π, hX] using h1
  have htwo_eq : (2 : Rq (2 ^ r) k) = π * (2 * φ K - π ^ (2 ^ r - 1)) := by
    have hpos : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
    have hpow : π * π ^ (2 ^ r - 1) = π ^ (2 ^ r) := by
      rw [← pow_succ', Nat.sub_add_cancel hpos]
    calc (2 : Rq (2 ^ r) k)
        = 2 * (π * φ K) - 2 * (π * φ K - 1) := by ring
      _ = 2 * (π * φ K) - π ^ (2 ^ r) := by rw [← hphi_eq]
      _ = π * (2 * φ K - π ^ (2 ^ r - 1)) := by rw [mul_sub, hpow]; ring
  have _ := hr
  exact Ideal.mem_span_singleton.mpr ⟨2 * φ K - π ^ (2 ^ r - 1), htwo_eq⟩

/-- The kernel of `epsHom` over `Rq (2 ^ r) k` (`1 ≤ r`, `1 ≤ k`) is the principal ideal
`(x - 1)`. -/
theorem ker_epsHom_eq_span_X_sub_one (r k : ℕ) (hr : 1 ≤ r) (hk : 1 ≤ k) :
    RingHom.ker (epsHom (2 ^ r) k hk) =
      Ideal.span {AdjoinRoot.root (Polynomial.X ^ (2 ^ r) + 1 : Polynomial (ZMod (2 ^ k))) - 1} := by
  set π : Rq (2 ^ r) k :=
    AdjoinRoot.root (Polynomial.X ^ (2 ^ r) + 1 : Polynomial (ZMod (2 ^ k))) - 1
  ext f
  constructor
  · intro hf
    rw [RingHom.mem_ker] at hf
    -- Lift `f` to a polynomial `p` and split `p = (X - 1) * q + C (p.eval 1)`.
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective f
    obtain ⟨q, hq⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (p := p) (a := (1 : ZMod (2 ^ k)))
    have hf_split :
        AdjoinRoot.mk (Polynomial.X ^ (2 ^ r) + 1 : Polynomial (ZMod (2 ^ k))) p =
          π * AdjoinRoot.mk (Polynomial.X ^ (2 ^ r) + 1 : Polynomial (ZMod (2 ^ k))) q +
            algebraMap (ZMod (2 ^ k)) (Rq (2 ^ r) k) (p.eval 1) := by
      have hp : p = (Polynomial.X - 1) * q + Polynomial.C (p.eval 1) := by
        have := eq_add_of_sub_eq hq
        simpa using this
      conv_lhs => rw [hp]
      simp [π, map_add, map_mul, map_sub, AdjoinRoot.mk_X, AdjoinRoot.mk_C]
    rw [epsHom_mk] at hf
    obtain ⟨b, hb⟩ := (zmod_two_pow_dvd_two_iff hk (p.eval 1)).mpr hf
    have hconst_mem : algebraMap (ZMod (2 ^ k)) (Rq (2 ^ r) k) (p.eval 1) ∈ Ideal.span {π} := by
      rw [hb, map_mul, map_ofNat]
      exact Ideal.mul_mem_right _ _ (two_mem_span_X_sub_one r k hr hk)
    rw [hf_split]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)) hconst_mem
  · intro hf
    rw [RingHom.mem_ker]
    have hle : Ideal.span {π} ≤ RingHom.ker (epsHom (2 ^ r) k hk) := by
      rw [Ideal.span_le, Set.singleton_subset_iff]
      show epsHom (2 ^ r) k hk π = 0
      simp [π, epsHom_root]
    exact hle hf

/-- The uniformizer `x - 1` in `Rq (2 ^ r) k` (`1 ≤ k`) is nilpotent, since
`(x - 1) ^ (2 ^ r * k) = 2 ^ k * u ^ k = 0`. -/
private lemma isNilpotent_piElem (r k : ℕ) (hk : 1 ≤ k) :
    IsNilpotent
      (AdjoinRoot.root (Polynomial.X ^ (2 ^ r) + 1 : Polynomial (ZMod (2 ^ k))) - 1) := by
  obtain ⟨u, _, hu⟩ := exists_X_sub_one_pow_eq_two_mul_odd r k hk
  refine ⟨2 ^ r * k, ?_⟩
  rw [pow_mul, hu, mul_pow]
  have htwo_pow : (2 : Rq (2 ^ r) k) ^ k = 0 := by
    rw [← map_ofNat (algebraMap (ZMod (2 ^ k)) (Rq (2 ^ r) k)) 2, ← map_pow]
    have h0 : (2 : ZMod (2 ^ k)) ^ k = 0 := by
      rw [show (2 : ZMod (2 ^ k)) ^ k = ((2 ^ k : ℕ) : ZMod (2 ^ k)) by push_cast; rfl]
      exact ZMod.natCast_self (2 ^ k)
    rw [h0, map_zero]
  rw [htwo_pow, zero_mul]

/-- **Unit characterization.** In `Rq (2 ^ r) k` (`1 ≤ r`, `1 ≤ k`), an element is a unit if and
only if its augmentation `epsHom` equals `1`. -/
theorem isUnit_iff_epsHom_eq_one (r k : ℕ) (hr : 1 ≤ r) (hk : 1 ≤ k) (f : Rq (2 ^ r) k) :
    IsUnit f ↔ epsHom (2 ^ r) k hk f = 1 := by
  constructor
  · intro hf
    have hu : IsUnit (epsHom (2 ^ r) k hk f) := hf.map (epsHom (2 ^ r) k hk)
    rcases zmod2_eq_zero_or_one (epsHom (2 ^ r) k hk f) with h0 | h1
    · rw [h0] at hu
      exact absurd hu not_isUnit_zero
    · exact h1
  · intro hf
    have hmem : 1 - f ∈ RingHom.ker (epsHom (2 ^ r) k hk) := by
      rw [RingHom.mem_ker, map_sub, map_one, hf, sub_self]
    rw [ker_epsHom_eq_span_X_sub_one r k hr hk, Ideal.mem_span_singleton] at hmem
    obtain ⟨g, hg⟩ := hmem
    have hnil : IsNilpotent (1 - f) := by
      rw [hg]
      exact (Commute.all _ g).isNilpotent_mul_right (isNilpotent_piElem r k hk)
    have : f = 1 - (1 - f) := by ring
    rw [this]
    exact hnil.isUnit_one_sub

/-- **Ramification identity.** In `Rq (2 ^ r) k` (`1 ≤ r`, `1 ≤ k`), `(x - 1) ^ (2 ^ r) = 2 * u`
for a unit `u`. -/
theorem X_sub_one_pow_eq_two_mul_unit (r k : ℕ) (hr : 1 ≤ r) (hk : 1 ≤ k) :
    ∃ u : Rq (2 ^ r) k, IsUnit u ∧
      (AdjoinRoot.root (Polynomial.X ^ (2 ^ r) + 1 : Polynomial (ZMod (2 ^ k))) - 1) ^ (2 ^ r) =
        2 * u := by
  obtain ⟨u, hueps, hu⟩ := exists_X_sub_one_pow_eq_two_mul_odd r k hk
  exact ⟨u, (isUnit_iff_epsHom_eq_one r k hr hk u).mpr hueps, hu⟩

/-- The ideal generated by the coordinates of a secret vector `s : Fin ℓ → Rq n k`. -/
noncomputable def secretIdeal (n k ℓ : ℕ) (s : Fin ℓ → Rq n k) : Ideal (Rq n k) :=
  Ideal.span (Set.range s)

/-- A secret vector is good if at least one coordinate lies outside the ideal `(2)`. -/
def isGoodSecret (n k ℓ : ℕ) (s : Fin ℓ → Rq n k) : Prop :=
  ∃ j : Fin ℓ, s j ∉ Ideal.span {(2 : Rq n k)}

/-- A secret vector is good iff some coordinate of some entry is odd (reduces to `1` mod `2`). -/
theorem isGoodSecret_iff_exists_odd_coeff (n k ℓ : ℕ) (hn : 0 < n) (hk : 1 ≤ k)
    (s : Fin ℓ → Rq n k) :
    isGoodSecret n k ℓ s ↔
      ∃ (j : Fin ℓ) (i : Fin n),
        ZMod.castHom (dvd_pow_self 2 (by omega)) (ZMod 2) (coeffEquiv n k hn (s j) i) = 1 := by
  simp only [isGoodSecret, mem_span_two_iff_even_coeffs n k hn hk, not_forall]
  refine exists_congr fun j => exists_congr fun i => ?_
  rcases zmod2_eq_zero_or_one
      (ZMod.castHom (dvd_pow_self 2 (by omega)) (ZMod 2) (coeffEquiv n k hn (s j) i)) with
    h0 | h1
  · simp [h0]
  · simp [h1]

/-- Any element of `Rq (2 ^ r) k` outside `(2)` generates an ideal containing `2`. -/
private lemma two_mem_span_of_not_mem_two (r k : ℕ) (hr : 1 ≤ r) (hk : 1 ≤ k)
    (x : Rq (2 ^ r) k) (hx : x ∉ Ideal.span {(2 : Rq (2 ^ r) k)}) :
    (2 : Rq (2 ^ r) k) ∈ Ideal.span {x} := by
  obtain ⟨u, hu, hpow_eq⟩ := X_sub_one_pow_eq_two_mul_unit r k hr hk
  set π : Rq (2 ^ r) k :=
    AdjoinRoot.root (Polynomial.X ^ (2 ^ r) + 1 : Polynomial (ZMod (2 ^ k))) - 1
  -- Step `m` upward from `0` to `2 ^ r`; `x` cannot be divisible by `π ^ (2 ^ r) = 2 * u`.
  have hstep : ∀ d : ℕ, ∀ m : ℕ, m + d = 2 ^ r → x ∈ Ideal.span {π ^ m} →
      (2 : Rq (2 ^ r) k) ∈ Ideal.span {x} := by
    intro d
    induction d with
    | zero =>
      intro m hm hx_mem
      have hm_eq : m = 2 ^ r := by omega
      subst hm_eq
      rw [Ideal.mem_span_singleton] at hx_mem
      obtain ⟨y, hy⟩ := hx_mem
      have : x ∈ Ideal.span {(2 : Rq (2 ^ r) k)} := by
        rw [Ideal.mem_span_singleton]
        exact ⟨u * y, by rw [hy, hpow_eq]; ring⟩
      exact absurd this hx
    | succ d ih =>
      intro m hm hx_mem
      rw [Ideal.mem_span_singleton] at hx_mem
      obtain ⟨y, hy⟩ := hx_mem
      rcases zmod2_eq_zero_or_one (epsHom (2 ^ r) k hk y) with h0 | h1
      · -- `y ∈ ker epsHom = (π)`, so advance the exponent from `m` to `m + 1`.
        have hy_mem : y ∈ Ideal.span {π} := by
          rw [← ker_epsHom_eq_span_X_sub_one r k hr hk]
          exact h0
        rw [Ideal.mem_span_singleton] at hy_mem
        obtain ⟨z, hz⟩ := hy_mem
        refine ih (m + 1) (by omega) ?_
        rw [Ideal.mem_span_singleton]
        exact ⟨z, by rw [hy, hz, pow_succ]; ring⟩
      · -- `y` is a unit, so `(2) = (π ^ (2 ^ r)) ≤ (π ^ m) = (x)`.
        have hyu : IsUnit y := (isUnit_iff_epsHom_eq_one r k hr hk y).mpr h1
        obtain ⟨uy, huy⟩ := hyu
        obtain ⟨uu, huu⟩ := hu
        rw [Ideal.mem_span_singleton]
        refine ⟨(uu⁻¹ : (Rq (2 ^ r) k)ˣ) * π ^ (d + 1) * (uy⁻¹ : (Rq (2 ^ r) k)ˣ), ?_⟩
        have hsplit : π ^ (2 ^ r) = π ^ m * π ^ (d + 1) := by
          rw [← pow_add, show m + (d + 1) = 2 ^ r by omega]
        calc (2 : Rq (2 ^ r) k)
            = (2 * (uu : Rq (2 ^ r) k)) * (uu⁻¹ : (Rq (2 ^ r) k)ˣ) := by
              rw [mul_assoc, Units.mul_inv, mul_one]
          _ = π ^ (2 ^ r) * (uu⁻¹ : (Rq (2 ^ r) k)ˣ) := by rw [huu, hpow_eq]
          _ = (π ^ m * (uy : Rq (2 ^ r) k)) *
                ((uu⁻¹ : (Rq (2 ^ r) k)ˣ) * π ^ (d + 1) * (uy⁻¹ : (Rq (2 ^ r) k)ˣ)) := by
              rw [hsplit]
              calc π ^ m * π ^ (d + 1) * (uu⁻¹ : (Rq (2 ^ r) k)ˣ)
                  = π ^ m * π ^ (d + 1) * (uu⁻¹ : (Rq (2 ^ r) k)ˣ) *
                      ((uy : Rq (2 ^ r) k) * (uy⁻¹ : (Rq (2 ^ r) k)ˣ)) := by
                    rw [Units.mul_inv, mul_one]
                _ = (π ^ m * (uy : Rq (2 ^ r) k)) *
                      ((uu⁻¹ : (Rq (2 ^ r) k)ˣ) * π ^ (d + 1) * (uy⁻¹ : (Rq (2 ^ r) k)ˣ)) := by
                    ring
          _ = x * ((uu⁻¹ : (Rq (2 ^ r) k)ˣ) * π ^ (d + 1) * (uy⁻¹ : (Rq (2 ^ r) k)ˣ)) := by
              rw [huy, hy]
  exact hstep (2 ^ r) 0 (by omega) (by simp)

/-- **Good-secret ideal containment.** Over `Rq (2 ^ r) k` (`1 ≤ r`, `1 ≤ k`), any good secret
vector generates an ideal containing `(2)`. -/
theorem two_mem_secretIdeal_of_isGoodSecret (r k ℓ : ℕ) (hr : 1 ≤ r) (hk : 1 ≤ k)
    (s : Fin ℓ → Rq (2 ^ r) k) (hgood : isGoodSecret (2 ^ r) k ℓ s) :
    Ideal.span {(2 : Rq (2 ^ r) k)} ≤ secretIdeal (2 ^ r) k ℓ s := by
  obtain ⟨j, hj⟩ := hgood
  rw [Ideal.span_le, Set.singleton_subset_iff]
  have htwo_in_j : (2 : Rq (2 ^ r) k) ∈ Ideal.span {s j} :=
    two_mem_span_of_not_mem_two r k hr hk (s j) hj
  have hle : Ideal.span {s j} ≤ secretIdeal (2 ^ r) k ℓ s :=
    Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_range_self j))
  exact hle htwo_in_j

end MLWR
