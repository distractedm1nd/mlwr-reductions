module

public import MLWR.SearchReduction
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Track B: MLWE-Reducible `Kopis-1280` Key-Recovery Capstones

Instantiates the pure-`ℚ` Search-MLWE to Search-MLWR reduction (`MLWR.SearchReduction`) at the
re-parameterized **Kopis-1280** parameter set (`n = 256, ℓ = 5, q = 2 ^ 16, p = 2 ^ 10, K = 64,
T = 2 ^ 6, μ = 4` / `CBD₂` secret, `CBD₁` MLWE source noise, `pkSize = 1632`, `ctSize = 1792`).

## Main definitions and results

- `cbd2`, `cbd2CoeffPMF_even_half`, `pBad_cbd2_eq` — centered binomial secret distribution `CBD₂`
  on `{-2, …, 2}` and exact bad-secret mass `(1 / 2) ^ (n * ℓ)` (`(1 / 2) ^ 1280` at `n = 256,
  ℓ = 5`).
- `rho6_cbd1_K64_eq` and `rho4_cbd1_K64_eq` — exact per-coordinate Rényi partition sums
  `rhoAlpha 64 1 6 cbd1 = 8557 / 7776` and `rhoAlpha 64 1 4 cbd1 = 901 / 864`.
- `rho6_cbd1_K64_pow_1280_le`, `rho6_cbd1_K64_pow_1536_le`, `rho4_cbd1_K64_pow_2560_le` — tight
  pure-`ℚ` power bounds (`≤ 2 ^ 177`, `≤ 2 ^ 213`, `≤ 2 ^ 155`).
- `kopis1280_pk_search_mlwr_capstone`, `kopis1280_ct_search_mlwr_capstone`,
  `kopis1280_pk_ct_search_mlwr_capstone` — concrete single-secret Key-Recovery capstones at
  uniform-regressor `R_q → R_p` (`K = 64`) sample budgets `m = 5` (single PK), `m = 6`
  (`ℓ + 1` sample-count proxy), and `m = 10` (`2ℓ` sample-count proxy, e.g., two diversified
  public keys sharing `s`).

## Scope note

These capstones certify single-secret **Search-MLWR** (secret-key recovery) from `CBD₁`-MLWE over
uniform `R_q^5` regressors (`CBD₂` in `η = μ/2` notation here is identical to `CBD_4` / `μ = 4`
in `xiphos-fv`). The `m = 5` and `m = 6` bounds clear 128-bit post-quantum Search-MLWR, whereas
`m = 10` clears 128-bit classically only (`134.5`b cl / `118.5`b q); a real Kopis ciphertext's
6th component `cm` uses compressed `b ∈ R_p^5`, `p → T` rounding, and the message, and PK/CT use
independent secrets `s, s'`. These single-secret bounds do **not** cover Xiphos's `M = 10^6`
diversified keys (`1.28 · 10^9` samples, where `ρ^N` is vacuous); multi-key key recovery at
`M = 10^6`, IND-CCA2, and Unlinkability in `xiphos-fv` remain grounded in Decision-MLWR.
-/

@[expose] public section

namespace MLWR

open scoped BigOperators

/-! ## `CBD₂` secret distribution and exact bad-secret mass -/

/-- Centered binomial distribution `CBD₂` on `{-2, …, 2}` with masses `C(4, i) / 16`. -/
def cbd2 : NoisePMF 2 where
  prob i := (Nat.choose 4 i.val : ℚ) / 16
  hnonneg i := by positivity
  hsum := by
    have hnat : ∑ i : Fin 5, Nat.choose 4 i.val = 16 := by decide
    change (∑ i : Fin 5, (Nat.choose 4 i.val : ℚ) / 16) = 1
    simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, hnat]
    norm_num
  hsym i := by
    have hch : Nat.choose 4 (Fin.rev i).val = Nat.choose 4 i.val := by
      rcases i with ⟨v, hv⟩
      have hsub : (Fin.rev ⟨v, hv⟩).val = 4 - v := by
        simp [Fin.val_rev]
      rw [hsub]
      exact Nat.choose_symm (by omega)
    rw [hch]

/-- `CBD₂` assigns probability `1 / 2` to even residues mod `2 ^ k` (`1 ≤ k`). -/
lemma cbd2CoeffPMF_even_half (k : ℕ) (hk : 1 ≤ k) :
    (∑ x : ZMod (2 ^ k),
      if ZMod.castHom (dvd_pow_self 2 (by omega)) (ZMod 2) x = 0
      then noiseCoeffPMF 2 k cbd2 x else 0) = 1 / 2 := by
  rw [noiseCoeffPMF_even_sum 2 k hk cbd2]
  have hnat :
      (∑ i : Fin (2 * 2 + 1), if (noiseToInt i : ZMod 2) = 0 then Nat.choose 4 i.val else 0) =
      8 := by decide
  have hrew :
      (∑ i : Fin (2 * 2 + 1), if (noiseToInt i : ZMod 2) = 0 then cbd2.prob i else 0) =
      ((∑ i : Fin (2 * 2 + 1),
        if (noiseToInt i : ZMod 2) = 0 then Nat.choose 4 i.val else 0 : ℕ) : ℚ) / 16 := by
    simp only [Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp [cbd2, div_eq_mul_inv]
  rw [hrew, hnat]
  norm_num

/-- Exact bad-secret mass for `CBD₂` secrets: `pBad = (1 / 2) ^ (n * ℓ)`. -/
theorem pBad_cbd2_eq (n k ℓ : ℕ) [NeZero n] (hk : 1 ≤ k) :
    pBad n k ℓ (prodSecretPMF n k ℓ (noiseCoeffPMF 2 k cbd2)
      (noiseCoeffPMF_nonneg 2 k cbd2) (noiseCoeffPMF_sum 2 k cbd2)) = (1 / 2 : ℚ) ^ (n * ℓ) :=
  pBad_eq_two_pow_neg_of_even_half n k ℓ hk (noiseCoeffPMF 2 k cbd2)
    (noiseCoeffPMF_nonneg 2 k cbd2) (noiseCoeffPMF_sum 2 k cbd2) (cbd2CoeffPMF_even_half k hk)

/-! ## Exact `K = 64` Rényi partition sums and tight power bounds -/

/-- Exact rational evaluation: `rhoAlpha 64 1 6 cbd1 = 8557 / 7776`. -/
theorem rho6_cbd1_K64_eq : rhoAlpha 64 1 6 cbd1 = 8557 / 7776 := by
  rw [rhoAlpha_cbd1_eq (by omega)]
  norm_num

/-- Exact rational evaluation: `rhoAlpha 64 1 4 cbd1 = 901 / 864`. -/
theorem rho4_cbd1_K64_eq : rhoAlpha 64 1 4 cbd1 = 901 / 864 := by
  rw [rhoAlpha_cbd1_eq (by omega)]
  norm_num

/-- Single-ring `256`-coordinate dyadic bound for `K = 64, α = 6`:
`(8557 / 7776) ^ 256 ≤ (12733 / 10000) * 2 ^ 35`. -/
private lemma rho6_cbd1_K64_pow_256_le :
    (8557 / 7776 : ℚ) ^ 256 ≤ (12733 / 10000 : ℚ) * 2 ^ 35 := by
  have h16 : (8557 / 7776 : ℚ) ^ 16 ≤ (11561 / 10000 : ℚ) * 2 ^ 2 := by norm_num
  have h32 : (8557 / 7776 : ℚ) ^ 32 ≤ (13366 / 10000 : ℚ) * 2 ^ 4 := by
    calc (8557 / 7776 : ℚ) ^ 32 = ((8557 / 7776 : ℚ) ^ 16) ^ 2 := by ring
      _ ≤ ((11561 / 10000 : ℚ) * 2 ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h16 2
      _ ≤ (13366 / 10000 : ℚ) * 2 ^ 4 := by norm_num
  have h64 : (8557 / 7776 : ℚ) ^ 64 ≤ (17865 / 10000 : ℚ) * 2 ^ 8 := by
    calc (8557 / 7776 : ℚ) ^ 64 = ((8557 / 7776 : ℚ) ^ 32) ^ 2 := by ring
      _ ≤ ((13366 / 10000 : ℚ) * 2 ^ 4) ^ 2 := pow_le_pow_left₀ (by positivity) h32 2
      _ ≤ (17865 / 10000 : ℚ) * 2 ^ 8 := by norm_num
  have h128 : (8557 / 7776 : ℚ) ^ 128 ≤ (15958 / 10000 : ℚ) * 2 ^ 17 := by
    calc (8557 / 7776 : ℚ) ^ 128 = ((8557 / 7776 : ℚ) ^ 64) ^ 2 := by ring
      _ ≤ ((17865 / 10000 : ℚ) * 2 ^ 8) ^ 2 := pow_le_pow_left₀ (by positivity) h64 2
      _ ≤ (15958 / 10000 : ℚ) * 2 ^ 17 := by norm_num
  calc (8557 / 7776 : ℚ) ^ 256 = ((8557 / 7776 : ℚ) ^ 128) ^ 2 := by ring
    _ ≤ ((15958 / 10000 : ℚ) * 2 ^ 17) ^ 2 := pow_le_pow_left₀ (by positivity) h128 2
    _ ≤ (12733 / 10000 : ℚ) * 2 ^ 35 := by norm_num

/-- Exact Kopis-1280 PK (`N = 1280`) power bound: `(rhoAlpha 64 1 6 cbd1) ^ 1280 ≤ 2 ^ 177`. -/
theorem rho6_cbd1_K64_pow_1280_le : (rhoAlpha 64 1 6 cbd1) ^ 1280 ≤ 2 ^ 177 := by
  rw [rho6_cbd1_K64_eq]
  have h5 : ((8557 / 7776 : ℚ) ^ 256) ^ 5 ≤ ((12733 / 10000 : ℚ) * 2 ^ 35) ^ 5 :=
    pow_le_pow_left₀ (by positivity) rho6_cbd1_K64_pow_256_le 5
  have hcoef : (12733 / 10000 : ℚ) ^ 5 ≤ 2 ^ 2 := by norm_num
  calc (8557 / 7776 : ℚ) ^ 1280 = ((8557 / 7776 : ℚ) ^ 256) ^ 5 := by rw [← pow_mul]
    _ ≤ ((12733 / 10000 : ℚ) * 2 ^ 35) ^ 5 := h5
    _ = (12733 / 10000 : ℚ) ^ 5 * 2 ^ 175 := by rw [mul_pow, ← pow_mul]
    _ ≤ 2 ^ 2 * 2 ^ 175 := mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ = 2 ^ 177 := by rw [← pow_add]

/-- Exact Kopis-1280 CT (`N = 1536`) power bound: `(rhoAlpha 64 1 6 cbd1) ^ 1536 ≤ 2 ^ 213`. -/
theorem rho6_cbd1_K64_pow_1536_le : (rhoAlpha 64 1 6 cbd1) ^ 1536 ≤ 2 ^ 213 := by
  rw [rho6_cbd1_K64_eq]
  have h6 : ((8557 / 7776 : ℚ) ^ 256) ^ 6 ≤ ((12733 / 10000 : ℚ) * 2 ^ 35) ^ 6 :=
    pow_le_pow_left₀ (by positivity) rho6_cbd1_K64_pow_256_le 6
  have hcoef : (12733 / 10000 : ℚ) ^ 6 ≤ 2 ^ 3 := by norm_num
  calc (8557 / 7776 : ℚ) ^ 1536 = ((8557 / 7776 : ℚ) ^ 256) ^ 6 := by rw [← pow_mul]
    _ ≤ ((12733 / 10000 : ℚ) * 2 ^ 35) ^ 6 := h6
    _ = (12733 / 10000 : ℚ) ^ 6 * 2 ^ 210 := by rw [mul_pow, ← pow_mul]
    _ ≤ 2 ^ 3 * 2 ^ 210 := mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ = 2 ^ 213 := by rw [← pow_add]

/-- Exact Kopis-1280 combined PK+CT (`N = 2560`) power bound:
`(rhoAlpha 64 1 4 cbd1) ^ 2560 ≤ 2 ^ 155`. -/
theorem rho4_cbd1_K64_pow_2560_le : (rhoAlpha 64 1 4 cbd1) ^ 2560 ≤ 2 ^ 155 := by
  rw [rho4_cbd1_K64_eq]
  have h16 : (901 / 864 : ℚ) ^ 16 ≤ 19561 / 10000 := by norm_num
  have h32 : (901 / 864 : ℚ) ^ 32 ≤ (19132 / 10000 : ℚ) * 2 ^ 1 := by
    calc (901 / 864 : ℚ) ^ 32 = ((901 / 864 : ℚ) ^ 16) ^ 2 := by ring
      _ ≤ (19561 / 10000 : ℚ) ^ 2 := pow_le_pow_left₀ (by positivity) h16 2
      _ ≤ (19132 / 10000 : ℚ) * 2 ^ 1 := by norm_num
  have h64 : (901 / 864 : ℚ) ^ 64 ≤ (18302 / 10000 : ℚ) * 2 ^ 3 := by
    calc (901 / 864 : ℚ) ^ 64 = ((901 / 864 : ℚ) ^ 32) ^ 2 := by ring
      _ ≤ ((19132 / 10000 : ℚ) * 2 ^ 1) ^ 2 := pow_le_pow_left₀ (by positivity) h32 2
      _ ≤ (18302 / 10000 : ℚ) * 2 ^ 3 := by norm_num
  have h128 : (901 / 864 : ℚ) ^ 128 ≤ (16749 / 10000 : ℚ) * 2 ^ 7 := by
    calc (901 / 864 : ℚ) ^ 128 = ((901 / 864 : ℚ) ^ 64) ^ 2 := by ring
      _ ≤ ((18302 / 10000 : ℚ) * 2 ^ 3) ^ 2 := pow_le_pow_left₀ (by positivity) h64 2
      _ ≤ (16749 / 10000 : ℚ) * 2 ^ 7 := by norm_num
  have h256 : (901 / 864 : ℚ) ^ 256 ≤ (14027 / 10000 : ℚ) * 2 ^ 15 := by
    calc (901 / 864 : ℚ) ^ 256 = ((901 / 864 : ℚ) ^ 128) ^ 2 := by ring
      _ ≤ ((16749 / 10000 : ℚ) * 2 ^ 7) ^ 2 := pow_le_pow_left₀ (by positivity) h128 2
      _ ≤ (14027 / 10000 : ℚ) * 2 ^ 15 := by norm_num
  have h512 : (901 / 864 : ℚ) ^ 512 ≤ 2 ^ 31 := by
    calc (901 / 864 : ℚ) ^ 512 = ((901 / 864 : ℚ) ^ 256) ^ 2 := by rw [← pow_mul]
      _ ≤ ((14027 / 10000 : ℚ) * 2 ^ 15) ^ 2 := pow_le_pow_left₀ (by positivity) h256 2
      _ = (14027 / 10000 : ℚ) ^ 2 * 2 ^ 30 := by rw [mul_pow, ← pow_mul]
      _ ≤ 2 * 2 ^ 30 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 2 ^ 31 := by ring
  calc (901 / 864 : ℚ) ^ 2560 = ((901 / 864 : ℚ) ^ 512) ^ 5 := by rw [← pow_mul]
    _ ≤ (2 ^ 31 : ℚ) ^ 5 := pow_le_pow_left₀ (by positivity) h512 5
    _ = 2 ^ 155 := by rw [← pow_mul]

/-! ## Concrete `Kopis-1280` Key-Recovery capstones -/

/-- **Kopis-1280 PK Search-MLWR capstone** (`n = 256, ℓ = 5, k = 16, κ = 6, m = 5, α = 6`,
`CBD₂` secret and `CBD₁` MLWE noise). Certifies `pBad = (1 / 2) ^ 1280`,
`rhoAlpha 64 1 6 cbd1 = 8557 / 7776`, and the pure-`ℚ` bound
`(max 0 (advMLWR - (1 / 2) ^ 1280)) ^ 6 ≤ 2 ^ 177 * advMLWE ^ 5` for every adversary `A` and
rounding shift `c` (floor `c = 0` or Kopis-1280 nearest `c = 32`). -/
theorem kopis1280_pk_search_mlwr_capstone (c : ZMod (2 ^ 16))
    (A : (Fin 5 → (Fin 5 → Rq 256 16) × (Fin 256 → ZMod (2 ^ 10))) → (Fin 5 → Rq 256 16)) :
    let ψ := prodSecretPMF 256 16 5 (noiseCoeffPMF 2 16 cbd2)
      (noiseCoeffPMF_nonneg 2 16 cbd2) (noiseCoeffPMF_sum 2 16 cbd2)
    pBad 256 16 5 ψ = (1 / 2 : ℚ) ^ 1280 ∧
    rhoAlpha 64 1 6 cbd1 = 8557 / 7776 ∧
    (max 0 (advMLWR 256 16 6 5 5 ψ c A - (1 / 2 : ℚ) ^ 1280)) ^ 6 ≤
      2 ^ 177 * (advMLWE 256 16 5 5 1 ψ cbd1 (roundAdv 256 16 6 5 5 c A)) ^ 5 := by
  intro ψ
  have hbad : pBad 256 16 5 ψ = (1 / 2 : ℚ) ^ 1280 := pBad_cbd2_eq 256 16 5 (by omega)
  refine ⟨hbad, rho6_cbd1_K64_eq, ?_⟩
  have hred := search_mlwe_to_mlwr_prob_le_of_two_mul_le (r := 8) (k := 16) (κ := 6)
    (ℓ := 5) (m := 5) (B := 1) (α := 6)
    (by omega) (by omega) (by omega) (by omega) ψ cbd1 c A
  change (max 0 (advMLWR 256 16 6 5 5 ψ c A - pBad 256 16 5 ψ)) ^ 6 ≤
    (rhoAlpha 64 1 6 cbd1) ^ 1280 *
      (advMLWE 256 16 5 5 1 ψ cbd1 (roundAdv 256 16 6 5 5 c A)) ^ 5 at hred
  rw [hbad] at hred
  refine le_trans hred ?_
  exact mul_le_mul_of_nonneg_right rho6_cbd1_K64_pow_1280_le
    (pow_nonneg (advMLWE_nonneg ψ cbd1 (roundAdv 256 16 6 5 5 c A)) 5)

/-- **Kopis-1280 `m = 6` (`ℓ + 1`) uniform-regressor Search-MLWR capstone** (`n = 256, ℓ = 5,
k = 16, κ = 6, m = 6, N = 1536, α = 6`, `CBD₂` secret and `CBD₁` MLWE noise; ciphertext
sample-count proxy). Certifies `pBad = (1 / 2) ^ 1280`, `rhoAlpha 64 1 6 cbd1 = 8557 / 7776`,
and `(max 0 (advMLWR - (1 / 2) ^ 1280)) ^ 6 ≤ 2 ^ 213 * advMLWE ^ 5`. -/
theorem kopis1280_ct_search_mlwr_capstone (c : ZMod (2 ^ 16))
    (A : (Fin 6 → (Fin 5 → Rq 256 16) × (Fin 256 → ZMod (2 ^ 10))) → (Fin 5 → Rq 256 16)) :
    let ψ := prodSecretPMF 256 16 5 (noiseCoeffPMF 2 16 cbd2)
      (noiseCoeffPMF_nonneg 2 16 cbd2) (noiseCoeffPMF_sum 2 16 cbd2)
    pBad 256 16 5 ψ = (1 / 2 : ℚ) ^ 1280 ∧
    rhoAlpha 64 1 6 cbd1 = 8557 / 7776 ∧
    (max 0 (advMLWR 256 16 6 5 6 ψ c A - (1 / 2 : ℚ) ^ 1280)) ^ 6 ≤
      2 ^ 213 * (advMLWE 256 16 5 6 1 ψ cbd1 (roundAdv 256 16 6 5 6 c A)) ^ 5 := by
  intro ψ
  have hbad : pBad 256 16 5 ψ = (1 / 2 : ℚ) ^ 1280 := pBad_cbd2_eq 256 16 5 (by omega)
  refine ⟨hbad, rho6_cbd1_K64_eq, ?_⟩
  have hred := search_mlwe_to_mlwr_prob_le_of_two_mul_le (r := 8) (k := 16) (κ := 6)
    (ℓ := 5) (m := 6) (B := 1) (α := 6)
    (by omega) (by omega) (by omega) (by omega) ψ cbd1 c A
  change (max 0 (advMLWR 256 16 6 5 6 ψ c A - pBad 256 16 5 ψ)) ^ 6 ≤
    (rhoAlpha 64 1 6 cbd1) ^ 1536 *
      (advMLWE 256 16 5 6 1 ψ cbd1 (roundAdv 256 16 6 5 6 c A)) ^ 5 at hred
  rw [hbad] at hred
  refine le_trans hred ?_
  exact mul_le_mul_of_nonneg_right rho6_cbd1_K64_pow_1536_le
    (pow_nonneg (advMLWE_nonneg ψ cbd1 (roundAdv 256 16 6 5 6 c A)) 5)

/-- **Kopis-1280 `m = 10` (`2ℓ`) uniform-regressor Search-MLWR capstone** (`n = 256, ℓ = 5,
k = 16, κ = 6, m = 10, N = 2560, α = 4`, `CBD₂` secret and `CBD₁` MLWE noise; models two
diversified keys sharing `s`, classical-only `≥ 128`-bit). Certifies `pBad = (1 / 2) ^ 1280`,
`rhoAlpha 64 1 4 cbd1 = 901 / 864`, and
`(max 0 (advMLWR - (1 / 2) ^ 1280)) ^ 4 ≤ 2 ^ 155 * advMLWE ^ 3`. -/
theorem kopis1280_pk_ct_search_mlwr_capstone (c : ZMod (2 ^ 16))
    (A : (Fin 10 → (Fin 5 → Rq 256 16) × (Fin 256 → ZMod (2 ^ 10))) → (Fin 5 → Rq 256 16)) :
    let ψ := prodSecretPMF 256 16 5 (noiseCoeffPMF 2 16 cbd2)
      (noiseCoeffPMF_nonneg 2 16 cbd2) (noiseCoeffPMF_sum 2 16 cbd2)
    pBad 256 16 5 ψ = (1 / 2 : ℚ) ^ 1280 ∧
    rhoAlpha 64 1 4 cbd1 = 901 / 864 ∧
    (max 0 (advMLWR 256 16 6 5 10 ψ c A - (1 / 2 : ℚ) ^ 1280)) ^ 4 ≤
      2 ^ 155 * (advMLWE 256 16 5 10 1 ψ cbd1 (roundAdv 256 16 6 5 10 c A)) ^ 3 := by
  intro ψ
  have hbad : pBad 256 16 5 ψ = (1 / 2 : ℚ) ^ 1280 := pBad_cbd2_eq 256 16 5 (by omega)
  refine ⟨hbad, rho4_cbd1_K64_eq, ?_⟩
  have hred := search_mlwe_to_mlwr_prob_le_of_two_mul_le (r := 8) (k := 16) (κ := 6)
    (ℓ := 5) (m := 10) (B := 1) (α := 4)
    (by omega) (by omega) (by omega) (by omega) ψ cbd1 c A
  change (max 0 (advMLWR 256 16 6 5 10 ψ c A - pBad 256 16 5 ψ)) ^ 4 ≤
    (rhoAlpha 64 1 4 cbd1) ^ 2560 *
      (advMLWE 256 16 5 10 1 ψ cbd1 (roundAdv 256 16 6 5 10 c A)) ^ 3 at hred
  rw [hbad] at hred
  refine le_trans hred ?_
  exact mul_le_mul_of_nonneg_right rho4_cbd1_K64_pow_2560_le
    (pow_nonneg (advMLWE_nonneg ψ cbd1 (roundAdv 256 16 6 5 10 c A)) 3)

end MLWR
