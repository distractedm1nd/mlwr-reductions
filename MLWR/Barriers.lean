module

public import MLWR.SearchReduction
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Single-Ring Rényi Barriers and Kronecker Tensorization

Pure-`ℚ` lower bounds showing the limits of per-ring acceptance filters and randomized rounding
kernels against a fixed finite 1D stay-matrix `W₁ : Fin K → Fin K → ℚ`, together with the bridge
instantiating `W₁` to `noiseStayMatrix K B χ` and `SearchReduction.rhoAlpha`.

## Main definitions and results

- `kroneckerMatrix`, `gridMean`, `stayMass`, `filterZAlpha` — the `n`-dimensional Kronecker
  stay-matrix, uniform grid mean, staying mass, and integer-order Rényi-`α` partition sum.
- `single_ring_filter_renyi_lower_bound` — floor-rounding single-ring barrier for bounded
  filters `g ≤ 1`.
- `kernelAccept`, `kernelAcceptMean`, `completeKernel`, `kernelStayMassShift`,
  `kernelZAlphaShift`, `kernelStayMass`, `kernelZAlpha` — sub-stochastic rounding kernels and
  their explicit computable stochastic completion.
- `single_ring_kernel_renyi_lower_bound_shift` and `single_ring_kernel_renyi_lower_bound` —
  loophole-free generalized single-ring lower bound via stochastic-kernel completion.
- `kronecker_tensorization_floor` — Kronecker tensorization floor lowering any joint `n`-D
  mean-`1` filter to the `n`-th power of a 1D floor `Zstar`.
- `bin05_randomized_rounding_beats_floor_capstone` — concrete `K = 8, α = 2` witness on
  `Bin(0.5)` where zero-rejection randomized boundary rounding achieves `13 / 12 < 9 / 8`.
- `noiseStayMatrix`, `filterZAlpha_noiseStayMatrix_one_eq_rhoAlpha_pow`,
  `single_ring_filter_rhoAlpha_lower_bound`, `kronecker_tensorization_floor_bin05_K8` — bridge
  instantiating `filterZAlpha` at `SearchReduction.rhoAlpha` and certifying a concrete
  Kronecker floor on `W_bin05_K8`.

## Modeling note

Shift-equivariant kernels depending only on `b mod K` over `ZMod (K * p)` distinguish residue
collisions that arise with different bin wraps whenever `diam(supp(χ)) < K` (at most one
`e ∈ supp(χ)` maps `r` to `b` mod `K`; for `Bin(0.5)` at `K = 8`, residue `0` arises from
`r = 0, e = 0` with wrap `0` and from `r = 7, e = 1` with wrap `+1`). `kernelStayMassShift` and
`kernelZAlphaShift` therefore take `yStar : (Fin n → Fin K) → (Fin n → Fin K) → Y`, while
`kernelStayMass` and `kernelZAlpha` specialize `yStar` to depend only on `b`.
-/

@[expose] public section

namespace MLWR

/-! ## Finite Kronecker stay-matrix and filter partition sums -/

/-- The `n`-dimensional Kronecker product of a 1D stay-matrix `W₁` on `Fin K`: at input
residue vector `r` and noisy residue vector `b`, it evaluates to `∏ i, W₁ (r i) (b i)`. -/
def kroneckerMatrix {K n : ℕ} (W₁ : Fin K → Fin K → ℚ) (r b : Fin n → Fin K) : ℚ :=
  ∏ i : Fin n, W₁ (r i) (b i)

/-- Uniform average of a rational-valued function over `Fin n → Fin K`. -/
def gridMean {K n : ℕ} (g : (Fin n → Fin K) → ℚ) : ℚ :=
  (∑ b : Fin n → Fin K, g b) / ((K : ℚ) ^ n)

/-- Staying mass at residue vector `r` under acceptance filter `g`: the
`kroneckerMatrix`-weighted sum `∑ b, kroneckerMatrix W₁ r b * g b`. -/
def stayMass {K n : ℕ} (W₁ : Fin K → Fin K → ℚ) (g : (Fin n → Fin K) → ℚ)
    (r : Fin n → Fin K) : ℚ :=
  ∑ b : Fin n → Fin K, kroneckerMatrix W₁ r b * g b

/-- Integer-order Rényi-`α` partition sum (for `α ≥ 2`) of an acceptance filter `g`: the
uniform average over `r : Fin n → Fin K` of `(gridMean g / stayMass W₁ g r) ^ (α - 1)`. -/
def filterZAlpha {K n : ℕ} (W₁ : Fin K → Fin K → ℚ) (α : ℕ)
    (g : (Fin n → Fin K) → ℚ) : ℚ :=
  (∑ r : Fin n → Fin K, (gridMean g / stayMass W₁ g r) ^ (α - 1)) / ((K : ℚ) ^ n)

/-- Nonnegativity of `W₁` lifts to every entry of `kroneckerMatrix W₁`. -/
theorem kroneckerMatrix_nonneg {K n : ℕ} {W₁ : Fin K → Fin K → ℚ}
    (hW : ∀ r b, 0 ≤ W₁ r b) (r b : Fin n → Fin K) :
    0 ≤ kroneckerMatrix W₁ r b :=
  Finset.prod_nonneg fun i _ => hW (r i) (b i)

/-- Adding one coordinate splits `kroneckerMatrix W₁` into its head factor times the tail
`n`-dimensional product. -/
theorem kroneckerMatrix_cons {K n : ℕ} (W₁ : Fin K → Fin K → ℚ)
    (r₀ b₀ : Fin K) (r' b' : Fin n → Fin K) :
    kroneckerMatrix W₁ (Fin.cons r₀ r') (Fin.cons b₀ b') =
      W₁ r₀ b₀ * kroneckerMatrix W₁ r' b' := by
  unfold kroneckerMatrix
  rw [Fin.prod_univ_succ]
  simp

/-- The constant-`1` filter has `gridMean` equal to `1` whenever `(K : ℚ) ^ n ≠ 0`. -/
theorem gridMean_const_one {K n : ℕ} (hKn : ((K : ℚ) ^ n) ≠ 0) :
    gridMean (K := K) (n := n) (fun _ => 1) = 1 := by
  unfold gridMean
  simp [hKn]

/-- Pointwise dominance `g ≤ h` implies `stayMass W₁ g r ≤ stayMass W₁ h r` for nonnegative
`W₁`. -/
theorem stayMass_mono {K n : ℕ} {W₁ : Fin K → Fin K → ℚ}
    (hW : ∀ r b, 0 ≤ W₁ r b) {g h : (Fin n → Fin K) → ℚ}
    (hgh : ∀ b, g b ≤ h b) (r : Fin n → Fin K) :
    stayMass W₁ g r ≤ stayMass W₁ h r :=
  Finset.sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left (hgh b) (kroneckerMatrix_nonneg hW r b)

/-- **Floor-rounding single-ring barrier.** For any acceptance filter `g ≤ 1` with positive
mean and positive staying mass everywhere, filtering cannot improve `filterZAlpha` beyond the
factor `(gridMean g) ^ (α - 1)`. -/
theorem single_ring_filter_renyi_lower_bound {K n : ℕ} (W₁ : Fin K → Fin K → ℚ)
    (hW : ∀ r b, 0 ≤ W₁ r b) (α : ℕ)
    (g : (Fin n → Fin K) → ℚ)
    (hg_le_one : ∀ b, g b ≤ 1)
    (hmean : 0 < gridMean g)
    (hpos : ∀ r, 0 < stayMass W₁ g r) :
    (gridMean g) ^ (α - 1) * filterZAlpha W₁ α (fun _ : Fin n → Fin K => 1) ≤
      filterZAlpha W₁ α g := by
  -- Positive mean rules out a zero denominator `(K : ℚ) ^ n`.
  have hKn_ne : ((K : ℚ) ^ n) ≠ 0 := by
    intro h0
    simp [gridMean, h0] at hmean
  have hKn_nonneg : (0 : ℚ) ≤ (K : ℚ) ^ n := by positivity
  have hmean_one : gridMean (K := K) (n := n) (fun _ => 1) = 1 :=
    gridMean_const_one hKn_ne
  unfold filterZAlpha
  rw [hmean_one, mul_div_assoc', Finset.mul_sum]
  refine div_le_div_of_nonneg_right ?_ hKn_nonneg
  refine Finset.sum_le_sum fun r _ => ?_
  -- Filtering only reduces staying mass, which increases the inverse staying mass.
  have hle : stayMass W₁ g r ≤ stayMass W₁ (fun _ => 1) r :=
    stayMass_mono hW hg_le_one r
  have hinv_le : (stayMass W₁ (fun _ => 1) r)⁻¹ ≤ (stayMass W₁ g r)⁻¹ :=
    inv_anti₀ (hpos r) hle
  have hinv_nonneg : 0 ≤ (stayMass W₁ (fun _ => 1) r)⁻¹ :=
    inv_nonneg.mpr (le_trans (le_of_lt (hpos r)) hle)
  have hpow_le :
      (1 / stayMass W₁ (fun _ => 1) r) ^ (α - 1) ≤ (1 / stayMass W₁ g r) ^ (α - 1) := by
    simpa [one_div] using pow_le_pow_left₀ hinv_nonneg hinv_le (α - 1)
  have hscaled := mul_le_mul_of_nonneg_left hpow_le (pow_nonneg (le_of_lt hmean) (α - 1))
  simpa [div_eq_mul_inv, mul_pow] using hscaled

/-! ## Sub-stochastic rounding kernels and stochastic completion -/

/-- Acceptance probability of a sub-stochastic kernel `T` at input residue vector `b`. -/
def kernelAccept {K n : ℕ} {Y : Type*} [Fintype Y]
    (T : (Fin n → Fin K) → Y → ℚ) (b : Fin n → Fin K) : ℚ :=
  ∑ y : Y, T b y

/-- Mean acceptance rate of a sub-stochastic kernel `T` over uniform `b : Fin n → Fin K`. -/
def kernelAcceptMean {K n : ℕ} {Y : Type*} [Fintype Y]
    (T : (Fin n → Fin K) → Y → ℚ) : ℚ :=
  gridMean (kernelAccept T)

/-- Explicit computable stochastic completion of a sub-stochastic kernel `T`: all rejected
mass `1 - ∑ y', T b y'` is routed to the fallback output `yFloor b`. -/
def completeKernel {K n : ℕ} {Y : Type*} [Fintype Y] [DecidableEq Y]
    (T : (Fin n → Fin K) → Y → ℚ) (yFloor : (Fin n → Fin K) → Y)
    (b : Fin n → Fin K) (y : Y) : ℚ :=
  T b y + (1 - ∑ y' : Y, T b y') * (if y = yFloor b then 1 else 0)

/-- Every entry of `completeKernel T yFloor` is nonnegative when `T` is sub-stochastic. -/
theorem completeKernel_nonneg {K n : ℕ} {Y : Type*} [Fintype Y] [DecidableEq Y]
    (T : (Fin n → Fin K) → Y → ℚ) (yFloor : (Fin n → Fin K) → Y)
    (hT_nonneg : ∀ b y, 0 ≤ T b y) (hT_le_one : ∀ b, ∑ y : Y, T b y ≤ 1)
    (b : Fin n → Fin K) (y : Y) :
    0 ≤ completeKernel T yFloor b y := by
  unfold completeKernel
  have hrem : 0 ≤ 1 - ∑ y' : Y, T b y' := sub_nonneg.mpr (hT_le_one b)
  have hind : (0 : ℚ) ≤ if y = yFloor b then 1 else 0 := by split_ifs <;> norm_num
  linarith [hT_nonneg b y, mul_nonneg hrem hind]

/-- Every row of `completeKernel T yFloor` sums to `1`. -/
theorem completeKernel_sum_eq_one {K n : ℕ} {Y : Type*} [Fintype Y] [DecidableEq Y]
    (T : (Fin n → Fin K) → Y → ℚ) (yFloor : (Fin n → Fin K) → Y)
    (b : Fin n → Fin K) :
    ∑ y : Y, completeKernel T yFloor b y = 1 := by
  unfold completeKernel
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp

/-- `completeKernel T yFloor` has mean acceptance rate `1` whenever `(K : ℚ) ^ n ≠ 0`. -/
theorem completeKernel_acceptMean_eq_one {K n : ℕ} {Y : Type*} [Fintype Y] [DecidableEq Y]
    (T : (Fin n → Fin K) → Y → ℚ) (yFloor : (Fin n → Fin K) → Y)
    (hKn : ((K : ℚ) ^ n) ≠ 0) :
    kernelAcceptMean (completeKernel T yFloor) = 1 := by
  unfold kernelAcceptMean kernelAccept
  simp_rw [completeKernel_sum_eq_one]
  exact gridMean_const_one hKn

/-- Pointwise dominance `T b y ≤ completeKernel T yFloor b y` for any sub-stochastic `T`. -/
theorem le_completeKernel {K n : ℕ} {Y : Type*} [Fintype Y] [DecidableEq Y]
    (T : (Fin n → Fin K) → Y → ℚ) (yFloor : (Fin n → Fin K) → Y)
    (hT_le_one : ∀ b, ∑ y : Y, T b y ≤ 1)
    (b : Fin n → Fin K) (y : Y) :
    T b y ≤ completeKernel T yFloor b y := by
  unfold completeKernel
  have hrem : 0 ≤ 1 - ∑ y' : Y, T b y' := sub_nonneg.mpr (hT_le_one b)
  have hind : (0 : ℚ) ≤ if y = yFloor b then 1 else 0 := by split_ifs <;> norm_num
  linarith [mul_nonneg hrem hind]

/-- Staying mass at residue vector `r` for kernel `T` and target map `yStar r b`, which may
depend on both `r` and `b` to capture modular wrap-around shifts (see the module note). -/
def kernelStayMassShift {K n : ℕ} {Y : Type*} (W₁ : Fin K → Fin K → ℚ)
    (T : (Fin n → Fin K) → Y → ℚ)
    (yStar : (Fin n → Fin K) → (Fin n → Fin K) → Y)
    (r : Fin n → Fin K) : ℚ :=
  ∑ b : Fin n → Fin K, kroneckerMatrix W₁ r b * T b (yStar r b)

/-- Integer-order Rényi-`α` partition sum for kernel `T` and wrap-aware target map `yStar`. -/
def kernelZAlphaShift {K n : ℕ} {Y : Type*} [Fintype Y]
    (W₁ : Fin K → Fin K → ℚ) (α : ℕ)
    (T : (Fin n → Fin K) → Y → ℚ)
    (yStar : (Fin n → Fin K) → (Fin n → Fin K) → Y) : ℚ :=
  (∑ r : Fin n → Fin K,
    (kernelAcceptMean T / kernelStayMassShift W₁ T yStar r) ^ (α - 1)) / ((K : ℚ) ^ n)

/-- Staying mass at residue vector `r` for kernel `T` and target map `yStar b` depending only
on `b`. -/
def kernelStayMass {K n : ℕ} {Y : Type*} (W₁ : Fin K → Fin K → ℚ)
    (T : (Fin n → Fin K) → Y → ℚ) (yStar : (Fin n → Fin K) → Y)
    (r : Fin n → Fin K) : ℚ :=
  kernelStayMassShift W₁ T (fun _ b => yStar b) r

/-- Integer-order Rényi-`α` partition sum for kernel `T` and target map `yStar b` depending
only on `b`. -/
def kernelZAlpha {K n : ℕ} {Y : Type*} [Fintype Y]
    (W₁ : Fin K → Fin K → ℚ) (α : ℕ)
    (T : (Fin n → Fin K) → Y → ℚ) (yStar : (Fin n → Fin K) → Y) : ℚ :=
  kernelZAlphaShift W₁ α T (fun _ b => yStar b)

/-- **Generalized single-ring lower bound (wrap-aware).** For any sub-stochastic kernel `T`
with positive mean acceptance rate `c` and positive staying mass everywhere, routing all
rejected mass to `yFloor` produces a full stochastic kernel `completeKernel T yFloor` satisfying
`c ^ (α - 1) * kernelZAlphaShift W₁ α (completeKernel T yFloor) yStar ≤
kernelZAlphaShift W₁ α T yStar`. -/
theorem single_ring_kernel_renyi_lower_bound_shift {K n : ℕ} {Y : Type*}
    [Fintype Y] [DecidableEq Y]
    (W₁ : Fin K → Fin K → ℚ) (hW : ∀ r b, 0 ≤ W₁ r b)
    (α : ℕ)
    (yStar : (Fin n → Fin K) → (Fin n → Fin K) → Y)
    (yFloor : (Fin n → Fin K) → Y)
    (T : (Fin n → Fin K) → Y → ℚ)
    (hT_le_one : ∀ b, ∑ y : Y, T b y ≤ 1)
    (hmean : 0 < kernelAcceptMean T)
    (hpos : ∀ r, 0 < kernelStayMassShift W₁ T yStar r) :
    (kernelAcceptMean T) ^ (α - 1) *
        kernelZAlphaShift W₁ α (completeKernel T yFloor) yStar ≤
      kernelZAlphaShift W₁ α T yStar := by
  have hKn_ne : ((K : ℚ) ^ n) ≠ 0 := by
    intro h0
    simp [kernelAcceptMean, gridMean, h0] at hmean
  have hKn_nonneg : (0 : ℚ) ≤ (K : ℚ) ^ n := by positivity
  have hmean_comp : kernelAcceptMean (completeKernel T yFloor) = 1 :=
    completeKernel_acceptMean_eq_one T yFloor hKn_ne
  unfold kernelZAlphaShift
  rw [hmean_comp, mul_div_assoc', Finset.mul_sum]
  refine div_le_div_of_nonneg_right ?_ hKn_nonneg
  refine Finset.sum_le_sum fun r _ => ?_
  -- Completing `T` only increases staying mass, lowering its inverse power.
  have hle :
      kernelStayMassShift W₁ T yStar r ≤
        kernelStayMassShift W₁ (completeKernel T yFloor) yStar r :=
    Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left
        (le_completeKernel T yFloor hT_le_one b (yStar r b))
        (kroneckerMatrix_nonneg hW r b)
  have hinv_le :
      (kernelStayMassShift W₁ (completeKernel T yFloor) yStar r)⁻¹ ≤
        (kernelStayMassShift W₁ T yStar r)⁻¹ :=
    inv_anti₀ (hpos r) hle
  have hinv_nonneg :
      0 ≤ (kernelStayMassShift W₁ (completeKernel T yFloor) yStar r)⁻¹ :=
    inv_nonneg.mpr (le_trans (le_of_lt (hpos r)) hle)
  have hpow_le :
      (1 / kernelStayMassShift W₁ (completeKernel T yFloor) yStar r) ^ (α - 1) ≤
        (1 / kernelStayMassShift W₁ T yStar r) ^ (α - 1) := by
    simpa [one_div] using pow_le_pow_left₀ hinv_nonneg hinv_le (α - 1)
  have hscaled := mul_le_mul_of_nonneg_left hpow_le (pow_nonneg (le_of_lt hmean) (α - 1))
  simpa [div_eq_mul_inv, mul_pow] using hscaled

/-- Specialization of `single_ring_kernel_renyi_lower_bound_shift` to a target map
`yStar : (Fin n → Fin K) → Y` depending only on `b`. -/
theorem single_ring_kernel_renyi_lower_bound {K n : ℕ} {Y : Type*}
    [Fintype Y] [DecidableEq Y]
    (W₁ : Fin K → Fin K → ℚ) (hW : ∀ r b, 0 ≤ W₁ r b)
    (α : ℕ)
    (yStar yFloor : (Fin n → Fin K) → Y)
    (T : (Fin n → Fin K) → Y → ℚ)
    (hT_le_one : ∀ b, ∑ y : Y, T b y ≤ 1)
    (hmean : 0 < kernelAcceptMean T)
    (hpos : ∀ r, 0 < kernelStayMass W₁ T yStar r) :
    (kernelAcceptMean T) ^ (α - 1) *
        kernelZAlpha W₁ α (completeKernel T yFloor) yStar ≤
      kernelZAlpha W₁ α T yStar :=
  single_ring_kernel_renyi_lower_bound_shift W₁ hW α (fun _ b => yStar b) yFloor T
    hT_le_one hmean hpos

/-! ## Kronecker tensorization floor -/

/-- Reindex a sum over `Fin (n + 1) → α` into a nested sum over the head coordinate and tail
vector. -/
private theorem sum_fin_succ_eq {α : Type*} [Fintype α] {n : ℕ}
    (f : (Fin (n + 1) → α) → ℚ) :
    ∑ v : Fin (n + 1) → α, f v =
      ∑ v₀ : α, ∑ v' : Fin n → α, f (Fin.cons v₀ v') := by
  have heq : ∑ v : Fin (n + 1) → α, f v =
      ∑ p : α × (Fin n → α), f (Fin.cons p.1 p.2) := by
    refine (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => α))
      (fun p => f (Fin.cons p.1 p.2)) f ?_).symm
    intro p
    rfl
  rw [heq, Fintype.sum_prod_type]

/-- **Kronecker tensorization floor.** If every nonnegative 1D filter `g₁` of sum `K` with
positive staying mass satisfies `Zstar ≤ (∑ r, (∑ b, W₁ r b * g₁ b)⁻¹ ^ (α - 1)) / K`, then
every nonnegative `n`-D joint filter `G` of sum `K ^ n` with positive staying mass satisfies
`Zstar ^ n ≤ filterZAlpha W₁ α G`. -/
theorem kronecker_tensorization_floor {K : ℕ} (hK : 0 < K)
    (W₁ : Fin K → Fin K → ℚ) (hW : ∀ r b, 0 ≤ W₁ r b)
    (α : ℕ) (Zstar : ℚ) (hZstar : 0 ≤ Zstar)
    (h1d : ∀ g₁ : Fin K → ℚ, (∀ b, 0 ≤ g₁ b) → (∑ b, g₁ b) = (K : ℚ) →
      (∀ r, 0 < ∑ b, W₁ r b * g₁ b) →
      Zstar ≤ (∑ r : Fin K, (∑ b : Fin K, W₁ r b * g₁ b)⁻¹ ^ (α - 1)) / (K : ℚ))
    (n : ℕ) (G : (Fin n → Fin K) → ℚ)
    (hG_nonneg : ∀ b, 0 ≤ G b)
    (hG_sum : ∑ b, G b = (K : ℚ) ^ n)
    (hG_pos : ∀ r, 0 < stayMass W₁ G r) :
    Zstar ^ n ≤ filterZAlpha W₁ α G := by
  have hK_pos : (0 : ℚ) < K := Nat.cast_pos.mpr hK
  have hK_ne : (K : ℚ) ≠ 0 := ne_of_gt hK_pos
  induction n with
  | zero =>
    have hmean : gridMean G = 1 := by
      unfold gridMean
      rw [hG_sum]
      simp
    have hstay : ∀ r : Fin 0 → Fin K, stayMass W₁ G r = 1 := by
      intro r
      unfold stayMass kroneckerMatrix
      simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
      simpa using hG_sum
    unfold filterZAlpha
    simp [hmean, hstay]
  | succ n ih =>
    have hKn_pos : (0 : ℚ) < (K : ℚ) ^ n := pow_pos hK_pos n
    have hKn_ne : ((K : ℚ) ^ n) ≠ 0 := ne_of_gt hKn_pos
    have hKsucc_ne : ((K : ℚ) ^ (n + 1)) ≠ 0 := pow_ne_zero (n + 1) hK_ne
    -- Split `G` into the first-coordinate marginal `g₀` and its 1D staying mass `m₀`.
    let g₀ : Fin K → ℚ := fun b₀ => (∑ b' : Fin n → Fin K, G (Fin.cons b₀ b')) / ((K : ℚ) ^ n)
    have hg₀_nonneg : ∀ b₀, 0 ≤ g₀ b₀ := fun b₀ =>
      div_nonneg (Finset.sum_nonneg fun b' _ => hG_nonneg (Fin.cons b₀ b')) (le_of_lt hKn_pos)
    have hg₀_sum : ∑ b₀ : Fin K, g₀ b₀ = (K : ℚ) := by
      change ∑ b₀ : Fin K, (∑ b' : Fin n → Fin K, G (Fin.cons b₀ b')) / ((K : ℚ) ^ n) = (K : ℚ)
      rw [← Finset.sum_div, ← sum_fin_succ_eq G, hG_sum, pow_succ]
      field_simp [hKn_ne]
    let m₀ : Fin K → ℚ := fun r₀ => ∑ b₀ : Fin K, W₁ r₀ b₀ * g₀ b₀
    -- Factor `stayMass W₁ G (Fin.cons r₀ r')` as `m₀ r₀` times the slice staying mass.
    have hstay_split : ∀ (r₀ : Fin K) (r' : Fin n → Fin K),
        stayMass W₁ G (Fin.cons r₀ r') =
          ∑ b' : Fin n → Fin K,
            kroneckerMatrix W₁ r' b' * (∑ b₀ : Fin K, W₁ r₀ b₀ * G (Fin.cons b₀ b')) := by
      intro r₀ r'
      unfold stayMass
      rw [sum_fin_succ_eq]
      simp_rw [kroneckerMatrix_cons, mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b₀ _ => ?_
      ring
    -- Every `m₀ r₀` is positive because `stayMass W₁ G (Fin.cons r₀ r')` is positive.
    have hm₀_pos : ∀ r₀ : Fin K, 0 < m₀ r₀ := by
      intro r₀
      let r'₀ : Fin n → Fin K := fun _ => ⟨0, hK⟩
      have hpos_r := hG_pos (Fin.cons r₀ r'₀)
      rw [hstay_split r₀ r'₀] at hpos_r
      have hterm : ∃ b' ∈ Finset.univ,
          0 < kroneckerMatrix W₁ r'₀ b' * (∑ b₀ : Fin K, W₁ r₀ b₀ * G (Fin.cons b₀ b')) := by
        by_contra h
        push Not at h
        have hle : ∑ b' : Fin n → Fin K,
            kroneckerMatrix W₁ r'₀ b' * (∑ b₀ : Fin K, W₁ r₀ b₀ * G (Fin.cons b₀ b')) ≤ 0 :=
          Finset.sum_nonpos h
        linarith
      rcases hterm with ⟨b', _, hb'⟩
      have hsum_pos : 0 < ∑ b₀ : Fin K, W₁ r₀ b₀ * G (Fin.cons b₀ b') := by
        by_contra h
        push Not at h
        have hle := mul_nonpos_of_nonneg_of_nonpos (kroneckerMatrix_nonneg hW r'₀ b') h
        linarith
      have hterm₀ : ∃ b₀ ∈ Finset.univ, 0 < W₁ r₀ b₀ * G (Fin.cons b₀ b') := by
        by_contra h
        push Not at h
        linarith [Finset.sum_nonpos h]
      rcases hterm₀ with ⟨b₀, _, hb₀⟩
      have hWb₀_pos : 0 < W₁ r₀ b₀ := by
        by_contra h
        push Not at h
        have : W₁ r₀ b₀ = 0 := le_antisymm h (hW r₀ b₀)
        simp [this] at hb₀
      have hGb₀_pos : 0 < G (Fin.cons b₀ b') := by
        by_contra h
        push Not at h
        have : G (Fin.cons b₀ b') = 0 := le_antisymm h (hG_nonneg (Fin.cons b₀ b'))
        simp [this] at hb₀
      have hslice_pos : 0 < ∑ c' : Fin n → Fin K, G (Fin.cons b₀ c') :=
        lt_of_lt_of_le hGb₀_pos
          (Finset.single_le_sum (fun c' _ => hG_nonneg (Fin.cons b₀ c')) (Finset.mem_univ b'))
      have hg₀_pos : 0 < g₀ b₀ := div_pos hslice_pos hKn_pos
      exact lt_of_lt_of_le (mul_pos hWb₀_pos hg₀_pos)
        (Finset.single_le_sum (fun c₀ _ => mul_nonneg (hW r₀ c₀) (hg₀_nonneg c₀))
          (Finset.mem_univ b₀))
    -- Condition on each `r₀` to obtain an `n`-D filter `Htilde r₀` of sum `K ^ n`.
    let Htilde : Fin K → (Fin n → Fin K) → ℚ :=
      fun r₀ b' => (∑ b₀ : Fin K, W₁ r₀ b₀ * G (Fin.cons b₀ b')) / m₀ r₀
    have hH_nonneg : ∀ r₀ b', 0 ≤ Htilde r₀ b' := fun r₀ b' =>
      div_nonneg
        (Finset.sum_nonneg fun b₀ _ => mul_nonneg (hW r₀ b₀) (hG_nonneg (Fin.cons b₀ b')))
        (le_of_lt (hm₀_pos r₀))
    have hH_sum : ∀ r₀, ∑ b' : Fin n → Fin K, Htilde r₀ b' = (K : ℚ) ^ n := by
      intro r₀
      change ∑ b' : Fin n → Fin K,
        (∑ b₀ : Fin K, W₁ r₀ b₀ * G (Fin.cons b₀ b')) / m₀ r₀ = (K : ℚ) ^ n
      rw [← Finset.sum_div, Finset.sum_comm]
      have hnum : ∑ b₀ : Fin K, ∑ b' : Fin n → Fin K, W₁ r₀ b₀ * G (Fin.cons b₀ b') =
          m₀ r₀ * (K : ℚ) ^ n := by
        simp_rw [← Finset.mul_sum]
        change ∑ b₀ : Fin K, W₁ r₀ b₀ * (∑ b' : Fin n → Fin K, G (Fin.cons b₀ b')) =
          (∑ b₀ : Fin K, W₁ r₀ b₀ *
            ((∑ b' : Fin n → Fin K, G (Fin.cons b₀ b')) / ((K : ℚ) ^ n))) * (K : ℚ) ^ n
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b₀ _ => ?_
        field_simp [hKn_ne]
      rw [hnum]
      exact mul_div_cancel_left₀ ((K : ℚ) ^ n) (ne_of_gt (hm₀_pos r₀))
    have hH_stay : ∀ (r₀ : Fin K) (r' : Fin n → Fin K),
        stayMass W₁ G (Fin.cons r₀ r') = m₀ r₀ * stayMass W₁ (Htilde r₀) r' := by
      intro r₀ r'
      rw [hstay_split r₀ r']
      unfold stayMass
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b' _ => ?_
      change kroneckerMatrix W₁ r' b' * (∑ b₀ : Fin K, W₁ r₀ b₀ * G (Fin.cons b₀ b')) =
        m₀ r₀ * (kroneckerMatrix W₁ r' b' *
          ((∑ b₀ : Fin K, W₁ r₀ b₀ * G (Fin.cons b₀ b')) / m₀ r₀))
      field_simp [ne_of_gt (hm₀_pos r₀)]
    have hH_pos : ∀ r₀ r', 0 < stayMass W₁ (Htilde r₀) r' := by
      intro r₀ r'
      have h := hG_pos (Fin.cons r₀ r')
      rw [hH_stay r₀ r'] at h
      exact (mul_pos_iff_of_pos_left (hm₀_pos r₀)).mp h
    have hH_mean : ∀ r₀, gridMean (Htilde r₀) = 1 := by
      intro r₀
      unfold gridMean
      rw [hH_sum r₀, div_self hKn_ne]
    -- Apply the induction hypothesis to each `Htilde r₀`, then the 1D floor to `g₀`.
    have hG_mean : gridMean G = 1 := by
      unfold gridMean
      rw [hG_sum, div_self hKsucc_ne]
    have hinner : ∀ r₀ : Fin K,
        (m₀ r₀)⁻¹ ^ (α - 1) * Zstar ^ n ≤
          (∑ r' : Fin n → Fin K,
            (stayMass W₁ G (Fin.cons r₀ r'))⁻¹ ^ (α - 1)) / ((K : ℚ) ^ n) := by
      intro r₀
      have hih := ih (Htilde r₀) (hH_nonneg r₀) (hH_sum r₀) (hH_pos r₀)
      unfold filterZAlpha at hih
      rw [hH_mean r₀] at hih
      simp_rw [one_div] at hih
      have hfactor :
          (∑ r' : Fin n → Fin K,
            (stayMass W₁ G (Fin.cons r₀ r'))⁻¹ ^ (α - 1)) / ((K : ℚ) ^ n) =
            (m₀ r₀)⁻¹ ^ (α - 1) *
              ((∑ r' : Fin n → Fin K,
                (stayMass W₁ (Htilde r₀) r')⁻¹ ^ (α - 1)) / ((K : ℚ) ^ n)) := by
        simp_rw [hH_stay r₀, mul_inv, mul_pow, ← Finset.mul_sum, mul_div_assoc]
      rw [hfactor]
      exact mul_le_mul_of_nonneg_left hih (pow_nonneg (inv_nonneg.mpr (le_of_lt (hm₀_pos r₀))) _)
    have hsum_le :
        ((∑ r₀ : Fin K, (m₀ r₀)⁻¹ ^ (α - 1)) / (K : ℚ)) * Zstar ^ n ≤
          filterZAlpha W₁ α G := by
      unfold filterZAlpha
      rw [hG_mean]
      simp_rw [one_div]
      rw [sum_fin_succ_eq]
      have hrewrite :
          (∑ r₀ : Fin K, ∑ r' : Fin n → Fin K,
            (stayMass W₁ G (Fin.cons r₀ r'))⁻¹ ^ (α - 1)) / ((K : ℚ) ^ (n + 1)) =
            (∑ r₀ : Fin K,
              (∑ r' : Fin n → Fin K,
                (stayMass W₁ G (Fin.cons r₀ r'))⁻¹ ^ (α - 1)) / ((K : ℚ) ^ n)) / (K : ℚ) := by
        rw [← Finset.sum_div, div_div, pow_succ]
      rw [hrewrite, div_mul_eq_mul_div, Finset.sum_mul]
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun r₀ _ => hinner r₀) (le_of_lt hK_pos)
    have h1d_g₀ : Zstar ≤ (∑ r₀ : Fin K, (m₀ r₀)⁻¹ ^ (α - 1)) / (K : ℚ) :=
      h1d g₀ hg₀_nonneg hg₀_sum hm₀_pos
    calc
      Zstar ^ (n + 1) = Zstar * Zstar ^ n := by rw [pow_succ']
      _ ≤ ((∑ r₀ : Fin K, (m₀ r₀)⁻¹ ^ (α - 1)) / (K : ℚ)) * Zstar ^ n :=
        mul_le_mul_of_nonneg_right h1d_g₀ (pow_nonneg hZstar n)
      _ ≤ filterZAlpha W₁ α G := hsum_le

/-! ## Concrete `Bin(0.5)` counterexample at `K = 8, α = 2` -/

/-- Transition matrix on `Fin 8` for binary noise `e ∈ {0, 1}` with probabilities `1/2, 1/2`:
`r` moves to `r` with probability `1/2` and to `(r + 1) mod 8` with probability `1/2`. -/
def W_bin05_K8 (r b : Fin 8) : ℚ :=
  if b = r then (1 / 2 : ℚ)
  else if b.val = (r.val + 1) % 8 then (1 / 2 : ℚ)
  else 0

/-- Wrap-around correction indicator for `W_bin05_K8`: `true` signals the `+1` wrap at
`r = 7, b = 0` (needing a `-1` bin shift), and `false` signals shift `0`. -/
def yStar_bin05_K8 (r b : Fin 1 → Fin 8) : Bool :=
  decide ((r 0).val = 7 ∧ (b 0).val = 0)

/-- Deterministic floor-rounding kernel on `Fin 1 → Fin 8`: always outputs shift `0`
(`false`). -/
def T_floor (_b : Fin 1 → Fin 8) (y : Bool) : ℚ :=
  if y = false then 1 else 0

/-- Randomized boundary-rounding kernel on `Fin 1 → Fin 8`: splits residue `0` evenly between
shift `0` (`false`) and shift `-1` (`true`), and outputs shift `0` on all other residues. -/
def T_rand (b : Fin 1 → Fin 8) (y : Bool) : ℚ :=
  if (b 0).val = 0 then (1 / 2 : ℚ)
  else if y = false then 1 else 0

/-- **Counterexample capstone for floor-only single-ring barriers.** For `Bin(0.5)` at
`K = 8, α = 2`, the zero-rejection randomized boundary-rounding kernel `T_rand` has unit
acceptance rate (`kernelAcceptMean T_rand = 1`), exact Rényi-`2` partition sum `13 / 12`, and
strictly beats the deterministic floor kernel `T_floor` (whose partition sum is `9 / 8`). -/
theorem bin05_randomized_rounding_beats_floor_capstone :
    (∀ b y, 0 ≤ T_rand b y) ∧
    (∀ b, ∑ y : Bool, T_rand b y = 1) ∧
    kernelAcceptMean T_rand = 1 ∧
    kernelZAlphaShift W_bin05_K8 2 T_floor yStar_bin05_K8 = 9 / 8 ∧
    kernelZAlphaShift W_bin05_K8 2 T_rand yStar_bin05_K8 = 13 / 12 ∧
    kernelZAlphaShift W_bin05_K8 2 T_rand yStar_bin05_K8 <
      kernelZAlphaShift W_bin05_K8 2 T_floor yStar_bin05_K8 := by
  have hnonneg : ∀ b y, 0 ≤ T_rand b y := by
    intro b y
    unfold T_rand
    split_ifs <;> norm_num
  have hsum : ∀ b, ∑ y : Bool, T_rand b y = 1 := by
    intro b
    unfold T_rand
    by_cases h : (b 0).val = 0 <;> simp [h]
  have hmean_rand : kernelAcceptMean T_rand = 1 := by
    unfold kernelAcceptMean kernelAccept
    simp_rw [hsum]
    exact gridMean_const_one (by norm_num)
  have hmean_floor : kernelAcceptMean T_floor = 1 := by
    unfold kernelAcceptMean kernelAccept
    have hsum_f : ∀ b, ∑ y : Bool, T_floor b y = 1 := by
      intro b
      simp [T_floor]
    simp_rw [hsum_f]
    exact gridMean_const_one (by norm_num)
  -- Collapse sums over `Fin 1 → Fin 8` to `Fin 8` for direct rational evaluation.
  have hsum1 : ∀ f : (Fin 1 → Fin 8) → ℚ,
      ∑ v : Fin 1 → Fin 8, f v = ∑ x : Fin 8, f (fun _ => x) := by
    intro f
    refine (Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 8)).symm
      (fun x => f (fun _ => x)) f ?_).symm
    intro x
    rfl
  have hz_floor : kernelZAlphaShift W_bin05_K8 2 T_floor yStar_bin05_K8 = 9 / 8 := by
    unfold kernelZAlphaShift kernelStayMassShift kroneckerMatrix
    rw [hmean_floor]
    simp_rw [hsum1, Fin.prod_univ_one, Fin.sum_univ_eight]
    norm_num [W_bin05_K8, T_floor, yStar_bin05_K8]
  have hz_rand : kernelZAlphaShift W_bin05_K8 2 T_rand yStar_bin05_K8 = 13 / 12 := by
    unfold kernelZAlphaShift kernelStayMassShift kroneckerMatrix
    rw [hmean_rand]
    simp_rw [hsum1, Fin.prod_univ_one, Fin.sum_univ_eight]
    norm_num [W_bin05_K8, T_rand, yStar_bin05_K8]
  refine ⟨hnonneg, hsum, hmean_rand, hz_floor, hz_rand, ?_⟩
  rw [hz_rand, hz_floor]
  norm_num

/-! ## Bridge to `SearchReduction.rhoAlpha` and concrete Kronecker instantiation -/

/-- Exact 1D no-carry stay-transition matrix for a symmetric noise law `χ : NoisePMF B`: entry
`(r, b)` is the probability that adding noise from `χ` moves intra-bin offset `r` to `b`
without crossing a bin boundary. -/
def noiseStayMatrix (K B : ℕ) (χ : NoisePMF B) (r b : Fin K) : ℚ :=
  ∑ i : Fin (2 * B + 1), if (r.val : ℤ) + noiseToInt i = (b.val : ℤ) then χ.prob i else 0

/-- Every entry of `noiseStayMatrix` is nonnegative. -/
lemma noiseStayMatrix_nonneg (K B : ℕ) (χ : NoisePMF B) (r b : Fin K) :
    0 ≤ noiseStayMatrix K B χ r b := by
  refine Finset.sum_nonneg fun i _ => ?_
  split_ifs
  · exact χ.hnonneg i
  · exact le_rfl

/-- Row `r` of `noiseStayMatrix K B χ` sums to `pStay K B χ r`. -/
theorem sum_noiseStayMatrix_eq_pStay (K B : ℕ) (χ : NoisePMF B) (r : Fin K) :
    ∑ b : Fin K, noiseStayMatrix K B χ r b = pStay K B χ r := by
  unfold noiseStayMatrix pStay
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : 0 ≤ (r.val : ℤ) + noiseToInt i ∧ (r.val : ℤ) + noiseToInt i < (K : ℤ)
  · rw [ite_eq_left h]
    let b0 : Fin K := ⟨((r.val : ℤ) + noiseToInt i).toNat, by omega⟩
    rw [Finset.sum_eq_single b0]
    · have hb0 : (b0.val : ℤ) = (r.val : ℤ) + noiseToInt i := Int.toNat_of_nonneg h.1
      simp [hb0]
    · intro b _ hne
      have hneq : (r.val : ℤ) + noiseToInt i ≠ (b.val : ℤ) := by
        intro heq
        apply hne
        apply Fin.ext
        dsimp [b0]
        omega
      simp [hneq]
    · intro hmem
      exact absurd (Finset.mem_univ b0) hmem
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun b _ => ?_
    have hb : 0 ≤ (b.val : ℤ) ∧ (b.val : ℤ) < (K : ℤ) := by
      have := b.isLt
      omega
    have hneq : (r.val : ℤ) + noiseToInt i ≠ (b.val : ℤ) := by omega
    simp [hneq]

/-- Evaluating `filterZAlpha` at the constant-`1` filter over `noiseStayMatrix K B χ` reproduces
`(rhoAlpha K B α χ) ^ n`. -/
theorem filterZAlpha_noiseStayMatrix_one_eq_rhoAlpha_pow (K B α n : ℕ) (hK : 0 < K)
    (χ : NoisePMF B) :
    filterZAlpha (noiseStayMatrix K B χ) α (fun _ : Fin n → Fin K => 1) =
      (rhoAlpha K B α χ) ^ n := by
  have hKpos : (0 : ℚ) < K := Nat.cast_pos.mpr hK
  have hKn_ne : ((K : ℚ) ^ n) ≠ 0 := pow_ne_zero n hKpos.ne'
  have hstay : ∀ r : Fin n → Fin K,
      stayMass (noiseStayMatrix K B χ) (fun _ => 1) r = ∏ i : Fin n, pStay K B χ (r i) := by
    intro r
    unfold stayMass kroneckerMatrix
    simp only [mul_one]
    rw [← Fintype.prod_sum (fun (i : Fin n) (b : Fin K) => noiseStayMatrix K B χ (r i) b)]
    refine Finset.prod_congr rfl fun i _ => sum_noiseStayMatrix_eq_pStay K B χ (r i)
  unfold filterZAlpha rhoAlpha
  rw [gridMean_const_one hKn_ne]
  have hterm : ∀ r : Fin n → Fin K,
      (1 / stayMass (noiseStayMatrix K B χ) (fun _ => 1) r) ^ (α - 1) =
        ∏ i : Fin n, (pStay K B χ (r i))⁻¹ ^ (α - 1) := by
    intro r
    rw [hstay r, one_div, ← Finset.prod_inv_distrib, ← Finset.prod_pow]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (r : Fin K) => (pStay K B χ r)⁻¹ ^ (α - 1)),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_pow]

/-- **Floor-rounding single-ring barrier instantiated at `rhoAlpha`.** For any acceptance filter
`g ≤ 1` with positive mean and positive staying mass everywhere under `noiseStayMatrix K B χ`,
`(gridMean g) ^ (α - 1) * (rhoAlpha K B α χ) ^ n ≤ filterZAlpha (noiseStayMatrix K B χ) α g`. -/
theorem single_ring_filter_rhoAlpha_lower_bound {K B α n : ℕ} (hK : 0 < K) (χ : NoisePMF B)
    (g : (Fin n → Fin K) → ℚ) (hg_le_one : ∀ b, g b ≤ 1)
    (hmean : 0 < gridMean g)
    (hpos : ∀ r, 0 < stayMass (noiseStayMatrix K B χ) g r) :
    (gridMean g) ^ (α - 1) * (rhoAlpha K B α χ) ^ n ≤
      filterZAlpha (noiseStayMatrix K B χ) α g := by
  rw [← filterZAlpha_noiseStayMatrix_one_eq_rhoAlpha_pow K B α n hK χ]
  exact single_ring_filter_renyi_lower_bound (noiseStayMatrix K B χ)
    (noiseStayMatrix_nonneg K B χ) α g hg_le_one hmean hpos

/-- Concrete non-vacuous instantiation of `kronecker_tensorization_floor`: because `W_bin05_K8`
is doubly stochastic, every nonnegative `n`-D mean-`1` filter `G` with positive staying mass
satisfies `1 ≤ filterZAlpha W_bin05_K8 2 G`. -/
theorem kronecker_tensorization_floor_bin05_K8 (n : ℕ) (G : (Fin n → Fin 8) → ℚ)
    (hG_nonneg : ∀ b, 0 ≤ G b) (hG_sum : ∑ b, G b = (8 : ℚ) ^ n)
    (hG_pos : ∀ r, 0 < stayMass W_bin05_K8 G r) :
    (1 : ℚ) ≤ filterZAlpha W_bin05_K8 2 G := by
  have hW_nn : ∀ r b : Fin 8, 0 ≤ W_bin05_K8 r b := fun r b => by
    unfold W_bin05_K8
    split_ifs <;> norm_num
  have h1 := kronecker_tensorization_floor (K := 8) (by decide) W_bin05_K8 hW_nn 2 1
    (by norm_num) ?_ n G hG_nonneg hG_sum hG_pos
  · simpa using h1
  · intro g₁ _ hsum hpos
    have hcol : ∀ b : Fin 8, ∑ r : Fin 8, W_bin05_K8 r b = 1 := fun b => by
      fin_cases b <;> simp [Fin.sum_univ_eight, W_bin05_K8] <;> norm_num
    have htot : ∑ r : Fin 8, (∑ b : Fin 8, W_bin05_K8 r b * g₁ b) = 8 := by
      rw [Finset.sum_comm]
      calc ∑ b : Fin 8, ∑ r : Fin 8, W_bin05_K8 r b * g₁ b
          = ∑ b : Fin 8, (∑ r : Fin 8, W_bin05_K8 r b) * g₁ b :=
              Finset.sum_congr rfl fun b _ => (Finset.sum_mul _ _ _).symm
        _ = ∑ b : Fin 8, g₁ b := by simp_rw [hcol, one_mul]
        _ = 8 := hsum
    have hh := holder_rat_restricted
      (fun _ : Fin 8 => (1 : ℚ))
      (fun r : Fin 8 => ∑ b : Fin 8, W_bin05_K8 r b * g₁ b)
      Finset.univ Finset.univ
      (fun _ _ => by norm_num)
      (fun r _ => (hpos r).le)
      (Finset.Subset.refl _)
      (fun r _ h0 => absurd h0 (hpos r).ne')
      (by decide : 2 ≤ 2)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      one_pow, one_mul, htot] at hh
    linarith

end MLWR
