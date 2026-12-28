"""Unit and exact-identity tests for the Phase 0 MLWR divergence & algebra lab."""

from fractions import Fraction
import itertools
import math
import numpy as np
import pytest

from lab.barriers import (
    check_pointwise_map_on_toy,
    evaluate_acceptance_filter,
    optimize_acceptance_filter,
)
from lab.divergences import (
    analyze_direct_rounding,
    bgm16_r2_upper_bound_bits,
    exact_hockey_stick_n,
    exact_neyman_pearson_q_lower,
    optimal_renyi_search_loss,
    r2_exact_fraction,
    renyi_bits_single,
    tv_distance_n,
    tv_distance_single,
)
from lab.optimize_noise import (
    audit_lossy_mode_feasibility,
    optimize_noise_for_renyi,
)
from lab.power2_ring import (
    analyze_small_ring_lhl,
    is_unit_pow2_cyclotomic,
    maximal_ideal_valuation_mod2,
    poly_inv_pow2_cyclotomic,
    poly_mul_negacyclic,
    verify_unit_theorem_exhaustive,
)
from lab.rounding import (
    binary_noise,
    cbd_noise,
    discrete_gaussian_noise,
    p_stay_exact_fraction,
    p_stay_general_qp,
    p_stay_vector,
    round_floor,
    ternary_noise,
    uniform_sym_noise,
)


def test_exact_p_stay_identities_and_fraction_match() -> None:
    """Verify float p_stay matches exact rational Fraction and E[|e|]/K TV identity."""
    for K in (4, 8, 16):
        for noise in (binary_noise(0.5), ternary_noise(0.5), uniform_sym_noise(2), cbd_noise(2)):
            ps = p_stay_vector(K, noise)
            ps_frac = p_stay_exact_fraction(K, noise)
            for a, b in zip(ps, ps_frac):
                assert abs(a - float(b)) < 1e-14
            # Exact TV identity when max|e| < K: Pr[cross] == E[|e|] / K
            if noise.max_abs < K:
                tv1 = tv_distance_single(ps)
                assert abs(tv1 - noise.expected_abs / K) < 1e-14


def test_exact_ternary_beats_binary_paradox() -> None:
    """Symmetric ternary (1/4, 1/2, 1/4) has MORE entropy & variance than binary (1/2, 1/2),
    yet STRICTLY LOWER R_2(LWR || rLWE) at K = 8 (13/12 vs 9/8)!"""
    r2_bin = r2_exact_fraction(8, binary_noise(0.5))
    r2_tern = r2_exact_fraction(8, ternary_noise(0.5))
    assert r2_bin == Fraction(9, 8)
    assert r2_tern == Fraction(13, 12)
    assert r2_tern < r2_bin
    assert ternary_noise(0.5).shannon_entropy_bits > binary_noise(0.5).shannon_entropy_bits
    assert ternary_noise(0.5).variance > binary_noise(0.5).variance


def test_general_qp_matches_divisible_case() -> None:
    """p_stay_general_qp must give identical divergence to p_stay_vector when p | q."""
    noise = cbd_noise(2)
    ps_k = p_stay_vector(8, noise)
    ps_q = p_stay_general_qp(64, 8, noise, nearest=True)
    assert abs(renyi_bits_single(ps_k, 2.0) - renyi_bits_single(ps_q, 2.0)) < 1e-13
    assert abs(tv_distance_single(ps_k) - tv_distance_single(ps_q)) < 1e-13


def test_exact_neyman_pearson_vs_brute_force_and_renyi() -> None:
    """Compare Neyman-Pearson exact tail against brute-force enumeration on small N=6,
    and verify NP <= Optimal Renyi <= R_2 <= BGM+16 upper bound!"""
    K = 8
    N = 6
    noise = uniform_sym_noise(2)
    ps = p_stay_vector(K, noise)

    # Brute-force all K^N = 8^6? Too big; use K=4, N=5 (1024 states) for exact brute force!
    K_small, N_small = 4, 5
    noise_s = uniform_sym_noise(1)
    ps_s = p_stay_vector(K_small, noise_s)
    # Enumerate all 4^5 = 1024 offset tuples
    all_p = []
    all_q = []
    for tup in itertools.product(range(K_small), repeat=N_small):
        p_val = 1.0 / (K_small**N_small)
        q_val = p_val * math.prod(float(ps_s[r]) for r in tup)
        all_p.append(p_val)
        all_q.append(q_val)
    # Sort ascending by q_val (i.e. descending by likelihood ratio P/Q)
    order = np.argsort(all_q)
    target_bits = 4.0  # eps = 1/16 = 64 atoms out of 1024!
    eps = 2.0 ** (-target_bits)
    rem = eps
    q_min = 0.0
    for idx in order:
        take = min(rem, all_p[idx])
        q_min += (take / all_p[idx]) * all_q[idx]
        rem -= take
        if rem <= 1e-15:
            break
    brute_req = -math.log2(q_min)
    calc_req = exact_neyman_pearson_q_lower(ps_s, N_small, target_bits)
    assert abs(brute_req - calc_req) < 1e-9

    # Hierarchy check on Kopis-768-like N=768, K=8, CBD_2
    rep = analyze_direct_rounding(K=8, N=768, noise=cbd_noise(2), target_lwr_bits=128.0)
    assert rep.neyman_pearson_req_lwe_bits <= rep.opt_renyi_req_lwe_bits + 0.1
    assert rep.opt_renyi_req_lwe_bits <= rep.exact_r2_req_lwe_bits + 1e-9
    assert rep.exact_r2_req_lwe_bits <= rep.bgm16_req_lwe_bits + 1e-9


def test_hockey_stick_duality() -> None:
    """Verify exact hockey-stick E_gamma >= 0 and gives valid lower bound on Q(E)."""
    ps = p_stay_vector(8, ternary_noise(0.5))
    N = 100
    target_bits = 32.0
    eps = 2.0 ** (-target_bits)
    # For any gamma = 2^g, (eps - E_gamma) / gamma <= Q_min(E)
    np_req = exact_neyman_pearson_q_lower(ps, N, target_bits)
    q_min = 2.0 ** (-np_req)
    best_lb = 0.0
    for log2_g in np.linspace(1.0, 40.0, 200):
        eg = exact_hockey_stick_n(ps, N, float(log2_g))
        lb = (eps - eg) / (2.0 ** float(log2_g))
        best_lb = max(best_lb, lb)
    assert best_lb <= q_min * (1.0 + 1e-9)
    assert best_lb > 0.5 * q_min  # duality tightly matches!


def test_pow2_cyclotomic_local_ring_theorem() -> None:
    """Exhaustively verify unit characterization & Hensel inversion in Z_{2^k}[x]/(x^n+1)."""
    for n, log2_q in [(2, 3), (2, 4), (4, 2), (4, 3)]:
        info = verify_unit_theorem_exhaustive(n, log2_q)
        assert info["exact_half_units"] is True
        assert info["unit_fraction"] == 0.5

    # Also test Kopis degree n=256, q=2^13 on random units!
    rng = np.random.default_rng(12345)
    n, log2_q = 256, 13
    q = 1 << log2_q
    one = np.zeros(n, dtype=np.int64)
    one[0] = 1
    for _ in range(5):
        a = rng.integers(0, q, size=n, dtype=np.int64)
        if not is_unit_pow2_cyclotomic(a):
            a[0] = (a[0] + 1) % q
        inv = poly_inv_pow2_cyclotomic(a, log2_q)
        assert inv is not None
        assert np.array_equal(poly_mul_negacyclic(a, inv, q), one)

    # Valuation check: (x - 1) has valuation 1, (x - 1)^2 = x^2 - 2x + 1 == x^2 + 1 mod 2 has val 2
    x_minus_1 = np.array([-1, 1, 0, 0], dtype=np.int64)
    assert maximal_ideal_valuation_mod2(x_minus_1) == 1
    sq = poly_mul_negacyclic(x_minus_1, x_minus_1, 16)
    assert maximal_ideal_valuation_mod2(sq) == 2


def test_small_ring_lhl_parity_bias() -> None:
    """Verify exact local-ring parity bias in Z_{2^k}[x]/(x^n+1) when s in m^ell."""
    rep = analyze_small_ring_lhl(n=2, ell=2, log2_q=3, log2_p=1, secret_vals=(-1, 0, 1))
    # For ternary {-1,0,1}^2, sum is even iff (s0,s1) in {(0,0), (+1,+1), (+1,-1), (-1,+1), (-1,-1)} -> 5/9!
    assert abs(rep.prob_all_s_in_maximal_ideal - (5.0 / 9.0) ** 2) < 1e-12
    # Since s in m^ell forces sum(<a,s>) even ALWAYS (prob 1 instead of 1/2),
    # overall Pr[even sum] >= 0.5 + 0.5 * Pr[s in m^ell]!
    assert rep.parity_bias_prob_even_sum_offsets > 0.5 + 0.5 * rep.prob_all_s_in_maximal_ideal - 1e-9


def test_noise_optimizer_and_filter_optimizer() -> None:
    """Verify noise optimizer satisfies constraints and filter optimizer runs cleanly."""
    opt = optimize_noise_for_renyi(
        K=8, B=2, constraint_type="entropy", constraint_value=1.5, alpha=2.0, symmetric=True
    )
    assert opt.success
    assert opt.noise.shannon_entropy_bits >= 1.5 - 1e-4
    # Must be at least as good as ternary(0.5) which has H = 1.5 bits!
    d2_tern = renyi_bits_single(p_stay_vector(8, ternary_noise(0.5)), 2.0)
    assert opt.d2_single_bits <= d2_tern + 1e-6

    # Filter evaluation on g = 1 must match direct rounding exactly!
    noise = uniform_sym_noise(1)
    rep_direct = evaluate_acceptance_filter(8, noise, np.ones(8), "direct")
    ps = p_stay_vector(8, noise)
    assert abs(rep_direct.d2_bits - renyi_bits_single(ps, 2.0)) < 1e-12
    assert abs(rep_direct.tv_vs_lwr - tv_distance_single(ps)) < 1e-12

    rep_opt = optimize_acceptance_filter(8, noise, objective="d2")
    assert rep_opt.d2_bits <= rep_direct.d2_bits + 1e-9

    # Pointwise toy check
    f_round = [round_floor(b, 16, 4) for b in range(16)]
    pt = check_pointwise_map_on_toy(16, 4, uniform_sym_noise(1), f_round, "floor")
    assert pt.best_affine_agreement == 1.0
    assert abs(pt.tv_single_sample - (2.0 / 3.0) / 4.0) < 1e-12

    # Lossy feasibility check on Kopis-768
    lossy = audit_lossy_mode_feasibility(
        n=256, ell=3, lossy_rank_k=1, q=8192, p=1024, N_coords=768,
        secret_min_entropy_per_coord=1.87, Es_inf_bound=2.0
    )
    assert not lossy.feasible_for_lhl
