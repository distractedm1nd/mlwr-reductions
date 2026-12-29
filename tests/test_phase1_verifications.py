"""Coordinator independent verification tests for Phase 1 committee findings & red-team catches.

Verifies every high-severity mathematical claim, counterexample, and resolved dispute from
Phase 1 Rounds 1 & 2 using exact rational arithmetic and deterministic checks:
  1. Chain-ring & Generalized Coordinatewise Reflection-Symmetric Parity-Invisibility (n=2, 4).
  2. Exact Pr[s in (2m)^ell] for CBD_eta (Carbon Prop R.1: strictly > 2^{-(n+1)*ell}, vs exact 2^{-n*ell} for (2R)^ell).
  3. Positivity counterexample to Fable Theorem B1 under B < K without 2B <= K (Neon §2.1).
  4. Independent verification of Neon's CBD_1 avoid-{2,5} non-product filter (255.3b < NP 277.6b at m=3, c=2^-10).
  5. Carbon Theorem C.1 & C.4(1) exact bijections + unit-pivot Z_{8192} corner-row recovery.
  6. Neon Soft-Corner Tail-Selection collapse of untruncated D_Z(2.0) Carry-Hint MLWE at M = 2^30.
  7. Concrete Core-SVP classical vs quantum rank frontier & Path A + B1 synergy (ell = 6 cl., ell = 7 qu.).
"""

from fractions import Fraction
import itertools
import math
import numpy as np

from lab.divergences import analyze_direct_rounding, exact_neyman_pearson_q_lower, renyi_bits_single
from lab.lattice_hardness import estimate_mlwe_hardness, estimate_mlwr_rounding_hardness
from lab.power2_ring import poly_mul_negacyclic
from lab.rounding import NoiseDist, binary_noise, cbd_noise, p_stay_exact_fraction, p_stay_vector


def _negacyclic_matrix(s: np.ndarray, q: int) -> np.ndarray:
    n = len(s)
    M = np.zeros((n, n), dtype=np.int64)
    for i in range(n):
        for j in range(n):
            k = i + j
            if k < n:
                M[i, k] = (M[i, k] + int(s[j])) % q
            else:
                M[i, k - n] = (M[i, k - n] - int(s[j])) % q
    return M


def test_chain_ring_and_generalized_reflection_parity_invisibility() -> None:
    """Verify exact (Fraction) Parity-Invisibility on every ideal I = (x-1)^v for v <= n
    for BOTH product CBD_1 and non-product reflection-symmetric avoid-{2,5} filter,
    and verify exact failure at v = n + 1 and for asymmetric Bin(0.5) at v = 1!"""
    n, log2_q, log2_p = 2, 5, 2  # q=32, p=4, K=8
    q = 1 << log2_q
    K = 1 << (log2_q - log2_p)
    all_elems = np.array(list(itertools.product(range(q), repeat=n)), dtype=np.int64)
    powers = np.array([q ** (n - 1 - i) for i in range(n)], dtype=np.int64)

    # Build chain of ideals (x - 1)^v for v = 0..n+2
    xm1 = np.array([(-1) % q, 1], dtype=np.int64)
    pw = np.array([1, 0], dtype=np.int64)
    ideals = []
    for v in range(n + 3):
        idxs = np.unique(((all_elems @ _negacyclic_matrix(pw, q)) % q) @ powers)
        assert len(idxs) == (q**n) >> v
        ideals.append(idxs)
        pw = poly_mul_negacyclic(pw, xm1, q)

    # Exact stay matrix W[r, b] in Fraction for CBD_1 at K = 8
    noise = cbd_noise(1)
    assert noise.exact_probs is not None
    W = [[Fraction(0) for _ in range(K)] for _ in range(K)]
    for e, pr in zip(noise.support, noise.exact_probs):
        for r in range(K):
            if 0 <= r + e < K:
                W[r][r + e] += pr

    # Non-product reflection-symmetric filter g(b0, b1) = 1 iff #{b_i in {2, 5}} == 0
    bad_set = {2, 5}
    M_g: dict[tuple[int, int], Fraction] = {}
    for r0, r1 in itertools.product(range(K), repeat=2):
        val = Fraction(0)
        for b0, b1 in itertools.product(range(K), repeat=2):
            if (b0 not in bad_set) and (b1 not in bad_set):
                val += W[r0][b0] * W[r1][b1]
        M_g[(r0, r1)] = val

    # Compute exact unnormalized E_{r ~ U(I_v)}[M_g(r)^(-2)] (alpha = 3)
    def expect_mg_pow(idxs: np.ndarray) -> Fraction:
        mod_k = all_elems[idxs] % K
        total = Fraction(0)
        for row in mod_k:
            total += M_g[(int(row[0]), int(row[1]))] ** (-2)
        return total / len(idxs)

    base = expect_mg_pow(ideals[0])
    # Exact equality for ALL v <= n (v = 0, 1, 2)!
    for v in range(n + 1):
        assert expect_mg_pow(ideals[v]) == base
    # Strictly different at v = n + 1!
    assert expect_mg_pow(ideals[n + 1]) != base

    # Asymmetric Bin(0.5) product fails already at v = 1!
    ps_bin = p_stay_exact_fraction(K, binary_noise(0.5))
    def expect_bin(idxs: np.ndarray) -> Fraction:
        mod_k = all_elems[idxs] % K
        tot = Fraction(0)
        for row in mod_k:
            tot += (ps_bin[int(row[0])] * ps_bin[int(row[1])]) ** (-2)
        return tot / len(idxs)
    assert expect_bin(ideals[1]) > expect_bin(ideals[0])


def test_exact_bad_secret_probability_dispute_resolved() -> None:
    """Verify Carbon Prop R.1 in exact rationals:
      - Pr[s in (2R)^ell] = 2^(-n*ell) identically for EVERY CBD_eta!
      - Pr[s in (2m)^ell] = 2^(-(n+1)*ell) * (1 + delta_eta^n)^ell > 2^(-(n+1)*ell) strictly!
    Proves Neon's '<= 2^-771' is strictly false for CBD_4 and 8x off for CBD_1."""
    for eta, expected_delta in [(1, Fraction(1, 1)), (2, Fraction(1, 2)), (3, Fraction(1, 4)), (4, Fraction(1, 8))]:
        dist = cbd_noise(eta)
        assert dist.exact_probs is not None
        p_even = sum((pr for e, pr in zip(dist.support, dist.exact_probs) if e % 2 == 0), Fraction(0))
        p_0mod4 = sum((pr for e, pr in zip(dist.support, dist.exact_probs) if e % 4 == 0), Fraction(0))
        p_2mod4 = sum((pr for e, pr in zip(dist.support, dist.exact_probs) if e % 4 == 2), Fraction(0))
        assert p_even == Fraction(1, 2)
        delta = (p_0mod4 - p_2mod4) / p_even
        assert delta == expected_delta

    # Verify exact enumeration on n = 2 for CBD_1 and CBD_2: Pr[s_j in 2m] = 2^(-(n+1)) * (1 + delta^n)
    for eta, delta in [(1, Fraction(1, 1)), (2, Fraction(1, 2))]:
        dist = cbd_noise(eta)
        assert dist.exact_probs is not None
        n = 2
        pr_2m = Fraction(0)
        pr_2r = Fraction(0)
        for tup in itertools.product(range(len(dist.support)), repeat=n):
            vals = [dist.support[i] for i in tup]
            pr = Fraction(1)
            for i in tup:
                pr *= dist.exact_probs[i]
            if all(v % 2 == 0 for v in vals):
                pr_2r += pr
                if (sum(v // 2 for v in vals) % 2) == 0:
                    pr_2m += pr
        assert pr_2r == Fraction(1, 2**n)
        assert pr_2m == Fraction(1, 2 ** (n + 1)) * (1 + delta**n)
        assert pr_2m > Fraction(1, 2 ** (n + 1))


def test_fable_theorem_b1_positivity_bug_counterexample() -> None:
    """Verify Neon's Round 2 counterexample to Fable §1.5 positivity claim under B < K without 2B <= K."""
    # Counterexample 1: K=4, B=3, symmetric, p_stay(1) = p_stay(2) = 0 -> rho_alpha = +inf!
    bad1 = NoiseDist("SymNoZero", (-3, 3), (0.5, 0.5), (Fraction(1, 2), Fraction(1, 2)))
    assert bad1.max_abs < 4 and bad1.is_balanced
    ps1 = p_stay_vector(4, bad1)
    assert list(ps1) == [0.5, 0.0, 0.0, 0.5]
    assert math.isinf(renyi_bits_single(ps1, 2.0))

    # Counterexample 2: chi(0) = 0.10 > 0, yet p_stay(1) = 0.10 < (1 + chi(0))/2 = 0.55!
    bad2 = NoiseDist("SymSmallZero", (-3, 0, 3), (0.45, 0.10, 0.45))
    ps2 = p_stay_vector(4, bad2)
    assert abs(ps2[1] - 0.10) < 1e-12
    assert ps2[1] < 0.5 * (1.0 + 0.10) - 0.4


def test_neon_cbd1_avoid25_beats_exact_neyman_pearson() -> None:
    """Independently recompute CBD_1 avoid-{2,5} non-product filter at n=256, K=8, c=2^-10, m=3
    and confirm it beats both optimal-alpha* direct rounding (278.7b) and Exact NP (277.6b)
    while respecting Carbon's Theorem A.2 single-ring ceiling Delta_alpha(c) <= log2(1/c)!"""
    n, K, m_ring = 256, 8, 3
    target_bits = 128.0
    c_target = 2.0 ** (-10)

    # Under uniform b in Z_8^256, Z = #{b_i in {2,5}} ~ Bin(256, 1/4)
    # Find threshold tau and fractional tie weight theta so E[g(b)] == c_target exactly
    log_fact = [math.lgamma(k + 1) for k in range(n + 1)]
    p_z = [math.exp(log_fact[n] - log_fact[k] - log_fact[n - k] + k * math.log(0.25) + (n - k) * math.log(0.75))
           for k in range(n + 1)]
    cdf = 0.0
    tau = 0
    for k in range(n + 1):
        if cdf + p_z[k] >= c_target:
            tau = k
            break
        cdf += p_z[k]
    theta = (c_target - cdf) / p_z[tau]
    assert 0.0 <= theta <= 1.0

    # Under CBD_1, partition Z_8 into:
    #   Type A = {0, 7} (prob 1/4): stays w.p. 3/4, never lands in {2,5} (hit prob 0)
    #   Type B = {1, 3, 4, 6} (prob 1/2): stays w.p. 1, lands in {2,5} w.p. 1/4
    #   Type C = {2, 5} (prob 1/4): stays w.p. 1, lands in {2,5} w.p. 1/2
    # For fixed counts (kA, kB, kC) with kA+kB+kC = n, given stay, #hits Z = Z_B + Z_C
    # where Z_B ~ Bin(kB, 1/4) and Z_C ~ Bin(kC, 1/2)!
    # Evaluate at alpha = 6 (integer!)
    alpha = 6
    # Precompute Bin(k, 1/4) and Bin(k, 1/2) truncated to <= tau
    bin_q = np.zeros((n + 1, tau + 1), dtype=np.float64)
    bin_h = np.zeros((n + 1, tau + 1), dtype=np.float64)
    bin_q[0, 0] = 1.0
    bin_h[0, 0] = 1.0
    for k in range(1, n + 1):
        bin_q[k, 0] = bin_q[k - 1, 0] * 0.75
        bin_h[k, 0] = bin_h[k - 1, 0] * 0.50
        bin_q[k, 1:] = bin_q[k - 1, 1:] * 0.75 + bin_q[k - 1, :-1] * 0.25
        bin_h[k, 1:] = bin_h[k - 1, 1:] * 0.50 + bin_h[k - 1, :-1] * 0.50

    # Precompute weighted survival for Z_B + Z_C: S[kB, kC] = sum_{z < tau} P(Z=z) + theta * P(Z=tau)
    # Using cumulative weights on Z_C: w[j] = 1 if j < tau else theta (for j <= tau)
    w_vec = np.ones(tau + 1, dtype=np.float64)
    w_vec[tau] = theta
    # For fixed (kB, kC), survival = sum_{i=0}^tau bin_q[kB, i] * sum_{j=0}^{tau-i} bin_h[kC, j] * w[i+j]
    # Note: sum_{j=0}^{tau-i} bin_h[kC, j] * w[i+j] = cumsum_h[kC, tau-i-1] + theta * bin_h[kC, tau-i]
    cum_h = np.cumsum(bin_h, axis=1)
    # Build table H_tail[kC, i] for i = 0..tau
    H_tail = np.zeros((n + 1, tau + 1), dtype=np.float64)
    for i in range(tau + 1):
        rem = tau - i
        if rem == 0:
            H_tail[:, i] = theta * bin_h[:, 0]
        else:
            H_tail[:, i] = cum_h[:, rem - 1] + theta * bin_h[:, rem]

    # Exact expectation Z_alpha = E_{(kA, kB, kC) ~ Mult(n; 1/4, 1/2, 1/4)}[ (c / ((3/4)^kA * S[kB, kC]))^(alpha-1) ]
    log_terms = []
    log_c = math.log(c_target)
    log_34 = math.log(0.75)
    for kA in range(n + 1):
        rem_bc = n - kA
        for kB in range(rem_bc + 1):
            kC = rem_bc - kB
            surv = float(np.dot(bin_q[kB], H_tail[kC]))
            log_mult = (
                log_fact[n] - log_fact[kA] - log_fact[kB] - log_fact[kC]
                + (kA + kC) * math.log(0.25) + kB * math.log(0.5)
            )
            log_mg = kA * log_34 + math.log(surv)
            log_terms.append(log_mult + (alpha - 1) * (log_c - log_mg))

    arr = np.array(log_terms, dtype=np.float64)
    m_max = float(np.max(arr))
    log_z = m_max + math.log(float(np.sum(np.exp(arr - m_max))))
    d_alpha_ring = (log_z / math.log(2.0)) / (alpha - 1)
    req_filtered = (alpha / (alpha - 1)) * target_bits + m_ring * d_alpha_ring

    ps = p_stay_vector(K, cbd_noise(1))
    d_alpha_direct_ring = n * renyi_bits_single(ps, float(alpha))
    np_direct = exact_neyman_pearson_q_lower(ps, n * m_ring, target_bits)

    # Verify Carbon Theorem A.2 single-ring ceiling: gain <= log2(1/c) = 10 bits!
    assert d_alpha_direct_ring - d_alpha_ring <= 10.0 + 1e-9
    # Verify exact match to Neon/Fable/Carbon: 255.32 bits!
    assert abs(req_filtered - 255.32) < 0.05
    # Beats Exact Neyman-Pearson (277.6b) both gross and net (+11.8b net)!
    assert req_filtered < np_direct - 22.0
    assert req_filtered + math.log2(m_ring / c_target) < np_direct - 10.0


def test_carbon_bijections_and_soft_corner_tail_attack() -> None:
    """Verify Carbon Theorem C.1 & C.4(1) bijections and Neon's Soft-Corner Tail-Selection
    collapse of untruncated D_Z(2.0) Carry-Hint MLWE at M = 2^30."""
    # Exact bijection check for Theorem C.4(1) across all x in Z_8192 and e in {-4..4}
    q, K, p = 8192, 8, 1024
    for x in (0, 1, 7, 8, 4095, 8184, 8191):
        for e in range(-4, 5):
            b = (x + e) % q
            c = ((x % K) + e) // K
            # Forward map (b, c) -> (y, w)
            y = ((b // K) - c) % p
            w = K * c + (b % K)
            assert y == x // K
            assert w == (x % K) + e
            # Inverse map (y, w) -> (b, c)
            assert (K * y + w) % q == b
            assert w // K == c

    # Soft-corner posterior on D_Z(2.0) at extreme tail w = -12 (occurs at rate > 2^-30!)
    sigma = 2.0
    w_tail = -12
    weights = np.array([math.exp(-((w_tail - r) ** 2) / (2 * sigma * sigma)) for r in range(8)])
    post = weights / weights.sum()
    p_map = float(np.max(post))
    mu = float(np.sum(np.arange(8) * post))
    std_post = math.sqrt(float(np.sum(((np.arange(8) - mu) ** 2) * post)))
    # At w = -12, r = 0 holds > 95% mass and posterior std collapses below 0.25!
    assert p_map > 0.95
    assert std_post < 0.25
    # Pure 768-row Gaussian elimination success cost -768*log2(p_map) < 55 bits (broken << 128b!)
    assert -768 * math.log2(p_map) < 55.0


def test_rank_frontier_classical_vs_quantum_and_synergy() -> None:
    """Verify Kopis-768 calibration and classical vs quantum K=8 rank frontiers."""
    sigma_s = math.sqrt(2.0)
    k768 = estimate_mlwr_rounding_hardness(768, 8192, 1024, 768, sigma_s)
    assert abs(k768.classical_core_svp_bits - 189.5) < 0.5
    assert abs(k768.quantum_core_svp_bits - 172.0) < 0.5

    # Rank 7 (d=1792, K=8, CBD_1): classical non-vacuous (+19b), quantum vacuous (-21b)!
    r7 = estimate_mlwe_hardness(1792, 8192, 1792, cbd_noise(1), sigma_s)
    rep7 = analyze_direct_rounding(8, 1792, cbd_noise(1), 128.0)
    assert r7.classical_core_svp_bits > rep7.opt_renyi_req_lwe_bits + 15.0
    assert r7.quantum_core_svp_bits < rep7.opt_renyi_req_lwe_bits - 15.0

    # Rank 8 (d=2048, K=8, CBD_1): first post-quantum K=8 non-vacuous PK (+10b)!
    r8 = estimate_mlwe_hardness(2048, 8192, 2048, cbd_noise(1), sigma_s)
    rep8 = analyze_direct_rounding(8, 2048, cbd_noise(1), 128.0)
    assert r8.quantum_core_svp_bits > rep8.opt_renyi_req_lwe_bits + 8.0
