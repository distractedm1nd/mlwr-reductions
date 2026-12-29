"""Exact-rational cross-checks for every deployed literal constant in Phase 2 Lean 4 proofs."""

from fractions import Fraction
from math import comb


def _p_stay_cbd1(K: int, r: int) -> Fraction:
    probs = {-1: Fraction(1, 4), 0: Fraction(1, 2), 1: Fraction(1, 4)}
    return sum(p for e, p in probs.items() if 0 <= r + e < K)


def test_rho4_cbd1_k8_and_power_bounds_exact_and_sharp():
    K = 8
    rho4 = sum(_p_stay_cbd1(K, r) ** (-3) for r in range(K)) / K
    assert rho4 == Fraction(145, 108)

    # Exact Lean upper bounds (exp, lean_upper_bits, exact_floor_bits).
    # Note: 47, 21, 256, 768 are 1-bit sharp; 1792 = 7*256 and 2048 = 8*256 inherit
    # 7*0.194 = 1.36b and 8*0.194 = 1.56b slack from the (145/108)^256 <= 2^109 step.
    bounds = [
        (47, 20, 19),
        (21, 9, 8),
        (256, 109, 108),
        (768, 327, 326),
        (1792, 763, 761),
        (2048, 872, 870),
    ]
    for exp, upper_bits, lower_bits in bounds:
        assert rho4**exp <= Fraction(2**upper_bits)
        assert rho4**exp > Fraction(2**lower_bits)


def test_bin05_k8_randomized_rounding_vs_floor_exact():
    # Floor rounding on Bin(0.5) at K = 8: stay mass = 1/2 at r = 7, 1 elsewhere.
    stay_floor = [Fraction(1, 2) if r == 7 else Fraction(1) for r in range(8)]
    z2_floor = sum(m ** (-1) for m in stay_floor) / 8
    assert z2_floor == Fraction(9, 8)

    # Randomized boundary rounding: split b = 0 50/50 between shift 0 and shift -1.
    stay_rand = [Fraction(3, 4) if r in (0, 7) else Fraction(1) for r in range(8)]
    z2_rand = sum(m ** (-1) for m in stay_rand) / 8
    assert z2_rand == Fraction(13, 12)
    assert z2_rand < z2_floor


def test_cbd4_even_mass_and_kopis_pbad_exact():
    even_mass = sum(
        Fraction(comb(8, i), 256) for i in range(9) if (i - 4) % 2 == 0
    )
    assert even_mass == Fraction(1, 2)
    for ell in (3, 7, 8):
        assert even_mass ** (256 * ell) == Fraction(1, 2) ** (256 * ell)


def test_roundshift_equals_roundnear_exhaustive_kopis():
    # Exhaustive check over all 2^13 = 8192 residues of ZMod 8192:
    # roundShift 13 3 4 z == roundNear 8 1024 z.
    q = 2**13
    K = 2**3
    p = 2**10
    for z in range(q):
        round_shift = ((z + 4) % q) // K
        round_near = ((z + K // 2) % (K * p)) // K
        assert round_shift == round_near
        assert 0 <= round_shift < p


def test_avoid25_n2_tau1_beats_direct_exact():
    from itertools import product

    probs = {-1: Fraction(1, 4), 0: Fraction(1, 2), 1: Fraction(1, 4)}
    W = [[Fraction(0)] * 8 for _ in range(8)]
    for r in range(8):
        for e, p in probs.items():
            if 0 <= r + e < 8:
                W[r][r + e] += p

    rho4 = sum(sum(W[r]) ** (-3) for r in range(8)) / 8
    assert rho4 == Fraction(145, 108)

    def g(b):
        return Fraction(1) if sum(1 for x in b if x in (2, 5)) <= 1 else Fraction(0)

    mean = sum(g(b) for b in product(range(8), repeat=2)) / 64
    assert mean == Fraction(15, 16)

    stays = []
    for r in product(range(8), repeat=2):
        m = sum(W[r[0]][b[0]] * W[r[1]][b[1]] * g(b) for b in product(range(8), repeat=2))
        stays.append(m)
    assert min(stays) == Fraction(9, 16)

    z4 = sum((mean / m) ** 3 for m in stays) / 64
    assert z4 == Fraction(16134191, 9483264)
    assert z4 < rho4**2


def test_kopis1280_track_b_constants_exact_and_sharp():
    from lab.lattice_hardness import estimate_mlwe_hardness, estimate_mlwr_rounding_hardness
    from lab.rounding import NoiseDist
    from lab.schemes import SCHEMES

    # Bind lab SCHEMES rows directly to Lean parameters (K = 64, N = 1280 / 1536 / 2560).
    for key, exp_coords in (
        ("kopis-1280-pk", 1280),
        ("kopis-1280-ct", 1536),
        ("kopis-1280-pk-ct", 2560),
    ):
        sc = SCHEMES[key]
        assert sc.dim == 1280
        assert sc.q == 2**16
        assert sc.p == 2**10
        assert sc.bin_width == 64
        assert sc.num_coords == exp_coords

    K = SCHEMES["kopis-1280-pk"].bin_width
    rho6 = sum(_p_stay_cbd1(K, r) ** (-5) for r in range(K)) / K
    rho4 = sum(_p_stay_cbd1(K, r) ** (-3) for r in range(K)) / K
    assert rho6 == Fraction(8557, 7776)
    assert rho4 == Fraction(901, 864)

    # 1-bit sharp power bounds matching MLWR/Kopis1280.lean
    assert rho6**1280 <= Fraction(2**177)
    assert rho6**1280 > Fraction(2**176)
    assert rho6**1536 <= Fraction(2**213)
    assert rho6**1536 > Fraction(2**212)
    assert rho4**2560 <= Fraction(2**155)
    assert rho4**2560 > Fraction(2**154)

    # CBD_2 (eta=2, mu=4) even mass = 1/2 -> pBad = (1/2)^1280
    even_mass = sum(Fraction(comb(4, i), 16) for i in range(5) if (i - 2) % 2 == 0)
    assert even_mass == Fraction(1, 2)
    assert even_mass**1280 == Fraction(1, 2) ** 1280

    # Pin Core-SVP hardness and both margin definitions (MLWR bits & MLWE headroom).
    cbd1 = NoiseDist("CBD_1", (-1, 0, 1), (0.25, 0.5, 0.25))
    for key, alpha, pow_bits, exp_mlwr_cl, exp_mlwr_q, exp_head_cl, exp_head_q in (
        ("kopis-1280-pk", 6, 177, 35.0, 17.2, 42.0, 20.6),
        ("kopis-1280-ct", 6, 213, 29.0, 11.2, 34.8, 13.4),
        ("kopis-1280-pk-ct", 4, 155, 6.5, -9.5, 8.7, -12.7),
    ):
        sc = SCHEMES[key]
        est = estimate_mlwe_hardness(sc.dim, sc.q, sc.num_coords, cbd1, sigma_s=1.0)
        assert abs(est.classical_core_svp_bits - 231.0) < 0.2
        assert abs(est.quantum_core_svp_bits - 209.6) < 0.2
        mlwr_cl = ((alpha - 1) * est.classical_core_svp_bits - pow_bits) / alpha
        mlwr_q = ((alpha - 1) * est.quantum_core_svp_bits - pow_bits) / alpha
        req_mlwe = (alpha * 128.0 + pow_bits) / (alpha - 1)
        assert abs((mlwr_cl - 128.0) - exp_mlwr_cl) < 0.2
        assert abs((mlwr_q - 128.0) - exp_mlwr_q) < 0.2
        assert abs((est.classical_core_svp_bits - req_mlwe) - exp_head_cl) < 0.2
        assert abs((est.quantum_core_svp_bits - req_mlwe) - exp_head_q) < 0.2

    dec = estimate_mlwr_rounding_hardness(1280, 2**16, 2**10, 1280, sigma_s=1.0)
    assert abs(dec.classical_core_svp_bits - 327.3) < 0.2
    assert abs(dec.quantum_core_svp_bits - 297.1) < 0.2
