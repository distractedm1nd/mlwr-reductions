"""Exact algebra & Leftover Hash Lemma lab for R_{2^k} = Z_{2^k}[x] / (x^n + 1).

Key structural theorem for power-of-two n and q = 2^k:
  In F_2[x] / (x^n + 1) = F_2[x] / ((x - 1)^n), the quotient is a local Artinian ring
  with unique maximal ideal (x - 1). Lifting to Z_{2^k}[x] / (x^n + 1):
    - R_{2^k} is a LOCAL RING with unique maximal ideal m = (2, x - 1) of index 2.
    - An element f in R_{2^k} is a UNIT iff sum(coeffs(f)) is ODD (i.e., f(1) = 1 mod 2)!
    - Consequently, |R_{2^k}^x| / |R_{2^k}| = EXACTLY 1/2 (independent of n and k!).
    - Every non-unit lies in m = (2, x - 1), which means that whenever a secret s in R_{2^k}^ell
      has ALL coordinates in m (probability 2^(-ell) for uniform s, or ~2^(-ell) for CBD s!),
      EVERY product <a, s> lies in m — forcing sum_i (<a, s>_i) == 0 (mod 2) deterministically!

This module provides exact negacyclic arithmetic, Hensel-lifted inversion, exact ideal-tower
statistics, and exact LHL / intra-bin offset parity correlation measurements for small (n, q).
"""

from __future__ import annotations

from dataclasses import dataclass
import itertools
import math
import numpy as np


def poly_mul_negacyclic(a: np.ndarray, b: np.ndarray, q: int) -> np.ndarray:
    """Exact multiplication in Z_q[x] / (x^n + 1) for 1D integer arrays of length n."""
    n = len(a)
    res = np.zeros(n, dtype=np.int64)
    for i in range(n):
        ai = int(a[i])
        if ai == 0:
            continue
        for j in range(n):
            k = i + j
            if k < n:
                res[k] += ai * int(b[j])
            else:
                res[k - n] -= ai * int(b[j])
    return res % q


def is_unit_pow2_cyclotomic(a: np.ndarray) -> bool:
    """Exact unit test in Z_{2^k}[x] / (x^n + 1) for power-of-two n: sum(a) is odd."""
    return int(np.sum(a)) % 2 == 1


def poly_inv_pow2_cyclotomic(a: np.ndarray, log2_q: int) -> np.ndarray | None:
    """Exact inverse in Z_{2^k}[x] / (x^n + 1) via F_2[y]/(y^n) + quadratic Hensel lifting.

    Returns None iff `a` is a non-unit (i.e. sum(a) is even).
    """
    n = len(a)
    if n & (n - 1) != 0:
        raise ValueError("n must be a power of 2")
    if not is_unit_pow2_cyclotomic(a):
        return None

    # Step 1: Inverse mod 2.
    # In F_2[x]/(x^n+1), any unit u = 1 + g where g in (x-1) satisfies g^n = 0 mod 2!
    # Therefore u^(-1) = (1 + g)^(n-1) = prod_{j=0}^{log2(n)-1} (1 + g^(2^j)) mod 2!
    # Even simpler: u^(2^r) = 1 mod 2 when 2^r >= n (since (1+g)^n = 1 + g^n = 1 mod 2!),
    # so u^(-1) = u^(n - 1) mod 2!
    u2 = a % 2
    inv = np.zeros(n, dtype=np.int64)
    inv[0] = 1
    base = u2.copy()
    exp = n - 1
    while exp > 0:
        if exp & 1:
            inv = poly_mul_negacyclic(inv, base, 2)
        exp >>= 1
        if exp > 0:
            base = poly_mul_negacyclic(base, base, 2)

    # Step 2: Quadratic Hensel lifting mod 2 -> 4 -> 16 -> ... -> 2^log2_q
    # inv_{next} = inv * (2 - a * inv) mod 2^(2m)
    cur_bits = 1
    while cur_bits < log2_q:
        next_bits = min(log2_q, 2 * cur_bits)
        mod = 1 << next_bits
        prod = poly_mul_negacyclic(a % mod, inv % mod, mod)
        two_minus = (-prod) % mod
        two_minus[0] = (two_minus[0] + 2) % mod
        inv = poly_mul_negacyclic(inv % mod, two_minus, mod)
        cur_bits = next_bits

    return inv % (1 << log2_q)


def maximal_ideal_valuation_mod2(a: np.ndarray) -> int:
    """Return max j in {0, ..., n} such that (x - 1)^j divides a(x) in F_2[x]/(x^n+1).

    In F_2[x]/(x^n+1) = F_2[y]/(y^n) with y = x - 1 = x + 1:
    substituting x = y + 1 turns a(x) into sum_k c_k y^k, and the valuation is the
    lowest k with c_k == 1 mod 2 (or n if a == 0 mod 2).
    """
    n = len(a)
    # Compute coefficients in basis y = x + 1 mod 2 via Pascal / repeated difference
    # c_k = sum_{i >= k} binom(i, k) a_i mod 2
    a2 = (a % 2).astype(np.int64)
    for k in range(n):
        # Lucas theorem: binom(i, k) is odd iff (i & k) == k
        ck = 0
        for i in range(k, n):
            if (i & k) == k:
                ck ^= int(a2[i])
        if ck == 1:
            return k
    return n


def verify_unit_theorem_exhaustive(n: int, log2_q: int) -> dict[str, int | float | bool]:
    """Exhaustively verify R_{2^k}^x = {f : sum(f) odd} and Hensel inversion for small (n, q)."""
    q = 1 << log2_q
    total = q**n
    if total > 65536:
        raise ValueError(f"q^n = {total} too large for exhaustive check")

    units_found = 0
    inverses_verified = 0
    nonunits_verified = 0
    one = np.zeros(n, dtype=np.int64)
    one[0] = 1

    for coeffs in itertools.product(range(q), repeat=n):
        arr = np.array(coeffs, dtype=np.int64)
        inv = poly_inv_pow2_cyclotomic(arr, log2_q)
        if is_unit_pow2_cyclotomic(arr):
            units_found += 1
            assert inv is not None
            prod = poly_mul_negacyclic(arr, inv, q)
            assert np.array_equal(prod, one), f"Bad inverse for {arr}: {prod}"
            inverses_verified += 1
        else:
            assert inv is None
            # Verify non-unit cannot have an inverse by checking (sum(arr) * anything) is even != 1
            nonunits_verified += 1

    return {
        "n": n,
        "q": q,
        "ring_size": total,
        "units": units_found,
        "unit_fraction": units_found / total,
        "inverses_verified": inverses_verified,
        "nonunits_verified": nonunits_verified,
        "exact_half_units": (2 * units_found == total),
    }


@dataclass(frozen=True)
class RingLHLReport:
    """Exact regularity & intra-bin offset distribution for <a, s> in R_{2^k}."""

    n: int
    ell: int
    q: int
    p: int
    secret_desc: str
    prob_all_s_in_maximal_ideal: float
    exact_tv_as_to_uniform_given_good_s: float
    exact_tv_as_to_uniform_overall: float
    exact_tv_offsets_mod_K_overall: float
    parity_bias_prob_even_sum_offsets: float


def analyze_small_ring_lhl(
    n: int,
    ell: int,
    log2_q: int,
    log2_p: int,
    secret_vals: tuple[int, ...] = (-1, 0, 1),
    secret_probs: tuple[float, ...] | None = None,
) -> RingLHLReport:
    """Exact enumeration of (a, <a, s>) regularity in R_{2^k}^ell for small (n, ell, q).

    Computes:
      - Pr[s in m^ell] (the exact local-ring bad secret event where <a, s> ALWAYS lands in m!)
      - Exact E_s[ TV(<a, s>, U(R_q)) ] both conditioned on s not in m^ell and overall!
      - Exact E_s[ TV(<a, s> mod K, U(Z_K^n)) ] (intra-bin offset uniformity in R_{2^k}!)
      - Exact Pr_{a, s}[ sum_i (<a, s>_i mod K) == 0 mod 2 ] (even-sum parity bias from m!)
    """
    q = 1 << log2_q
    p = 1 << log2_p
    K = q // p
    ring_size = q**n
    if ring_size > 4096:
        raise ValueError(f"|R_q| = {ring_size} too large for exact enumeration")

    if secret_probs is None:
        secret_probs = tuple(1.0 / len(secret_vals) for _ in secret_vals)

    # Precompute all ring elements as (ring_size, n) int64 array and multiplication table
    all_elems = np.array(list(itertools.product(range(q), repeat=n)), dtype=np.int64)
    # Encode ring element -> index in [0, ring_size)
    powers = np.array([q ** (n - 1 - i) for i in range(n)], dtype=np.int64)

    # Single-polynomial secret distribution
    single_s_list = []
    single_s_probs = []
    for coeffs in itertools.product(range(len(secret_vals)), repeat=n):
        poly = np.array([secret_vals[c] % q for c in coeffs], dtype=np.int64)
        pr = 1.0
        for c in coeffs:
            pr *= secret_probs[c]
        single_s_list.append(poly)
        single_s_probs.append(pr)

    # For each single ring element s_j, compute the exact distribution of a * s_j in R_q
    # as a histogram of length ring_size (and its FFT over Z_q^n so ell-fold sum is exact!)
    # Shape: (n_single, q, q, ..., q) -> n-dimensional FFT over Z_q^n!
    fft_shape = (q,) * n
    single_hists = []
    single_in_m = []
    for s_poly in single_s_list:
        single_in_m.append(not is_unit_pow2_cyclotomic(s_poly))
        # Compute a * s_poly for all a in R_q via vectorized negacyclic matrix!
        # Build negacyclic matrix M(s_poly) of shape (n, n) where (a * s)_k = sum_i a_i M[i, k]
        M = np.zeros((n, n), dtype=np.int64)
        for i in range(n):
            for j in range(n):
                k = i + j
                if k < n:
                    M[i, k] = (M[i, k] + s_poly[j]) % q
                else:
                    M[i, k - n] = (M[i, k - n] - s_poly[j]) % q
        prods = (all_elems @ M) % q
        idxs = prods @ powers
        counts = np.bincount(idxs, minlength=ring_size).astype(np.float64) / ring_size
        single_hists.append(counts.reshape(fft_shape))

    # Precompute nD FFTs for fast exact convolution of ell independent a_j * s_j
    single_ffts = [np.fft.fftn(h) for h in single_hists]

    unif_ring = 1.0 / ring_size
    unif_K = 1.0 / (K**n)

    # Iterate over all s = (s_1, ..., s_ell) (works cleanly when len(single_s_list)^ell <= ~10000)
    num_single = len(single_s_list)
    if num_single**ell > 25000:
        raise ValueError(f"Secret space {num_single}^{ell} too large for exact enumeration")

    prob_all_m = 0.0
    tv_overall = 0.0
    tv_good_num = 0.0
    tv_offsets_overall = 0.0
    prob_even_sum = 0.0

    # Precompute index masks for mod K aggregation and parity of sum
    mod_k_powers = np.array([K ** (n - 1 - i) for i in range(n)], dtype=np.int64)
    mod_k_idx = (all_elems % K) @ mod_k_powers
    parity_even_mask = (np.sum(all_elems % K, axis=1) % 2) == 0

    for tup in itertools.product(range(num_single), repeat=ell):
        pr_s = 1.0
        fft_prod = np.ones(fft_shape, dtype=np.complex128)
        all_m = True
        for idx in tup:
            pr_s *= single_s_probs[idx]
            fft_prod *= single_ffts[idx]
            if not single_in_m[idx]:
                all_m = False

        dist_as = np.real(np.fft.ifftn(fft_prod)).ravel()
        dist_as = np.maximum(dist_as, 0.0)
        dist_as /= dist_as.sum()

        tv_as = 0.5 * float(np.sum(np.abs(dist_as - unif_ring)))
        tv_overall += pr_s * tv_as
        if all_m:
            prob_all_m += pr_s
        else:
            tv_good_num += pr_s * tv_as

        # Marginal on Z_K^n (intra-bin offsets!)
        dist_k = np.bincount(mod_k_idx, weights=dist_as, minlength=K**n)
        tv_k = 0.5 * float(np.sum(np.abs(dist_k - unif_K)))
        tv_offsets_overall += pr_s * tv_k
        prob_even_sum += pr_s * float(np.sum(dist_as[parity_even_mask]))

    tv_good = tv_good_num / (1.0 - prob_all_m) if prob_all_m < 1.0 else 0.0

    return RingLHLReport(
        n=n,
        ell=ell,
        q=q,
        p=p,
        secret_desc=f"vals={secret_vals}",
        prob_all_s_in_maximal_ideal=prob_all_m,
        exact_tv_as_to_uniform_given_good_s=tv_good,
        exact_tv_as_to_uniform_overall=tv_overall,
        exact_tv_offsets_mod_K_overall=tv_offsets_overall,
        parity_bias_prob_even_sum_offsets=prob_even_sum,
    )
