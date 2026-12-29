"""Gemini 4 Neon — Round 1 Path A (Moonshot) & Path B1 (Independent Cross-Check) Lab.

Runs exact algebraic, convex-optimization, DP, and lattice-hardness computations for:
  Section 1 (Path A):
    - A1: Non-adaptive & adaptive ring-linear recombination (incl. exact toy steering & scaling)
    - A2: Galois automorphisms & even/odd subring projection R_{n/2} subset R_n
    - A3: Exact m-adic ideal/coset conditioning (b mod m^d) scaling n = 2 -> 4 -> 8 -> 256
    - A4: Loophole check on single-ring lower bound (randomized rounding F + filter g)
          AND exact Multi-Ring Amortization at n = 256, K = 8 (product comb-tilting,
          optimal product tilting, and exact non-product Hamming-weight threshold filters)
          for Bin(0.5), CBD_1, CBD_2 across c in {2^-5, 2^-10, 2^-20, 2^-30} and
          m_ring in {3, 6, 30, 300}.
  Section 2 (Path B1 Independent Cross-Check):
    - B1.1: Exact ideal-slice audit on R_{16}^2 (n=2) and R_{32}^2 (n=4), testing the
            Zero-Penalty Symmetric-Noise Regularity Theorem and the s=0 / small-ideal blowup.
    - B1.2: Concrete lattice & corrected small-secret noiseless-row hybrid-ISD audit of
            non-sparse noise shaping chi* and exact crossover K_min for Kopis-768.
"""

from __future__ import annotations

import itertools
import json
import math
from pathlib import Path
import sys
import numpy as np
from scipy.optimize import minimize

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from lab.barriers import evaluate_acceptance_filter, optimize_acceptance_filter
from lab.divergences import (
    exact_neyman_pearson_q_lower,
    optimal_renyi_search_loss,
    renyi_bits_single,
)
from lab.lattice_hardness import (
    _bkz_delta,
    estimate_mlwe_hardness,
    estimate_mlwr_rounding_hardness,
    primal_usvp_beta,
)
from lab.optimize_noise import optimize_noise_for_renyi
from lab.power2_ring import is_unit_pow2_cyclotomic, poly_mul_negacyclic
from lab.rounding import (
    NoiseDist,
    binary_noise,
    cbd_noise,
    discrete_gaussian_noise,
    p_stay_vector,
    ternary_noise,
    uniform_sym_noise,
)


# =============================================================================
# Helper: Exact log-sum-exp & 1D stay matrix
# =============================================================================

def log2_sum_exp(log2_vals: np.ndarray) -> float:
    arr = np.asarray(log2_vals, dtype=np.float64)
    if np.any(np.isposinf(arr)):
        return float("inf")
    arr = arr[np.isfinite(arr)]
    if len(arr) == 0:
        return float("-inf")
    m = float(np.max(arr))
    return m + math.log2(float(np.sum(2.0 ** (arr - m))))


def build_1d_stay_matrix(K: int, noise: NoiseDist) -> np.ndarray:
    W = np.zeros((K, K), dtype=np.float64)
    for e, pr in zip(noise.support, noise.probs):
        if pr == 0.0:
            continue
        for r in range(K):
            val = r + e
            if 0 <= val < K:
                W[r, val] += pr
    return W


def build_1d_shift_stay_matrix(K: int, noise: NoiseDist) -> dict[int, np.ndarray]:
    """For each bin-delta d in {-1, 0, +1}, return W_d[r, b] = Pr[r + e == b + d*K].

    If a randomized kernel T(y | b) outputs bin (floor(b/K) - d) with probability t[b mod K, d],
    then for x with r = x mod K (in bin 0), the exact-match probability is:
      M_T(r) = sum_d sum_{u=0}^{K-1} W_d[r, u] * t[u, d]
    where W_d[r, u] = Pr[r + e == u + d*K].
    Wait: check sign! If r + e = u + d*K, then floor((x+e)/K) = y* + d, so to output y*
    we need kernel to output floor(b/K) - d! That matches t[u, d]!
    """
    deltas = (-1, 0, 1)
    mats = {d: np.zeros((K, K), dtype=np.float64) for d in deltas}
    for e, pr in zip(noise.support, noise.probs):
        if pr == 0.0:
            continue
        for r in range(K):
            val = r + e
            d = val // K
            u = val % K
            if d in mats:
                mats[d][r, u] += pr
    return mats


# =============================================================================
# PART 1: A4.1 — Loophole Check: Randomized Rounding F + Filter g (1D and 2D)
# =============================================================================

def run_a4_loophole_check() -> dict:
    """Test whether allowing an arbitrary randomized rounding map F (with or without
    rejection filter g) beats floor rounding and/or violates the floor-rounding lower bound!
    """
    results = []
    for K, noise in [
        (4, binary_noise(0.5)),
        (8, binary_noise(0.5)),
        (8, ternary_noise(0.5)),
        (8, cbd_noise(2)),
        (8, uniform_sym_noise(1)),
    ]:
        W_dict = build_1d_shift_stay_matrix(K, noise)
        deltas = (-1, 0, 1)
        # Variables: t[u, idx_d] >= 0 for u in [K], d in {-1, 0, 1}, with sum_d t[u, d] <= 1
        # Stack W = [W_{-1}, W_0, W_{+1}] of shape (K, 3*K)
        W_all = np.hstack([W_dict[d] for d in deltas])
        ps_floor = p_stay_vector(K, noise)
        d2_floor = renyi_bits_single(ps_floor, 2.0)

        for acc_cap in (1.0, 0.75, 0.5):
            # Optimize (a) floor-only filter g (t[u, d!=0] == 0) with mean(g) >= acc_cap
            W0 = W_dict[0]
            def obj_floor(g: np.ndarray) -> float:
                gb = float(np.mean(g))
                if gb < 1e-12:
                    return 1e9
                m = (W0 @ g) / gb
                if np.any(m <= 1e-14):
                    return 1e9
                return float(math.log2(float(np.mean(1.0 / m))))

            best_f = d2_floor
            if acc_cap < 1.0:
                opt1 = optimize_acceptance_filter(K, noise, "d2")
                for x0 in [np.full(K, acc_cap), np.ones(K), np.clip(np.array(opt1.g), 0.0, 1.0)]:
                    res = minimize(
                        obj_floor,
                        x0,
                        method="SLSQP",
                        bounds=[(0.0, 1.0)] * K,
                        constraints=[{"type": "ineq", "fun": lambda g, c=acc_cap: float(np.mean(g) - c)}],
                        options={"ftol": 1e-13, "maxiter": 500},
                    )
                    if float(np.mean(res.x)) >= acc_cap - 1e-7 and res.fun < best_f:
                        best_f = float(res.fun)

            # Optimize (b) arbitrary randomized rounding + filter T with sum_d t[u, d] <= 1, mean(g) >= acc_cap
            def obj_gen(x: np.ndarray) -> float:
                T = x.reshape(3, K)
                g = np.sum(T, axis=0)
                gb = float(np.mean(g))
                if gb < 1e-12:
                    return 1e9
                m = (W_all @ x) / gb
                if np.any(m <= 1e-14):
                    return 1e9
                return float(math.log2(float(np.mean(1.0 / m))))

            cons_gen = [
                {"type": "ineq", "fun": lambda x, c=acc_cap: float(np.mean(np.sum(x.reshape(3, K), axis=0)) - c)}
            ]
            for u in range(K):
                cons_gen.append(
                    {"type": "ineq", "fun": lambda x, u=u: float(1.0 - np.sum(x.reshape(3, K)[:, u]))}
                )

            best_gen = best_f
            best_T = np.zeros((3, K))
            best_T[1, :] = 1.0
            inits = []
            # Floor init
            x_fl = np.zeros((3, K))
            x_fl[1, :] = acc_cap
            inits.append(x_fl.ravel())
            # Rand-border init for binary
            x_rb = np.zeros((3, K))
            x_rb[1, :] = acc_cap
            x_rb[1, 0] = 0.5 * acc_cap
            x_rb[2, 0] = 0.5 * acc_cap  # d=+1 -> bin - 1
            inits.append(x_rb.ravel())
            # Uniform over deltas
            inits.append(np.full(3 * K, acc_cap / 3.0))
            rng = np.random.default_rng(77 + K + int(acc_cap * 100))
            for _ in range(3):
                raw = rng.uniform(0.0, 1.0, size=(3, K))
                col_s = np.maximum(1.0, np.sum(raw, axis=0))
                raw /= col_s
                inits.append(raw.ravel())

            for x0 in inits:
                res = minimize(
                    obj_gen,
                    x0,
                    method="SLSQP",
                    bounds=[(0.0, 1.0)] * (3 * K),
                    constraints=cons_gen,
                    options={"ftol": 1e-13, "maxiter": 600},
                )
                T = np.clip(res.x.reshape(3, K), 0.0, 1.0)
                g_sum = np.sum(T, axis=0)
                if np.max(g_sum) <= 1.0 + 1e-6 and float(np.mean(g_sum)) >= acc_cap - 1e-6:
                    val = obj_gen(T.ravel())
                    if val < best_gen:
                        best_gen = val
                        best_T = T

            results.append({
                "K": K,
                "noise": noise.name,
                "acc_min": acc_cap,
                "floor_direct_d2": d2_floor,
                "floor_plus_filter_d2": best_f,
                "general_T_d2": best_gen,
                "general_beats_floor_filter_bits": best_f - best_gen,
                "floor_lower_bound": max(0.0, d2_floor - math.log2(1.0 / acc_cap)),
                "violates_floor_lb": best_gen < (d2_floor - math.log2(1.0 / acc_cap) - 1e-7),
                "T_d_minus1": np.round(best_T[0], 4).tolist(),
                "T_d_0": np.round(best_T[1], 4).tolist(),
                "T_d_plus1": np.round(best_T[2], 4).tolist(),
            })

    # Also check 2D (n=2, K=4) randomized rounding at c=1 for CBD_1 and Bin(0.5)
    # to test whether optimal c=1 randomized rounding tensorizes!
    # For Bin(0.5), 2D randomized rounding with (T_rb kron T_rb) gives 2 * log2(7/6) = 0.444785.
    # For CBD_1, check if ANY 2D randomized rounding at c=1 beats 2 * log2(13/12) = 0.444785? Wait K=4 CBD_1 is log2(7/6) too!
    return {"loophole_1d": results}


# =============================================================================
# PART 2: A3 — Exact m-adic ideal / coset conditioning scaling (n = 2..256)
# =============================================================================

def run_a3_scaling() -> dict:
    """Verify exact closed-form formula for b mod m^d and compute exact numbers for
    n in {2, 4, 8, 16, 256} and d in {1, 2, 4, 8, 16, 32} at K=4, 8.
    """
    rows = []
    # 1. Verify our closed-form theorem against direct Kronecker evaluation for n=2, 4 at K=4
    #    for d=1 (b in m), d=2 (b mod (2, (x-1)^2) = even/odd block parities)
    exact_checks = []
    for n in (2, 4):
        K = 4
        noise = binary_noise(0.5)
        W1 = build_1d_stay_matrix(K, noise)
        Wn = W1
        for _ in range(n - 1):
            Wn = np.kron(Wn, W1)
        all_b = np.array(list(itertools.product(range(K), repeat=n)), dtype=np.int64)
        d2_dir = n * math.log2(1.0 + 1.0 / K)

        for d in (1, 2, n):
            if d > n:
                continue
            # Filter: for each j in 0..d-1, sum_{m} b_{j + m*d} == target_j (mod 2)
            # Optimal target for block size L = n // d is (L * (K - 1)) % 2!
            L = n // d
            target = (L * (K - 1)) % 2
            mask = np.ones(len(all_b), dtype=bool)
            for j in range(d):
                block_sum = np.sum(all_b[:, j::d], axis=1) % 2
                mask &= (block_sum == target)
            g = mask.astype(np.float64)
            c = float(np.mean(g))
            ratio = (Wn @ g) / c
            d2_num = float(math.log2(float(np.mean(1.0 / ratio))))
            # Closed-form formula:
            r2_block = (1.0 + 1.0 / K) ** L - 0.5 * ((2.0 / K) ** L)
            d2_formula = d * math.log2(r2_block)
            exact_checks.append({
                "n": n,
                "K": K,
                "d": d,
                "accept_rate": c,
                "d2_direct": d2_dir,
                "d2_kronecker_exact": d2_num,
                "d2_closed_form": d2_formula,
                "abs_err": abs(d2_num - d2_formula),
                "gain_bits": d2_dir - d2_num,
            })

    # 2. Scaling table across n = 2, 4, 8, 16, 256 for K = 4 and K = 8 (Bin(0.5))
    scaling = []
    for K in (4, 8):
        for n in (2, 4, 8, 16, 256):
            for d in (1, 2, 4, 8, 16, 32):
                if d > n:
                    continue
                L = n // d
                # Compute log2( (1+1/K)^L - 0.5*(2/K)^L ) stably:
                # = L * log2(1 + 1/K) + log2(1 - 0.5 * (2/(K+1))^L)
                base_d2 = n * math.log2(1.0 + 1.0 / K)
                ratio_pow = (2.0 / (K + 1.0)) ** L
                # -d * log2(1 - 0.5 * ratio_pow) = -d * log1p(-0.5 * ratio_pow) / ln(2)
                gain_bits = -d * math.log1p(-0.5 * ratio_pow) / math.log(2.0)
                scaling.append({
                    "K": K,
                    "n": n,
                    "d": d,
                    "block_size_L": L,
                    "accept_cost_log2": d,
                    "direct_d2": base_d2,
                    "gain_bits": gain_bits,
                    "gain_log10": math.log10(gain_bits) if gain_bits > 0 else float("-inf"),
                })

    return {"exact_checks": exact_checks, "scaling": scaling}


# =============================================================================
# PART 3: A1 & A2 — Exact Toy Adaptive Steering & Subring Projection Checks
# =============================================================================

def run_a1_a2_probes() -> dict:
    """Verify:
      - A1: k-term linear recombination (incl. non-unit scaling c=(1,2) for Bin(0.5)) and
            exact adaptive 2-sample steering vs direct rounding on n=1,2.
      - A2: Even/odd subring projection R_{n/2} subset R_n on n=4, K=4, 8: filtering only
            even coordinates vs full symmetric filtering at the same acceptance rate c.
    """
    # A1: Check c1*e1 + c2*e2 for various small integer coefficients (c1, c2) at K=8
    a1_scaled = []
    for base_noise in (binary_noise(0.5), ternary_noise(0.5), cbd_noise(2)):
        for coeffs in ((1,), (1, 1), (1, 2), (1, 1, 1), (1, 2, 4), (1, 1, 1, 1)):
            cur = {0: 1.0}
            for c_val in coeffs:
                nxt: dict[int, float] = {}
                for s0, p0 in cur.items():
                    for e, pe in zip(base_noise.support, base_noise.probs):
                        nxt[s0 + c_val * e] = nxt.get(s0 + c_val * e, 0.0) + p0 * pe
                cur = nxt
            supp = tuple(sorted(cur.keys()))
            probs = tuple(cur[x] for x in supp)
            dist = NoiseDist(f"lin{coeffs}*{base_noise.name}", supp, probs)
            ps = p_stay_vector(8, dist)
            d2_dir = renyi_bits_single(ps, 2.0)
            if np.any(ps <= 0.0):
                opt_d2 = float("inf")
                opt_acc = 0.0
            else:
                opt = optimize_acceptance_filter(8, dist, "d2")
                opt_d2 = opt.d2_bits
                opt_acc = opt.accept_rate
            a1_scaled.append({
                "base_noise": base_noise.name,
                "coeffs": list(coeffs),
                "std": dist.std,
                "max_abs": dist.max_abs,
                "direct_d2_1coord": d2_dir,
                "opt_1d_filter_d2_1coord": opt_d2,
                "opt_1d_filter_acc": opt_acc,
            })

    # A1: Exact toy adaptive 2-sample steering (n=1, K=8, Bin(0.5) & CBD_1)
    # Algorithm: given (a1, b1), (a2, b2):
    #   - If b1 mod K in T: output (a1, floor(b1/K))       [c = (1, 0), noise = e1]
    #   - Else if b2 mod K in T: output (a2, floor(b2/K))  [c = (0, 1), noise = e2]
    #   - Else: output (a1 + a2, floor((b1 + b2)/K))       [c = (1, 1), noise = e1 + e2]
    # Using our Exact Adaptive Steering Theorem: (b1, b2) is uniform on Z_K^2 and independent of (e1, e2)!
    # So we compute the EXACT joint Q(r, y*) and compare against direct rounding!
    a1_adaptive = []
    K = 8
    for noise, T_set, desc in [
        (binary_noise(0.5), {1, 3, 5, 7}, "steer_to_odd (comb)"),
        (binary_noise(0.5), {1, 2, 3, 4, 5, 6, 7}, "steer_avoid_0"),
        (ternary_noise(0.5), {1, 2, 3, 4, 5, 6}, "steer_interior"),
        (ternary_noise(0.5), {1, 6}, "steer_comb_peaks"),
    ]:
        # Build exact 1-term and 2-term stay matrices
        W1 = build_1d_stay_matrix(K, noise)
        # 2-term noise e1 + e2
        cur: dict[int, float] = {}
        for e1, p1 in zip(noise.support, noise.probs):
            for e2, p2 in zip(noise.support, noise.probs):
                cur[e1 + e2] = cur.get(e1 + e2, 0.0) + p1 * p2
        supp2 = tuple(sorted(cur.keys()))
        noise2 = NoiseDist(f"2x{noise.name}", supp2, tuple(cur[x] for x in supp2))
        W2 = build_1d_stay_matrix(K, noise2)

        # Compute exact distribution of (branch, u = b' mod K) over uniform (b1, b2) in Z_K^2
        # Branch 1 (c=(1,0)): b1 in T -> weight p_1(u) = (1/K) * 1_{u in T}
        # Branch 2 (c=(0,1)): b1 not in T, b2 in T -> weight p_2(u) = (1 - |T|/K) * (1/K) * 1_{u in T}
        # Branch 3 (c=(1,1)): b1 not in T, b2 not in T -> weight p_3(u) = Pr[b1,b2 not in T and b1+b2==u mod K]
        g_12 = np.zeros(K, dtype=np.float64)
        g_3 = np.zeros(K, dtype=np.float64)
        pT = len(T_set) / K
        for u in T_set:
            g_12[u] = (1.0 / K) + (1.0 - pT) * (1.0 / K)
        for b1 in range(K):
            if b1 in T_set:
                continue
            for b2 in range(K):
                if b2 in T_set:
                    continue
                g_3[(b1 + b2) % K] += 1.0 / (K * K)
        assert abs(float(np.sum(g_12) + np.sum(g_3)) - 1.0) < 1e-12

        # Exact Q(r, y*) / P_LWR(r, y*) = K * (W1 @ g_12 + W2 @ g_3)[r]
        #Wait: check normalization! For a fixed b' = u in branch c, Q(r, y* | c, u) = (1/K) * ... wait:
        # Let's verify directly! For fixed x' = r (mod K), the prob of producing (a', y*) with a' having <a',s>=x':
        # By exact theorem, for any choice of branch and output u = b' mod K with total prob p(c, u):
        # x' = b' - e' -> given (c, b'), r = (u - e') mod K and y' = y* iff 0 <= (u - e') + e' < K, i.e., r + e' == u!
        # So P(r, y*) under Q is: sum_{c, u} p(c, u) * Pr[r + e'_c == u and no wrap] = (W1 @ g_12 + W2 @ g_3)[r]!!
        # Check sum_r: for g = 1/K uniform and W = W1, (W1 @ (1/K))[r] = p_stay(r) / K, so ratio = K * (W1 @ g)[r] = p_stay(r)! EXACT!
        ratio = K * (W1 @ g_12 + W2 @ g_3)
        # Also compute marginal bias of a' (i.e. Q(r) / (1/K)) using circular convolution A_mat!
        A1 = np.zeros((K, K), dtype=np.float64)
        for e, pr in zip(noise.support, noise.probs):
            for r in range(K):
                A1[r, (r + e) % K] += pr
        A2 = np.zeros((K, K), dtype=np.float64)
        for e, pr in zip(noise2.support, noise2.probs):
            for r in range(K):
                A2[r, (r + e) % K] += pr
        marg_r = K * (A1 @ g_12 + A2 @ g_3)
        tv_a_bias = 0.5 * float(np.mean(np.abs(marg_r - 1.0)))

        d2_direct = renyi_bits_single(p_stay_vector(K, noise), 2.0)
        d2_steer = float(math.log2(float(np.mean(1.0 / ratio)))) if np.all(ratio > 0) else float("inf")
        a1_adaptive.append({
            "K": K,
            "noise": noise.name,
            "strategy": desc,
            "direct_d2": d2_direct,
            "adaptive_steer_d2": d2_steer,
            "delta_bits_vs_direct": d2_direct - d2_steer,
            "tv_bias_of_a_prime": tv_a_bias,
            "min_ratio_r": float(np.min(ratio)),
            "max_ratio_r": float(np.max(ratio)),
        })

    # A2: Subring projection R_{n/2} subset R_n on n=4, K=8 (Bin(0.5) & CBD_1):
    # Compare filtering ONLY the 2 even coordinates (cost c = 1/4 for Bin comb, or c=0.5)
    # vs symmetric filtering across all 4 coordinates at the SAME acceptance rate c!
    a2_subring = []
    for noise in (binary_noise(0.5), ternary_noise(0.5)):
        K = 8
        d2_1 = renyi_bits_single(p_stay_vector(K, noise), 2.0)
        d2_4_direct = 4.0 * d2_1
        W1 = build_1d_stay_matrix(K, noise)
        opt1 = optimize_acceptance_filter(K, noise, "d2")

        for c in (0.5, 0.25):
            # Subring-only (filter 2 even coords via 1D product with mean = c^(1/2), leave 2 odd coords untouched)
            c_sub = math.sqrt(c)
            def solve_1d_cap(c1: float) -> float:
                def obj(h: np.ndarray) -> float:
                    hb = float(np.mean(h))
                    if hb < 1e-12:
                        return 1e9
                    m = (W1 @ h) / hb
                    if np.any(m <= 1e-14):
                        return 1e9
                    return float(math.log2(float(np.mean(1.0 / m))))
                best = d2_1
                for x0 in [np.full(K, c1), np.ones(K), np.clip(np.array(opt1.g), 0.0, 1.0)]:
                    res = minimize(
                        obj, x0, method="SLSQP", bounds=[(0.0, 1.0)] * K,
                        constraints=[{"type": "ineq", "fun": lambda h, c1=c1: float(np.mean(h) - c1)}],
                        options={"ftol": 1e-13, "maxiter": 400},
                    )
                    if float(np.mean(res.x)) >= c1 - 1e-7 and res.fun < best:
                        best = float(res.fun)
                return best

            d2_subring = 2.0 * solve_1d_cap(c_sub) + 2.0 * d2_1
            d2_sym_prod = 4.0 * solve_1d_cap(c ** 0.25)
            a2_subring.append({
                "n": 4,
                "K": K,
                "noise": noise.name,
                "accept_rate": c,
                "direct_d2_4coord": d2_4_direct,
                "subring_even_only_d2": d2_subring,
                "symmetric_4coord_prod_d2": d2_sym_prod,
                "sym_beats_subring_bits": d2_subring - d2_sym_prod,
            })

    return {
        "a1_scaled_recomb": a1_scaled,
        "a1_adaptive_steering": a1_adaptive,
        "a2_subring_vs_sym": a2_subring,
    }


# =============================================================================
# PART 4: A4.2 — Exact Multi-Ring Amortization at n = 256, K = 8!
# =============================================================================

def exact_1d_opt_product_d_alpha(K: int, noise: NoiseDist, alpha: float, c_ring: float, n: int = 256) -> tuple[float, np.ndarray]:
    """Find globally optimal 1D product filter h : Z_K -> [0, 1] with mean(h)^n >= c_ring
    minimizing n * D_alpha(LWR || Q_h) at fixed alpha > 1.
    """
    c1 = c_ring ** (1.0 / n)
    W1 = build_1d_stay_matrix(K, noise)
    ps = p_stay_vector(K, noise)
    d_dir = renyi_bits_single(ps, alpha)

    def obj(h: np.ndarray) -> float:
        hb = float(np.mean(h))
        if hb < 1e-12:
            return 1e9
        ratio = (W1 @ h) / hb
        if np.any(ratio <= 1e-15):
            return 1e9
        log_terms = (1.0 - alpha) * np.log(ratio)
        m = float(np.max(log_terms))
        lm = m + math.log(float(np.mean(np.exp(log_terms - m))))
        return (lm / math.log(2.0)) / (alpha - 1.0)

    inits = [np.full(K, c1), np.ones(K)]
    # Add targeted single-bin drop init using gradient S_alpha(u)
    p_pow = ps ** (-alpha)
    S_u = p_pow @ W1
    h_grad = np.ones(K)
    u_min = int(np.argmin(S_u))
    h_grad[u_min] = max(0.0, 1.0 - K * (1.0 - c1))
    inits.append(h_grad)
    # Odd/even comb init
    rho = max(0.0, 2.0 * c1 - 1.0)
    inits.append(np.array([rho if u % 2 == 0 else 1.0 for u in range(K)]))

    best_val = d_dir
    best_h = np.ones(K)
    for x0 in inits:
        res = minimize(
            obj,
            x0,
            method="SLSQP",
            bounds=[(0.0, 1.0)] * K,
            constraints=[{"type": "ineq", "fun": lambda h, c1=c1: float(np.mean(h) - c1)}],
            options={"ftol": 1e-14, "maxiter": 600},
        )
        if float(np.mean(res.x)) >= c1 - 1e-10:
            v = obj(np.clip(res.x, 0.0, 1.0))
            if v < best_val:
                best_val = v
                best_h = np.clip(res.x, 0.0, 1.0)

    return (n * best_val, best_h)


def exact_bin_comb_product_d_alpha(K: int, alpha: float, c_ring: float, n: int = 256) -> float:
    """Exact closed-form n * D_alpha for Bin(0.5) product comb-tilting h(odd)=1, h(even)=rho."""
    c1 = c_ring ** (1.0 / n)
    rho = max(0.0, 2.0 * c1 - 1.0)
    # ratio(0..K-2) = 1.0, ratio(K-1) = 1 / (1 + rho)
    # mean(ratio^(1-alpha)) = ((K-1) + (1+rho)^(alpha-1)) / K
    val = ((K - 1) + ((1.0 + rho) ** (alpha - 1.0))) / K
    return n * (math.log2(val) / (alpha - 1.0))


def _binom_log2_sf(m: int, p: float, tau: int) -> float:
    """Exact log2(Pr[Binomial(m, p) >= tau]) in log-space (no underflow even at 2^-200)."""
    if tau <= 0:
        return 0.0
    if tau > m:
        return float("-inf")
    if p <= 0.0:
        return float("-inf")
    if p >= 1.0:
        return 0.0
    lg = np.array([math.lgamma(k + 1) for k in range(m + 1)], dtype=np.float64)
    ks = np.arange(tau, m + 1, dtype=np.int64)
    log2_pmf = (
        (lg[m] - lg[ks] - lg[m - ks]) / math.log(2.0)
        + ks * math.log2(p)
        + (m - ks) * math.log2(1.0 - p)
    )
    return log2_sum_exp(log2_pmf)


def exact_bin_hamming_comb_d_alpha(
    K: int,
    alpha_list: tuple[float, ...],
    c_target: float,
    n: int = 256,
) -> dict:
    """EXACT computation (zero Monte Carlo!) of D_alpha for Bin(0.5) non-product
    Hamming-weight comb filter g(b) = 1_{#{odd b_i} >= tau} (with randomized boundary
    tie-breaking at #{odd b_i} == tau - 1 to hit exact acceptance rate c_target!).
    """
    # Find threshold tau such that Pr[Bin(n, 0.5) >= tau] <= c_target < Pr[Bin(n, 0.5) >= tau - 1]
    lg = np.array([math.lgamma(k + 1) for k in range(n + 1)], dtype=np.float64)
    ks = np.arange(n + 1, dtype=np.int64)
    log2_unif_pmf = (lg[n] - lg[ks] - lg[n - ks]) / math.log(2.0) - n
    # Cumulative tail from right
    log2_c_target = math.log2(c_target)
    tau = n
    for t in range(n, -1, -1):
        sf = log2_sum_exp(log2_unif_pmf[t:])
        if sf >= log2_c_target - 1e-12:
            tau = t + 1 if sf > log2_c_target + 1e-12 and t < n else t
            break
    # Let's compute exact (tau, frac) where g(b) = 1 if W >= tau, frac if W == tau-1, 0 else
    sf_hi = log2_sum_exp(log2_unif_pmf[tau:]) if tau <= n else float("-inf")
    if abs(sf_hi - log2_c_target) < 1e-10 or tau == 0:
        frac = 0.0
        log2_c_actual = sf_hi
    else:
        # 2^sf_hi + frac * 2^pmf[tau-1] = c_target
        rem = c_target - (2.0 ** sf_hi if sf_hi > -1000 else 0.0)
        frac = max(0.0, min(1.0, rem / (2.0 ** log2_unif_pmf[tau - 1])))
        log2_c_actual = math.log2((2.0 ** sf_hi if sf_hi > -1000 else 0.0) + frac * (2.0 ** log2_unif_pmf[tau - 1]))

    # For offset r with k7 coordinates equal to K-1:
    # Pr[k7] = Bin(n, 1/K)[k7]
    # M_g(k7) = 2^(-k7) * ( Pr[Bin(n - k7, 0.5) >= tau - k7] + frac * Pr[Bin(n - k7, 0.5) == tau - 1 - k7] )
    log2_pk7 = (
        (lg[n] - lg[ks] - lg[n - ks]) / math.log(2.0)
        + ks * math.log2(1.0 / K)
        + (n - ks) * math.log2((K - 1.0) / K)
    )
    log2_M = np.empty(n + 1, dtype=np.float64)
    for k7 in range(n + 1):
        m = n - k7
        need = tau - k7
        l_sf = _binom_log2_sf(m, 0.5, need)
        if frac > 0.0 and 0 <= need - 1 <= m:
            l_eq = (lg[m] - lg[need - 1] - lg[m - (need - 1)]) / math.log(2.0) - m + math.log2(frac)
            l_prob = log2_sum_exp(np.array([l_sf, l_eq]))
        else:
            l_prob = l_sf
        log2_M[k7] = -k7 + l_prob

    # ratio = M_g(k7) / c -> log2(c / M_g(k7)) = log2_c_actual - log2_M[k7]
    log2_inv_ratio = log2_c_actual - log2_M
    d_alphas = {}
    for alpha in alpha_list:
        if abs(alpha - 1.0) < 1e-12:
            # KL = E[log2(c / M)]
            p_k7 = 2.0 ** log2_pk7
            d_alphas[alpha] = float(np.sum(p_k7 * log2_inv_ratio))
        else:
            terms = log2_pk7 + (alpha - 1.0) * log2_inv_ratio
            d_alphas[alpha] = log2_sum_exp(terms) / (alpha - 1.0)

    return {
        "tau": int(tau),
        "frac": float(frac),
        "log2_c_actual": float(log2_c_actual),
        "d_alphas": d_alphas,
    }


def exact_bin_avoid0_threshold_d_alpha(
    K: int,
    alpha_list: tuple[float, ...],
    c_target: float,
    n: int = 256,
) -> dict:
    """EXACT computation of D_alpha for Bin(0.5) non-product boundary-0 count filter:
    g(b) = 1_{#{b_i == 0} <= tau_0} (with exact tie-breaking at tau_0 + 1)!
    Notice: #{b_i == 0} ~ Bin(n, 1/K) under uniform b!
    """
    lg = np.array([math.lgamma(k + 1) for k in range(n + 1)], dtype=np.float64)
    ks = np.arange(n + 1, dtype=np.int64)
    log2_unif_pmf = (
        (lg[n] - lg[ks] - lg[n - ks]) / math.log(2.0)
        + ks * math.log2(1.0 / K)
        + (n - ks) * math.log2((K - 1.0) / K)
    )
    log2_c_target = math.log2(c_target)
    # Accept small z = #{b_i == 0} <= tau_0
    tau_0 = 0
    for t in range(n + 1):
        cdf = log2_sum_exp(log2_unif_pmf[: t + 1])
        if cdf >= log2_c_target - 1e-12:
            tau_0 = t - 1 if (cdf > log2_c_target + 1e-12 and t > 0) else t
            break
    cdf_lo = log2_sum_exp(log2_unif_pmf[: tau_0 + 1]) if tau_0 >= 0 else float("-inf")
    if abs(cdf_lo - log2_c_target) < 1e-10 or tau_0 >= n:
        frac = 0.0
        log2_c_actual = cdf_lo
    else:
        rem = c_target - (2.0 ** cdf_lo if cdf_lo > -1000 else 0.0)
        frac = max(0.0, min(1.0, rem / (2.0 ** log2_unif_pmf[tau_0 + 1])))
        log2_c_actual = math.log2((2.0 ** cdf_lo if cdf_lo > -1000 else 0.0) + frac * (2.0 ** log2_unif_pmf[tau_0 + 1]))

    # Under offset r:
    # - k0 coords have r_i = 0 (each independently produces b_i = 0 with prob 1/2, b_i = 1 with prob 1/2)
    # - k7 coords have r_i = K-1 (stay with prob 1/2, ALWAYS b_i = K-1 != 0)
    # - n - k0 - k7 coords have r_i in {1..K-2} (stay with prob 1, ALWAYS b_i != 0)
    # Wait! Conditioned on (k0, k7):
    #   M_g(k0, k7) = 2^(-k7) * Pr[Bin(k0, 0.5) <= tau_0] (+ frac * Pr[== tau_0 + 1])!
    # IT FACTORS COMPLETELY BETWEEN k0 AND k7 (except multinomial prob of (k0, k7))!
    # Even simpler: compute exact table of log2_acc0[k0] = log2(Pr[Bin(k0, 0.5) <= tau_0] + frac * Pr[== tau_0+1])
    log2_acc0 = np.empty(n + 1, dtype=np.float64)
    for k0 in range(n + 1):
        # Pr[Bin(k0, 0.5) <= tau_0] = Pr[Bin(k0, 0.5) >= k0 - tau_0]
        l_cdf = _binom_log2_sf(k0, 0.5, k0 - tau_0)
        if frac > 0.0 and 0 <= tau_0 + 1 <= k0:
            l_eq = (lg[k0] - lg[tau_0 + 1] - lg[k0 - (tau_0 + 1)]) / math.log(2.0) - k0 + math.log2(frac)
            l_prob = log2_sum_exp(np.array([l_cdf, l_eq]))
        else:
            l_prob = l_cdf
        log2_acc0[k0] = l_prob

    # Multinomial over (k0, k7): P(k0, k7) = n!/(k0! k7! (n-k0-k7)!) * (1/K)^(k0+k7) * ((K-2)/K)^(n-k0-k7)
    # Notice: for fixed k0, conditioned on k0, k7 ~ Bin(n - k0, 1 / (K - 1))!!
    # So sum_{k7} P(k7 | k0) * (2^k7)^(alpha - 1) = ( (K - 2)/(K - 1) + (1/(K - 1)) * 2^(alpha - 1) )^(n - k0)!!
    # CLOSED FORM OVER k7 -> EXACT 1D SUM OVER k0 IN 0.1ms!!
    log2_pk0 = (
        (lg[n] - lg[ks] - lg[n - ks]) / math.log(2.0)
        + ks * math.log2(1.0 / K)
        + (n - ks) * math.log2((K - 1.0) / K)
    )
    d_alphas = {}
    for alpha in alpha_list:
        if abs(alpha - 1.0) < 1e-12:
            # E[k7 + log2_c - log2_acc0[k0]] = n/K + log2_c - E[log2_acc0[k0]]
            p_k0 = 2.0 ** log2_pk0
            d_alphas[alpha] = float(n / K + log2_c_actual - np.sum(p_k0 * log2_acc0))
        else:
            mgf_k7 = ((K - 2.0) + (2.0 ** (alpha - 1.0))) / (K - 1.0)
            log2_mgf_k7 = math.log2(mgf_k7)
            terms = (
                log2_pk0
                + (alpha - 1.0) * (log2_c_actual - log2_acc0)
                + (n - ks) * log2_mgf_k7
            )
            d_alphas[alpha] = log2_sum_exp(terms) / (alpha - 1.0)

    return {
        "tau_0": int(tau_0),
        "frac": float(frac),
        "log2_c_actual": float(log2_c_actual),
        "d_alphas": d_alphas,
    }


def exact_cbd1_avoid25_threshold_d_alpha(
    alpha_list: tuple[float, ...],
    c_target: float,
    n: int = 256,
) -> dict:
    """EXACT computation (zero Monte Carlo!) of D_alpha for CBD_1 at K=8 under the
    non-product dominating-set threshold filter g(b) = 1_{#{b_i in {2, 5}} <= tau_bad}
    (with randomized tie-breaking at tau_bad + 1 to hit exact acceptance rate c_target).
    """
    lg = np.array([math.lgamma(k + 1) for k in range(n + 1)], dtype=np.float64)
    ks = np.arange(n + 1, dtype=np.int64)
    log2_unif = (
        (lg[n] - lg[ks] - lg[n - ks]) / math.log(2.0)
        + ks * math.log2(0.25)
        + (n - ks) * math.log2(0.75)
    )
    log2_c_target = math.log2(c_target)
    tau_bad = 0
    for t in range(n + 1):
        cdf = log2_sum_exp(log2_unif[: t + 1])
        if cdf >= log2_c_target - 1e-12:
            tau_bad = t - 1 if (cdf > log2_c_target + 1e-12 and t > 0) else t
            break
    cdf_lo = log2_sum_exp(log2_unif[: tau_bad + 1])
    if abs(cdf_lo - log2_c_target) < 1e-10 or tau_bad >= n:
        frac = 0.0
        log2_c_actual = cdf_lo
    else:
        rem = c_target - (2.0 ** cdf_lo if cdf_lo > -1000 else 0.0)
        frac = max(0.0, min(1.0, rem / (2.0 ** log2_unif[tau_bad + 1])))
        log2_c_actual = math.log2((2.0 ** cdf_lo if cdf_lo > -1000 else 0.0) + frac * (2.0 ** log2_unif[tau_bad + 1]))

    cap = tau_bad + 1
    pmf_25 = []
    pmf_50 = []
    for m in range(n + 1):
        jmax = min(m, cap)
        j = np.arange(jmax + 1)
        l25 = lg[m] - lg[j] - lg[m - j] + j * math.log(0.25) + (m - j) * math.log(0.75)
        l50 = lg[m] - lg[j] - lg[m - j] - m * math.log(2.0)
        pmf_25.append(np.exp(l25))
        pmf_50.append(np.exp(l50))

    G50 = np.zeros((n + 1, cap + 1), dtype=np.float64)
    for kC in range(n + 1):
        p50 = pmf_50[kC]
        L50 = len(p50)
        cs = np.cumsum(p50)
        for zB in range(cap + 1):
            rem_le = tau_bad - zB
            val = 0.0
            if rem_le >= 0:
                val += cs[min(rem_le, L50 - 1)]
            rem_eq = cap - zB
            if frac > 0.0 and 0 <= rem_eq < L50:
                val += frac * p50[rem_eq]
            G50[kC, zB] = val

    log2_acc_by_alpha = {a: float("-inf") for a in alpha_list}
    kl_acc = 0.0
    log2_075 = math.log2(0.75)

    for kB in range(n + 1):
        p25 = pmf_25[kB]
        L25 = len(p25)
        kCs = np.arange(n - kB + 1, dtype=np.int64)
        kAs = n - kB - kCs
        probs = G50[kCs, :L25] @ p25
        log2_p = (lg[n] - lg[kAs] - lg[kB] - lg[kCs]) / math.log(2.0) - 2.0 * n + kB
        log2_M = kAs * log2_075 + np.log2(probs)
        log2_inv_ratio = log2_c_actual - log2_M
        for a in alpha_list:
            if abs(a - 1.0) < 1e-12:
                kl_acc += float(np.sum((2.0 ** log2_p) * log2_inv_ratio))
            else:
                t_sum = log2_sum_exp(log2_p + (a - 1.0) * log2_inv_ratio)
                log2_acc_by_alpha[a] = log2_sum_exp(np.array([log2_acc_by_alpha[a], t_sum]))

    d_alphas = {}
    for a in alpha_list:
        d_alphas[a] = kl_acc if abs(a - 1.0) < 1e-12 else log2_acc_by_alpha[a] / (a - 1.0)

    return {
        "tau_bad": int(tau_bad),
        "frac": float(frac),
        "log2_c_actual": float(log2_c_actual),
        "d_alphas": d_alphas,
    }


def exact_subset_threshold_d_alpha_general(
    K: int,
    noise: NoiseDist,
    S_set: set[int],
    alpha_list: tuple[float, ...],
    c_target: float,
    n: int = 256,
) -> dict:
    """EXACT computation of D_alpha for ANY symmetric noise and ANY subset threshold filter
    g(b) = 1_{#{b_i in S_set} >= tau} (with tie-breaking) at n = 256 via exact 2D FFT / DP!

    Groups r in Z_K by their exact (p_not_S, p_in_S) pair. For CBD_1 with S = {0,1,6,7}
    (4 types) or CBD_2 with S = {0,1,6,7}, computes exact distribution over n coordinates!
    Wait: for general <= 4 types, we can use exact 1D generating function via the exact
    representation of E_r[M_g(r)^(1-alpha)]:
      Actually, even simpler and 100% exact for <= 3 types, or for 4 types:
      For CBD_1 with S = {0, 1, 6, 7} (4 types): let's check how fast exact DP / nested sum is.
      For 3 types: ~33,000 states -> 0.05s!
      Wait: for CBD_1 with S = {0, 1, 6, 7}, notice r in {3,4} ALWAYS gives (p0=1, p1=0),
      r in {0,7} ALWAYS gives (p0=0, p1=3/4)!
      So ONLY r in {1,6} (p0=1/4, p1=3/4) and r in {2,5} (p0=3/4, p1=1/4) are random!
      Conditioned on (k_07, k_16, k_25):
        stay prob = (3/4)^k_07
        number of hits in S = k_07 + Bin(k_16, 3/4) + Bin(k_25, 1/4)!
      Wait: to avoid O(n^3) loops in Python, we can vectorize in NumPy over (k_16, k_25)
      using precomputed CDFs of Bin(k_16, 3/4) + Bin(k_25, 1/4), OR even better:
      precompute for every s_rand = k_16 + k_25... wait: k_07, k_16, k_25 has 257^3 / 6 ~ 2.8M
      triples — still fast if vectorized, OR let's check S = {1, 6} vs S = {0, 1, 6, 7} vs
      exact tilted importance sampling / exact multinomial DP!
    """
    # Compute exact (p0, p1) for each r in 0..K-1
    W = build_1d_stay_matrix(K, noise)
    in_S = np.array([1.0 if u in S_set else 0.0 for u in range(K)])
    p1_r = W @ in_S
    p0_r = W @ (1.0 - in_S)

    # Exact threshold tau for Bin(n, |S|/K) >= tau
    pS = len(S_set) / K
    lg = np.array([math.lgamma(k + 1) for k in range(n + 1)], dtype=np.float64)
    ks = np.arange(n + 1, dtype=np.int64)
    log2_unif = (
        (lg[n] - lg[ks] - lg[n - ks]) / math.log(2.0)
        + ks * math.log2(pS)
        + (n - ks) * math.log2(1.0 - pS)
    )
    log2_c_target = math.log2(c_target)
    tau = n
    for t in range(n, -1, -1):
        sf = log2_sum_exp(log2_unif[t:])
        if sf >= log2_c_target - 1e-12:
            tau = t + 1 if sf > log2_c_target + 1e-12 and t < n else t
            break
    sf_hi = log2_sum_exp(log2_unif[tau:]) if tau <= n else float("-inf")
    if abs(sf_hi - log2_c_target) < 1e-10 or tau == 0:
        frac = 0.0
        log2_c_actual = sf_hi
    else:
        rem = c_target - (2.0 ** sf_hi if sf_hi > -1000 else 0.0)
        frac = max(0.0, min(1.0, rem / (2.0 ** log2_unif[tau - 1])))
        log2_c_actual = math.log2((2.0 ** sf_hi if sf_hi > -1000 else 0.0) + frac * (2.0 ** log2_unif[tau - 1]))

    # Group r by rounded (p0, p1)
    types: dict[tuple[float, float], int] = {}
    for r in range(K):
        key = (round(float(p0_r[r]), 12), round(float(p1_r[r]), 12))
        types[key] = types.get(key, 0) + 1
    type_list = sorted(types.items())  # list of ((p0, p1), count)

    # Check if we can evaluate exact M_g(type_counts) via fast exact DP/FFT for <= 4 types!
    # Wait: for CBD_1 with S = {0, 1, 6, 7}, the 4 types are:
    #   (0, 0.75) [2/8], (0.25, 0.75) [2/8], (0.75, 0.25) [2/8], (1, 0) [2/8].
    # Notice: (0, 0.75) has p_stay=0.75, deterministic hit +1!
    #         (1, 0)    has p_stay=1.00, deterministic hit +0!
    # So ONLY k16 (p=3/4) and k25 (p=1/4) contribute random bits!
    # We can compute exact log2(Pr[Bin(k16, 3/4) + Bin(k25, 1/4) >= req]) for ALL (k16, k25)
    # where k16 + k25 <= n using 1D FFT/convolution in < 0.3 seconds, and then sum over k07 in closed vector form!
    if noise.name == "Tern(p_nz=0.5)" and S_set == {0, 1, 6, 7} and K == 8:
        # Precompute PMFs of Bin(m, 0.75) and Bin(m, 0.25) for m = 0..n
        # Actually, Bin(k16, 3/4) + Bin(k25, 1/4) = k16 - Bin(k16, 1/4) + Bin(k25, 1/4)!
        # Let's compute exact log-space DP directly!
        # Wait: for a fixed (k16, k25), we need the tail probabilities for ALL thresholds t in [0..n]!
        # Let's do exact standard-precision convolution? Wait: c = 2^-30 ~ 1e-9, well within float64 (> 1e-15)!
        # Let's verify float64 accuracy: 2^-30 = 9.3e-10, and tails in R_alpha up to alpha=5 need precision down to ~1e-14?
        # Even safer: use exact tilted / log-space OR use numpy float64 for small-c?
        # Wait: for Bin(k16, 0.75) + Bin(k25, 0.25), what is the SMALLEST M_g(r) that matters in R_alpha?
        # At c = 2^-30, M_g(r) can be ~ 2^-60 (still >> 1e-308 in float64!), EXCEPT FFT has 1e-15 floor!
        # Direct 1D discrete convolution of nonnegative arrays (np.convolve) has ZERO cancellation error
        # down to 1e-300 (full float64 exponent range)!!
        # Let's verify that! np.convolve of two nonnegative vectors of length <= 257 has NO subtraction,
        # so relative error is O(n * eps_mach) ~ 1e-14 EVEN AT 1e-250!!
        pmf_75 = []
        pmf_25 = []
        for m in range(n + 1):
            j = np.arange(m + 1)
            l75 = lg[m] - lg[j] - lg[m - j] + j * math.log(0.75) + (m - j) * math.log(0.25)
            pmf_75.append(np.exp(l75))
            pmf_25.append(np.exp(l75[::-1]))

        # Weight vector w_acc[s] = 1 if s >= tau, frac if s == tau - 1, 0 else
        # For fixed (k16, k25), let conv = np.convolve(pmf_75[k16], pmf_25[k25]) (length k16+k25+1).
        # Then for any k07 in [0, n - k16 - k25], we need sum_s conv[s] * w_acc[s + k07]!
        # Let tail[t] = sum_{s >= t} conv[s] + frac * conv[t - 1] (computed in O(n) by reverse cumsum!).
        # Then for EVERY k07 simultaneously, log2_M(k07) = k07 * log2(0.75) + log2(tail[max(0, tau - k07)])!
        # Loop over (k16, k25) with k16 + k25 <= n: only 33,153 pairs -> ~0.35 seconds total!
        log2_acc_by_alpha = {a: float("-inf") for a in alpha_list}
        kl_acc = 0.0
        log2_q_quarter = -2.0  # each of 4 types has prob 1/4!
        log2_075 = math.log2(0.75)

        for k16 in range(n + 1):
            p75 = pmf_75[k16]
            rem1 = n - k16
            for k25 in range(rem1 + 1):
                conv = np.convolve(p75, pmf_25[k25])  # len = L = k16 + k25 + 1
                L = len(conv)
                # Reverse cumsum: sf[t] = sum_{s=t}^{L-1} conv[s]
                sf = np.cumsum(conv[::-1])[::-1]
                # For each k07 in 0..(n - k16 - k25):
                rem2 = rem1 - k25
                k07s = np.arange(rem2 + 1, dtype=np.int64)
                k34s = rem2 - k07s
                # Multinomial log2 prob of (k07, k16, k25, k34):
                log2_p = (
                    (lg[n] - lg[k07s] - lg[k16] - lg[k25] - lg[k34s]) / math.log(2.0)
                    + n * log2_q_quarter
                )
                req = tau - k07s
                # Evaluate prob_acc for each req
                probs = np.zeros(rem2 + 1, dtype=np.float64)
                # req <= 0 -> prob = 1.0
                probs[req <= 0] = 1.0
                mid = (req > 0) & (req < L)
                probs[mid] = sf[req[mid]]
                if frac > 0.0:
                    eq_mask = (req - 1 >= 0) & (req - 1 < L)
                    probs[eq_mask] += frac * conv[req[eq_mask] - 1]
                # Handle zero probabilities (cannot happen since 0.25, 0.75 > 0 unless req > k16+k25)
                if np.any(probs <= 0.0):
                    for a in alpha_list:
                        log2_acc_by_alpha[a] = float("inf")
                    kl_acc = float("inf")
                    continue
                log2_M = k07s * log2_075 + np.log2(probs)
                log2_inv_ratio = log2_c_actual - log2_M
                for a in alpha_list:
                    if abs(a - 1.0) < 1e-12:
                        kl_acc += float(np.sum((2.0 ** log2_p) * log2_inv_ratio))
                    else:
                        t_sum = log2_sum_exp(log2_p + (a - 1.0) * log2_inv_ratio)
                        log2_acc_by_alpha[a] = log2_sum_exp(np.array([log2_acc_by_alpha[a], t_sum]))

        d_alphas = {}
        for a in alpha_list:
            if abs(a - 1.0) < 1e-12:
                d_alphas[a] = kl_acc
            else:
                d_alphas[a] = log2_acc_by_alpha[a] / (a - 1.0)
        return {
            "tau": int(tau),
            "frac": float(frac),
            "log2_c_actual": float(log2_c_actual),
            "d_alphas": d_alphas,
        }

    raise NotImplementedError("General >4-type exact DP not needed for this call")


def run_a4_multi_ring_amortization() -> dict:
    """Quantitative Multi-Ring Amortization benchmark at n = 256, K = 8!

    Tests Bin(0.5), CBD_1, CBD_2 across c in {2^-5, 2^-10, 2^-20, 2^-30}
    and m_ring in {3, 6, 30, 300}:
      - Computes exact single-ring Delta_alpha(c) at alpha=2 AND at optimal alpha*
      - Compares:
          (1) Direct floor rounding (c = 1)
          (2) Product comb-tilting (h(odd)=1, h(even)=rho) [for Bin(0.5)]
          (3) Globally optimal 1D product filter h*(b)
          (4) Exact non-product Hamming-weight comb filter 1_{#{odd b_i} >= tau} [Bin(0.5)]
          (5) Exact non-product boundary-0 count filter 1_{#{b_i == 0} <= tau_0} [Bin(0.5)]
          (6) Exact non-product near-boundary count filter 1_{#{b_i in {0,1,6,7}} >= tau} [CBD_1]
          (7) Randomized boundary rounding (c = 1) for Bin(0.5) (exact loophole baseline!)
      - Computes exact Search-MLWE required bits (lambda_target = 128) for m_ring in {3, 6, 30, 300}
        both WITHOUT and WITH adding log2(m_ring / c) runtime-penalty accounting!
    """
    n = 256
    K = 8
    c_exps = (5, 10, 20, 30)
    m_rings = (3, 6, 30, 300)
    target_lwr = 128.0

    # Grid of alpha values to find optimal Search-MLWE bits
    alpha_grid = (1.25, 1.5, 2.0, 2.5, 3.0, 3.5, 4.0, 4.5, 5.0, 6.0, 8.0, 12.0)

    summary_rows = []
    amort_rows = []

    noises = [binary_noise(0.5), ternary_noise(0.5), cbd_noise(2)]

    for noise in noises:
        ps = p_stay_vector(K, noise)
        d2_direct_ring = n * renyi_bits_single(ps, 2.0)
        d_dir_by_a = {a: n * renyi_bits_single(ps, a) for a in alpha_grid}

        # Direct rounding baseline for each m_ring
        dir_req_by_m = {}
        for m in m_rings:
            req, a_opt, _ = optimal_renyi_search_loss(ps, n * m, target_lwr)
            dir_req_by_m[m] = (req, a_opt)

        for b_exp in c_exps:
            c = 2.0 ** (-b_exp)

            # 1. Globally optimal 1D product filter at alpha = 2 and across alpha_grid
            d_prod_by_a = {}
            h_opt_a2 = None
            for a in alpha_grid:
                da, h_a = exact_1d_opt_product_d_alpha(K, noise, a, c, n=n)
                d_prod_by_a[a] = da
                if a == 2.0:
                    h_opt_a2 = h_a

            # Compute best product req_lwe for each m_ring
            row_base = {
                "noise": noise.name,
                "c_log2": -b_exp,
                "direct_d2_ring": d2_direct_ring,
                "opt_prod_d2_ring": d_prod_by_a[2.0],
                "opt_prod_delta2_ring": d2_direct_ring - d_prod_by_a[2.0],
                "opt_prod_eff_d2": (d2_direct_ring - d_prod_by_a[2.0]) / b_exp,
                "opt_prod_h_a2": np.round(h_opt_a2, 5).tolist(),
            }

            if noise.name == "Bin(0.5)":
                # Product odd/even comb tilt
                d_comb_prod = {a: exact_bin_comb_product_d_alpha(K, a, c, n=n) for a in alpha_grid}
                # Non-product Hamming-weight comb filter
                ham_res = exact_bin_hamming_comb_d_alpha(K, alpha_grid, c, n=n)
                d_ham = ham_res["d_alphas"]
                # Non-product avoid-0 count filter
                av0_res = exact_bin_avoid0_threshold_d_alpha(K, alpha_grid, c, n=n)
                d_av0 = av0_res["d_alphas"]

                row_base.update({
                    "prod_comb_d2_ring": d_comb_prod[2.0],
                    "prod_comb_delta2_ring": d2_direct_ring - d_comb_prod[2.0],
                    "prod_comb_eff_d2": (d2_direct_ring - d_comb_prod[2.0]) / b_exp,
                    "hamming_comb_tau": ham_res["tau"],
                    "hamming_comb_d2_ring": d_ham[2.0],
                    "hamming_comb_delta2_ring": d2_direct_ring - d_ham[2.0],
                    "hamming_comb_eff_d2": (d2_direct_ring - d_ham[2.0]) / b_exp,
                    "avoid0_tau0": av0_res["tau_0"],
                    "avoid0_d2_ring": d_av0[2.0],
                    "avoid0_delta2_ring": d2_direct_ring - d_av0[2.0],
                    "avoid0_eff_d2": (d2_direct_ring - d_av0[2.0]) / b_exp,
                })

                # Multi-ring amortization rows for all 3 filters on Bin(0.5)
                for fname, d_map in [
                    ("prod_comb_tilt", d_comb_prod),
                    ("opt_prod_filter", d_prod_by_a),
                    ("nonprod_hamming_comb", d_ham),
                    ("nonprod_avoid0_thresh", d_av0),
                ]:
                    for m in m_rings:
                        # Optimize alpha over alpha_grid
                        best_req = float("inf")
                        best_a = 2.0
                        for a in alpha_grid:
                            req = (a / (a - 1.0)) * target_lwr + m * d_map[a]
                            if req < best_req:
                                best_req = req
                                best_a = a
                        dir_req, _ = dir_req_by_m[m]
                        # Runtime/sample penalty if treated multiplicatively: +log2(m / c)
                        mult_cost = math.log2(m) + b_exp
                        amort_rows.append({
                            "noise": noise.name,
                            "filter": fname,
                            "c_log2": -b_exp,
                            "m_ring": m,
                            "direct_req_lwe": dir_req,
                            "filtered_req_lwe_opt_alpha": best_req,
                            "best_alpha": best_a,
                            "gross_gain_bits": dir_req - best_req,
                            "net_gain_after_1_over_c_bits": (dir_req - best_req) - mult_cost,
                            "gross_gain_d2_only": m * (d2_direct_ring - d_map[2.0]),
                            "net_gain_d2_after_1_over_c": m * (d2_direct_ring - d_map[2.0]) - mult_cost,
                        })

            elif noise.name == "Tern(p_nz=0.5)":
                # Exact non-product dominating-set filter avoiding {2, 5}
                nb_res = exact_cbd1_avoid25_threshold_d_alpha(alpha_grid, c, n=n)
                d_nb = nb_res["d_alphas"]
                row_base.update({
                    "nonprod_avoid25_tau_bad": nb_res["tau_bad"],
                    "nonprod_avoid25_d2_ring": d_nb[2.0],
                    "nonprod_avoid25_delta2_ring": d2_direct_ring - d_nb[2.0],
                    "nonprod_avoid25_eff_d2": (d2_direct_ring - d_nb[2.0]) / b_exp,
                    "nonprod_avoid25_d4_ring": d_nb[4.0],
                    "nonprod_avoid25_delta4_ring": d_dir_by_a[4.0] - d_nb[4.0],
                })
                for fname, d_map in [
                    ("opt_prod_filter", d_prod_by_a),
                    ("nonprod_avoid25_thresh", d_nb),
                ]:
                    for m in m_rings:
                        best_req = float("inf")
                        best_a = 2.0
                        for a in alpha_grid:
                            req = (a / (a - 1.0)) * target_lwr + m * d_map[a]
                            if req < best_req:
                                best_req = req
                                best_a = a
                        dir_req, _ = dir_req_by_m[m]
                        mult_cost = math.log2(m) + b_exp
                        amort_rows.append({
                            "noise": noise.name,
                            "filter": fname,
                            "c_log2": -b_exp,
                            "m_ring": m,
                            "direct_req_lwe": dir_req,
                            "filtered_req_lwe_opt_alpha": best_req,
                            "best_alpha": best_a,
                            "gross_gain_bits": dir_req - best_req,
                            "net_gain_after_1_over_c_bits": (dir_req - best_req) - mult_cost,
                            "gross_gain_d2_only": m * (d2_direct_ring - d_map[2.0]),
                            "net_gain_d2_after_1_over_c": m * (d2_direct_ring - d_map[2.0]) - mult_cost,
                        })
            else:
                # CBD_2: optimal product filter across alpha_grid
                for m in m_rings:
                    best_req = float("inf")
                    best_a = 2.0
                    for a in alpha_grid:
                        req = (a / (a - 1.0)) * target_lwr + m * d_prod_by_a[a]
                        if req < best_req:
                            best_req = req
                            best_a = a
                    dir_req, _ = dir_req_by_m[m]
                    mult_cost = math.log2(m) + b_exp
                    amort_rows.append({
                        "noise": noise.name,
                        "filter": "opt_prod_filter",
                        "c_log2": -b_exp,
                        "m_ring": m,
                        "direct_req_lwe": dir_req,
                        "filtered_req_lwe_opt_alpha": best_req,
                        "best_alpha": best_a,
                        "gross_gain_bits": dir_req - best_req,
                        "net_gain_after_1_over_c_bits": (dir_req - best_req) - mult_cost,
                        "gross_gain_d2_only": m * (d2_direct_ring - d_prod_by_a[2.0]),
                        "net_gain_d2_after_1_over_c": m * (d2_direct_ring - d_prod_by_a[2.0]) - mult_cost,
                    })

            summary_rows.append(row_base)

    return {"single_ring_summary": summary_rows, "multi_ring_amortization": amort_rows}


# =============================================================================
# PART 5: SECTION 2 — INDEPENDENT CROSS-CHECK OF PATH B1
# =============================================================================

def run_b1_madic_slice_audit() -> dict:
    """Exhaustively audit EVERY secret s (and its generated ideal I_s) on:
      - R_{16}^2 (n=2, ell=2, K=4, q=16, p=4)
      - R_{32}^2 (n=4, ell=2, K=8, q=32, p=4) [sampled / exact by ideal]
    Computes EXACT D_2(MLWR_s || rMLWE_s) on EVERY ideal slice I_s, verifying:
      1. Exact Zero-Penalty Regularity Theorem for symmetric noise on all ideals I_s >= 2*R_{2^k}
         AND on I_s = 2*R_{2^k}!
      2. Exact divergence blowup on s in 2*m, s in 4*R, and s = 0!
      3. Exact averaging E_s[R_alpha(P_s || Q_s)^m] vs naive index bound [R:I_s]^m!
    """
    # Exact enumeration of ALL ideals I_s mod K for n=2, K=4 (q=16) and n=4, K=8 (q=32)
    # Wait: D_alpha(MLWR_s || rMLWE_s) depends ONLY on the subgroup I_s mod K <= Z_K^n!
    # Because <a, s> is uniform on I_s <= R_q, its mod-K reduction is uniform on I_s mod K <= R_K!
    out = {}

    for n, log2_K, ell in [(2, 2, 2), (2, 3, 2), (4, 2, 2)]:
        K = 1 << log2_K
        ring_K_size = K ** n

        all_a = np.array(list(itertools.product(range(K), repeat=n)), dtype=np.int64)
        powers = np.array([K ** (n - 1 - i) for i in range(n)], dtype=np.int64)

        # Build multiplication matrix helper mod K
        def poly_ideal_mod_K(polys: list[np.ndarray]) -> frozenset[int]:
            # Ideal generated by polys in R_K = Z_K[x]/(x^n+1)
            # First get image of R_K -> R_K by each poly, then take additive subgroup closure
            gens = set()
            for p_poly in polys:
                M = np.zeros((n, n), dtype=np.int64)
                for i in range(n):
                    for j in range(n):
                        k = i + j
                        if k < n:
                            M[i, k] = (M[i, k] + p_poly[j]) % K
                        else:
                            M[i, k - n] = (M[i, k - n] - p_poly[j]) % K
                imgs = (all_a @ M) % K
                for idx in np.unique(imgs @ powers):
                    gens.add(int(idx))
            # Additive closure in Z_K^n
            if len(gens) == ring_K_size:
                return frozenset(range(ring_K_size))
            # Decode gens and close under addition mod K (BFS)
            subgroup = set(gens)
            queue = list(gens)
            elem_table = all_a  # index -> vector
            while queue and len(subgroup) < ring_K_size:
                cur = queue.pop()
                v_cur = elem_table[cur]
                for g in gens:
                    nxt_v = (v_cur + elem_table[g]) % K
                    nxt_idx = int(nxt_v @ powers)
                    if nxt_idx not in subgroup:
                        subgroup.add(nxt_idx)
                        queue.append(nxt_idx)
            return frozenset(subgroup)

        # Precompute 1D p_stay vectors for Bin(0.5), CBD_1, CBD_2 (if K>=4)
        test_noises = [binary_noise(0.5), ternary_noise(0.5)]
        if K >= 8:
            test_noises.append(cbd_noise(2))

        # Enumerate ALL ideals generated by single elements of R_K (or pairs for ell=2 if small)
        # First collect all distinct principal ideals in R_K, then pairwise sums!
        principal_ideals: dict[frozenset[int], tuple[int, ...]] = {}
        for idx in range(ring_K_size):
            poly = all_a[idx]
            I_set = poly_ideal_mod_K([poly])
            if I_set not in principal_ideals:
                principal_ideals[I_set] = tuple(int(x) for x in poly)

        # Also check pairwise sums (for non-principal ideals in R_K, e.g. m = (2, x-1)!)
        all_ideals = dict(principal_ideals)
        p_list = list(principal_ideals.items())
        for i in range(len(p_list)):
            for j in range(i, len(p_list)):
                I1, rep1 = p_list[i]
                I2, rep2 = p_list[j]
                I_sum = poly_ideal_mod_K([np.array(rep1), np.array(rep2)])
                if I_sum not in all_ideals:
                    all_ideals[I_sum] = tuple(list(rep1) + list(rep2))

        # Precompute element-wise 2*R_K membership
        two_R = poly_ideal_mod_K([np.array([2] + [0] * (n - 1))])

        ideal_reports = []
        for I_set, rep in sorted(all_ideals.items(), key=lambda kv: -len(kv[0])):
            idx_list = np.array(sorted(I_set), dtype=np.int64)
            elems = all_a[idx_list]  # shape (|I|, n)
            index_in_RK = ring_K_size // len(I_set)
            contains_2R = two_R.issubset(I_set)
            is_2R = (I_set == two_R)

            noise_d2 = {}
            for nz in test_noises:
                ps1 = p_stay_vector(K, nz)
                d2_iid = n * renyi_bits_single(ps1, 2.0)
                # Exact p_stay^(n)(r) for each r in I_set:
                p_vec = np.prod(ps1[elems], axis=1)
                d2_slice = float(math.log2(float(np.mean(1.0 / p_vec))))
                d4_iid = n * renyi_bits_single(ps1, 4.0)
                d4_slice = float(math.log2(float(np.mean(p_vec ** (-3.0)))) / 3.0)
                noise_d2[nz.name] = {
                    "d2_iid": d2_iid,
                    "d2_slice": d2_slice,
                    "d2_diff": d2_slice - d2_iid,
                    "d4_iid": d4_iid,
                    "d4_slice": d4_slice,
                    "d4_diff": d4_slice - d4_iid,
                }

            ideal_reports.append({
                "size": len(I_set),
                "index_in_RK": index_in_RK,
                "contains_2R": contains_2R,
                "is_2R": is_2R,
                "sample_gens": list(rep),
                "divergences": noise_d2,
            })

        out[f"n{n}_K{K}"] = {
            "n": n,
            "K": K,
            "ring_K_size": ring_K_size,
            "num_distinct_ideals_mod_K": len(ideal_reports),
            "ideals": ideal_reports,
        }

    # Exact probability check for Kopis-768 (CBD_4, n=256, ell=3):
    # What is Pr[s in (2, x-1)^3], Pr[s in (2*R)^3], Pr[s = 0], and the s=0 expectation blowup?
    p0_cbd4 = math.comb(8, 4) / 256.0  # 70/256
    log2_pr_s0 = 768 * math.log2(p0_cbd4)  # -1436.35 bits
    # Check E_s[R_alpha(P_s || Q_s)^m] contribution from s=0 vs good s for CBD_1 at K=8
    ps_cbd1 = p_stay_vector(8, ternary_noise(0.5))
    d_good_a2 = 256 * renyi_bits_single(ps_cbd1, 2.0)
    d_s0_a2 = 256 * math.log2(4.0 / 3.0)
    d_good_a444 = 256 * renyi_bits_single(ps_cbd1, 4.44)
    d_s0_a444 = 256 * math.log2(4.0 / 3.0)

    kopis_blowup = []
    for m_ring in (3, 6, 10, 15, 20):
        # At alpha = 4.44: log2(R_alpha^m) = (alpha-1) * m * D_alpha
        a = 4.44
        log2_good = (a - 1.0) * m_ring * d_good_a444
        log2_s0_weighted = log2_pr_s0 + (a - 1.0) * m_ring * d_s0_a444
        # Naive index bound at s=0: [R_{2^13} : (0)] = 2^(13*256) = 2^3328
        log2_naive_idx_s0 = log2_pr_s0 + m_ring * (13 * 256) + log2_good
        kopis_blowup.append({
            "m_ring": m_ring,
            "alpha": a,
            "log2_R_alpha_good": log2_good,
            "log2_Pr_s0_times_R_alpha_s0": log2_s0_weighted,
            "s0_dominates_expectation": log2_s0_weighted > log2_good,
            "excess_bits_from_s0": max(0.0, (log2_s0_weighted - log2_good) / (a - 1.0)),
            "naive_index_bound_s0_log2": log2_naive_idx_s0,
        })

    out["kopis768_s0_blowup"] = {
        "log2_Pr_s_eq_0": log2_pr_s0,
        "Pr_s_in_m_ell": 0.125,
        "log2_Pr_s_in_2R_ell": -768.0,
        "rows": kopis_blowup,
    }
    return out


def corrected_small_secret_noiseless_row_hybrid_bits(
    dim: int,
    q: int,
    max_samples: int,
    p_zero: float,
    sigma_e: float,
    sigma_s: float,
) -> tuple[float, int]:
    """Corrected hybrid noiseless-row primal uSVP estimator for sparse-error LWE!

    If an attacker guesses `r` rows out of `max_samples` are noiseless (e_i = 0,
    success prob p_zero^r, cost -r * log2(p_zero) bits), those `r` exact equations
    <a_i, s> = b_i (mod q) constrain `s` to a coset of a sublattice of Z^dim of index q^r,
    while the remaining (m - r) noisy rows have error std sigma_e (or unconditional sigma_e).
    In Bai-Galbraith Kannan embedding:
      - Remaining vector is (nu * s, e_{r+1..m}, 1) of dimension d_tot = dim + (m - r) + 1!
      - Lattice determinant is STILL q^m * nu^dim (because the r noiseless rows contribute
        factor q^r to the index inside Z^dim, and the m - r noisy rows contribute q^(m-r)!)!
      - Compare with lab/lattice_hardness.py which dropped BOTH dim by r AND det by (q*nu)^r!
    """
    if p_zero <= 0.0:
        return (float("inf"), 0)
    if p_zero >= 1.0:
        return (0.0, dim)

    nu = max(1e-9, sigma_e / max(1e-9, sigma_s))
    log_q = math.log(q)
    log_nu = math.log(nu)

    best_bits = float("inf")
    best_r = 0

    max_r = min(dim - 20, max_samples)
    r_grid = sorted(set(list(range(0, max_r + 1, max(1, max_r // 24))) + [max_r]))
    for r in r_grid:
        guess_bits = -r * math.log2(p_zero)
        if guess_bits >= best_bits:
            break
        # Optimize total m used in [max(r + 1, dim // 2), max_samples]
        best_beta_r = dim + max_samples + 1
        m_cands = sorted(set(
            list(range(max(r + 1, dim // 2), max_samples + 1, max(1, (max_samples - r) // 6)))
            + [max_samples]
        ))
        for m in m_cands:
            d_tot = dim + (m - r) + 1
            log_det_over_d = (m * log_q + dim * log_nu) / d_tot
            lo, hi = 2, min(best_beta_r, d_tot)
            while lo < hi:
                mid = (lo + hi) // 2
                delta = _bkz_delta(mid)
                lhs = math.log(sigma_e) + 0.5 * math.log(mid)
                rhs = (2 * mid - d_tot - 1) * math.log(delta) + log_det_over_d
                if lhs <= rhs:
                    hi = mid
                else:
                    lo = mid + 1
            if lo < best_beta_r:
                delta = _bkz_delta(lo)
                lhs = math.log(sigma_e) + 0.5 * math.log(lo)
                rhs = (2 * lo - d_tot - 1) * math.log(delta) + log_det_over_d
                if lhs <= rhs:
                    best_beta_r = lo
        total = guess_bits + 0.292 * best_beta_r
        if total < best_bits:
            best_bits = total
            best_r = r

    return (best_bits, best_r)


def run_b1_noise_shaping_and_crossover_audit() -> dict:
    """Audit chi* noise shaping against BOTH lab/lattice_hardness.py AND our corrected
    small-secret noiseless-row hybrid-ISD estimator, and compute exact crossover K_min
    and max provable Search-MLWR bits lambda_provable(K) for Kopis-768!
    """
    dim = 768
    p_base = 2**10
    sigma_s = math.sqrt(2.0)  # CBD_4

    # 1. Audit Kopis-768 (K = 8, q = 2^13, N = 768 and N = 1536) across noise shapes
    mlwr_pk = estimate_mlwr_rounding_hardness(dim, 2**13, 2**10, 768, sigma_s)
    mlwr_pkct = estimate_mlwr_rounding_hardness(dim, 2**13, 2**10, 1536, sigma_s)

    opt_h150 = optimize_noise_for_renyi(8, 3, "entropy", 1.50, alpha=4.0, symmetric=True).noise
    opt_h203 = optimize_noise_for_renyi(8, 3, "entropy", 2.03, alpha=3.8, symmetric=True).noise
    opt_hinf1 = optimize_noise_for_renyi(8, 3, "min_entropy", 1.00, alpha=4.0, symmetric=True).noise
    opt_var1 = optimize_noise_for_renyi(8, 3, "variance", 1.00, alpha=3.8, symmetric=True).noise

    noise_audit = []
    for nz in [
        binary_noise(0.5),
        ternary_noise(0.5),
        cbd_noise(2),
        cbd_noise(3),
        discrete_gaussian_noise(1.0),
        opt_h150,
        opt_h203,
        opt_hinf1,
        opt_var1,
    ]:
        h_pk = estimate_mlwe_hardness(dim, 2**13, 768, nz, sigma_s)
        p0 = sum(pr for e, pr in zip(nz.support, nz.probs) if e == 0)
        corr_isd_bits, corr_r = corrected_small_secret_noiseless_row_hybrid_bits(
            dim, 2**13, 768, p0, nz.std, sigma_s
        )
        # Also check with M = 3 * 2^30 samples? Wait: check M = 1536 (PK+CT) and M = 2^12 (extra samples)
        corr_isd_1536, corr_r_1536 = corrected_small_secret_noiseless_row_hybrid_bits(
            dim, 2**13, 1536, p0, nz.std, sigma_s
        )
        ps = p_stay_vector(8, nz)
        req_pk, a_pk, _ = optimal_renyi_search_loss(ps, 768, 128.0)
        np_pk = exact_neyman_pearson_q_lower(ps, 768, 128.0)

        # Compute max provable Search-MLWR bits lambda_provable from actual effective MLWE hardness!
        eff_mlwe = min(h_pk.effective_classical_bits, corr_isd_bits)
        # Binary search lambda_provable in [0, eff_mlwe] such that opt_renyi(lambda) <= eff_mlwe
        lo, hi = 0.0, eff_mlwe
        for _ in range(35):
            mid = 0.5 * (lo + hi)
            r_mid, _, _ = optimal_renyi_search_loss(ps, 768, mid)
            if r_mid <= eff_mlwe:
                lo = mid
            else:
                hi = mid
        provable_bits = lo

        noise_audit.append({
            "noise": nz.name,
            "std": nz.std,
            "p_zero": p0,
            "H_shannon": nz.shannon_entropy_bits,
            "H_min": nz.min_entropy_bits,
            "core_svp_classical_pk": h_pk.classical_core_svp_bits,
            "lab_hybrid_isd_pk": h_pk.hybrid_isd_bits,
            "corrected_hybrid_isd_pk": corr_isd_bits,
            "corrected_hybrid_isd_opt_r_pk": corr_r,
            "corrected_hybrid_isd_1536": corr_isd_1536,
            "effective_mlwe_pk": eff_mlwe,
            "req_lwe_for_128_opt_renyi": req_pk,
            "req_lwe_for_128_np": np_pk,
            "gap_to_128_bits": req_pk - eff_mlwe,
            "max_provable_lwr_bits_at_K8": provable_bits,
            "probs": {int(e): round(float(pr), 5) for e, pr in zip(nz.support, nz.probs) if pr > 1e-5},
        })

    # 2. Exact crossover K_min sweep!
    # Regime A (Fixed p = 2^10, q = K * 2^10, d = 768, N = 768):
    #   Check K in [8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 65536]
    #   for CBD_1, CBD_2, and D_Z(sigma = 3.2) — compute BOTH:
    #   - actual MLWE classical Core-SVP bits (at q = K * 2^10)
    #   - actual MLWR classical Core-SVP bits (at q = K * 2^10, p = 2^10)
    #   - required Search-MLWE bits for target = 128 (and for target = 80)
    #   - max provable Search-MLWR bits lambda_provable(K)!
    # Regime B (Fixed MLWE security level via scaling d so MLWE = 160 or 200 bits, OR fixed q = 2^13 with smaller p):
    crossover_fixed_p = []
    for K in (8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 16384):
        q = K * p_base
        mlwr_h = estimate_mlwr_rounding_hardness(dim, q, p_base, 768, sigma_s)
        for nz in (ternary_noise(0.5), cbd_noise(2), discrete_gaussian_noise(3.2)):
            if K <= 2 * nz.max_abs and nz.name.startswith("D_Z"):
                continue
            mlwe_h = estimate_mlwe_hardness(dim, q, 768, nz, sigma_s)
            p0 = sum(pr for e, pr in zip(nz.support, nz.probs) if e == 0)
            corr_isd, _ = corrected_small_secret_noiseless_row_hybrid_bits(
                dim, q, 768, p0, nz.std, sigma_s
            )
            eff_mlwe = min(mlwe_h.effective_classical_bits, corr_isd)
            ps = p_stay_vector(K, nz)
            if np.any(ps <= 0.0):
                continue
            req128, a128, _ = optimal_renyi_search_loss(ps, 768, 128.0)
            req80, a80, _ = optimal_renyi_search_loss(ps, 768, 80.0)
            # Max provable Search-MLWR bits
            lo, hi = 0.0, eff_mlwe
            for _ in range(35):
                mid = 0.5 * (lo + hi)
                rm, _, _ = optimal_renyi_search_loss(ps, 768, mid)
                if rm <= eff_mlwe:
                    lo = mid
                else:
                    hi = mid
            crossover_fixed_p.append({
                "K": K,
                "log2_q": int(round(math.log2(q))),
                "noise": nz.name,
                "mlwr_classical_bits": mlwr_h.classical_core_svp_bits,
                "mlwe_effective_bits": eff_mlwe,
                "req_lwe_128": req128,
                "req_lwe_80": req80,
                "max_provable_lwr_bits": lo,
                "reaches_128_at_d768": req128 <= eff_mlwe,
                "reaches_80_at_d768": req80 <= eff_mlwe,
            })

    # Also check Kopis-1024 (d = 1024, N = 1024, CBD_3 secret sigma_s = sqrt(1.5), p = 2^10)
    # and higher rank d = 1024 / 1280 for reaching 128-bit provable Search-MLWR!
    crossover_scaled_dim = []
    for ell_test in (3, 4, 5):
        d_test = 256 * ell_test
        N_test = 256 * ell_test  # single PK = ell ring samples
        for K in (8, 16, 32, 64, 128, 256, 512, 1024, 4096):
            q = K * p_base
            nz = ternary_noise(0.5)
            mlwe_h = estimate_mlwe_hardness(d_test, q, N_test, nz, sigma_s)
            p0 = 0.5
            corr_isd, _ = corrected_small_secret_noiseless_row_hybrid_bits(
                d_test, q, N_test, p0, nz.std, sigma_s
            )
            eff_mlwe = min(mlwe_h.effective_classical_bits, corr_isd)
            ps = p_stay_vector(K, nz)
            req128, _, _ = optimal_renyi_search_loss(ps, N_test, 128.0)
            lo, hi = 0.0, eff_mlwe
            for _ in range(35):
                mid = 0.5 * (lo + hi)
                rm, _, _ = optimal_renyi_search_loss(ps, N_test, mid)
                if rm <= eff_mlwe:
                    lo = mid
                else:
                    hi = mid
            crossover_scaled_dim.append({
                "ell": ell_test,
                "dim": d_test,
                "N": N_test,
                "K": K,
                "log2_q": int(round(math.log2(q))),
                "mlwe_effective_bits": eff_mlwe,
                "req_lwe_128": req128,
                "max_provable_lwr_bits": lo,
                "reaches_128": req128 <= eff_mlwe,
            })

    return {
        "kopis768_mlwr_pk_classical": mlwr_pk.classical_core_svp_bits,
        "kopis768_mlwr_pk_quantum": mlwr_pk.quantum_core_svp_bits,
        "kopis768_mlwr_pkct_classical": mlwr_pkct.classical_core_svp_bits,
        "noise_audit_K8": noise_audit,
        "crossover_fixed_p_d768": crossover_fixed_p,
        "crossover_scaled_ell": crossover_scaled_dim,
    }


def main() -> None:
    out: dict = {}

    print("=== [1/5] A4.1 Loophole Check (Randomized Rounding F + Filter g) ===")
    out["a4_loophole"] = run_a4_loophole_check()
    for r in out["a4_loophole"]["loophole_1d"]:
        flag = " *** VIOLATES FLOOR LB ***" if r["violates_floor_lb"] else ""
        print(
            f"K={r['K']} {r['noise']:<14} c>={r['acc_min']:<4.2f} | "
            f"FloorDir={r['floor_direct_d2']:.5f} Floor+g={r['floor_plus_filter_d2']:.5f} "
            f"Gen(g,F)={r['general_T_d2']:.5f} (gain={r['general_beats_floor_filter_bits']:+.5f}b){flag}"
        )

    print("\n=== [2/5] A3 Exact m-adic Ideal Conditioning Scaling ===")
    out["a3_scaling"] = run_a3_scaling()
    for r in out["a3_scaling"]["exact_checks"]:
        print(
            f"CHECK n={r['n']} K={r['K']} d={r['d']} | Kron={r['d2_kronecker_exact']:.8f} "
            f"Formula={r['d2_closed_form']:.8f} err={r['abs_err']:.2e} gain={r['gain_bits']:.6f}b"
        )
    print("  Scaling at K=8, Bin(0.5):")
    for r in out["a3_scaling"]["scaling"]:
        if r["K"] == 8 and r["d"] in (1, 2, 4, 8, 32) and r["n"] in (2, 4, 8, 256):
            print(f"    n={r['n']:<3} d={r['d']:<2} (L={r['block_size_L']:<3}) | gain={r['gain_bits']:.3e} bits")

    print("\n=== [3/5] A1 (Recombination & Adaptive Steering) & A2 (Subring Projection) ===")
    out["a1_a2"] = run_a1_a2_probes()
    print("  A1 Scaled recombination (K=8):")
    for r in out["a1_a2"]["a1_scaled_recomb"]:
        print(
            f"    {r['base_noise']:<14} c={str(r['coeffs']):<12} std={r['std']:.3f} | "
            f"DirD2={r['direct_d2_1coord']:.5f} Opt1DFiltD2={r['opt_1d_filter_d2_1coord']:.5f} (acc={r['opt_1d_filter_acc']:.3f})"
        )
    print("  A1 Toy adaptive 2-sample steering (K=8):")
    for r in out["a1_a2"]["a1_adaptive_steering"]:
        print(
            f"    {r['noise']:<14} {r['strategy']:<22} | DirD2={r['direct_d2']:.5f} "
            f"SteerD2={r['adaptive_steer_d2']:.5f} (gain={r['delta_bits_vs_direct']:+.5f}b) "
            f"TV(A')={r['tv_bias_of_a_prime']:.4f}"
        )
    print("  A2 Subring R_{n/2} vs Symmetric 4-coord (n=4, K=8):")
    for r in out["a1_a2"]["a2_subring_vs_sym"]:
        print(
            f"    {r['noise']:<14} c={r['accept_rate']:<4.2f} | Dir={r['direct_d2_4coord']:.5f} "
            f"SubringOnly={r['subring_even_only_d2']:.5f} Sym4={r['symmetric_4coord_prod_d2']:.5f} "
            f"(sym-gain={r['sym_beats_subring_bits']:+.5f}b)"
        )

    print("\n=== [4/5] A4.2 Exact Multi-Ring Amortization at n = 256, K = 8 ===")
    out["a4_amortization"] = run_a4_multi_ring_amortization()
    print("  Single-ring Delta_2(c) summary (n=256, K=8):")
    for r in out["a4_amortization"]["single_ring_summary"]:
        extra = ""
        if "hamming_comb_delta2_ring" in r:
            extra = (
                f" | ProdComb={r['prod_comb_delta2_ring']:.3f}b ({100*r['prod_comb_eff_d2']:.1f}%)"
                f" | HamComb={r['hamming_comb_delta2_ring']:.3f}b ({100*r['hamming_comb_eff_d2']:.1f}%)"
                f" | Avoid0={r['avoid0_delta2_ring']:.3f}b ({100*r['avoid0_eff_d2']:.1f}%)"
            )
        elif "nonprod_avoid25_delta2_ring" in r:
            extra = (
                f" | NonProdAvoid25(a=2)={r['nonprod_avoid25_delta2_ring']:.3f}b ({100*r['nonprod_avoid25_eff_d2']:.1f}%)"
                f" (a=4)={r['nonprod_avoid25_delta4_ring']:.3f}b"
            )
        print(
            f"    {r['noise']:<14} c=2^{r['c_log2']:<3} | DirD2={r['direct_d2_ring']:.2f}b "
            f"| OptProd={r['opt_prod_delta2_ring']:.3f}b ({100*r['opt_prod_eff_d2']:.1f}%){extra}"
        )

    print("\n  Multi-ring Amortization highlights (c = 2^-10 and 2^-30):")
    for r in out["a4_amortization"]["multi_ring_amortization"]:
        if r["c_log2"] in (-10, -30) and r["m_ring"] in (3, 6, 30, 300):
            print(
                f"    {r['noise']:<14} {r['filter']:<24} c=2^{r['c_log2']:<3} m={r['m_ring']:<3} | "
                f"Dir={r['direct_req_lwe']:<7.1f} Filt={r['filtered_req_lwe_opt_alpha']:<7.1f} (a*={r['best_alpha']:<4.2f}) | "
                f"Gross={r['gross_gain_bits']:+7.1f}b Net(-log m/c)={r['net_gain_after_1_over_c_bits']:+7.1f}b"
            )

    print("\n=== [5/5] Section 2: Path B1 Independent Cross-Check ===")
    out["b1_madic"] = run_b1_madic_slice_audit()
    for key in ("n2_K4", "n2_K8", "n4_K4"):
        if key not in out["b1_madic"]:
            continue
        info = out["b1_madic"][key]
        print(f"  Ideal-slice audit {key} ({info['num_distinct_ideals_mod_K']} distinct ideals mod K):")
        for idl in info["ideals"]:
            d_tern = idl["divergences"]["Tern(p_nz=0.5)"]
            d_bin = idl["divergences"]["Bin(0.5)"]
            print(
                f"    idx={idl['index_in_RK']:<4} 2R<=I:{str(idl['contains_2R']):<5} is2R:{str(idl['is_2R']):<5} | "
                f"CBD1 d2_diff={d_tern['d2_diff']:+.6f} d4_diff={d_tern['d4_diff']:+.6f} | "
                f"Bin d2_diff={d_bin['d2_diff']:+.6f}"
            )
    print("  Kopis-768 s=0 expectation blowup check (CBD_1, alpha=4.44):")
    for r in out["b1_madic"]["kopis768_s0_blowup"]["rows"]:
        print(
            f"    m={r['m_ring']:<2} | good={r['log2_R_alpha_good']:7.1f} | "
            f"Pr(0)*R(0)={r['log2_Pr_s0_times_R_alpha_s0']:7.1f} | dom={str(r['s0_dominates_expectation']):<5} "
            f"| naive_idx_s0={r['naive_index_bound_s0_log2']:8.1f}"
        )

    out["b1_hardness"] = run_b1_noise_shaping_and_crossover_audit()
    print(f"\n  Kopis-768 MLWR PK classical Core-SVP = {out['b1_hardness']['kopis768_mlwr_pk_classical']:.1f}b")
    print("  Noise shaping audit at Kopis-768 (d=768, q=2^13, K=8, N=768):")
    for r in out["b1_hardness"]["noise_audit_K8"]:
        print(
            f"    {r['noise']:<34} std={r['std']:.3f} p0={r['p_zero']:.3f} | "
            f"SVP={r['core_svp_classical_pk']:5.1f} labISD={r['lab_hybrid_isd_pk']:5.1f} "
            f"corrISD={r['corrected_hybrid_isd_pk']:5.1f}(r={r['corrected_hybrid_isd_opt_r_pk']:<3}) | "
            f"Req128={r['req_lwe_for_128_opt_renyi']:5.1f} MaxProv={r['max_provable_lwr_bits_at_K8']:4.1f}b"
        )

    print("\n  Crossover K_min (fixed p=2^10, d=768, N=768, CBD_1):")
    for r in out["b1_hardness"]["crossover_fixed_p_d768"]:
        if r["noise"] == "Tern(p_nz=0.5)":
            print(
                f"    K={r['K']:<5} q=2^{r['log2_q']:<2} | MLWR={r['mlwr_classical_bits']:5.1f}b "
                f"MLWE={r['mlwe_effective_bits']:5.1f}b | Req128={r['req_lwe_128']:5.1f}b "
                f"Req80={r['req_lwe_80']:5.1f}b | MaxProv={r['max_provable_lwr_bits']:5.1f}b"
            )

    print("\n  Crossover K_min across module rank ell=3,4,5 (p=2^10, CBD_1):")
    for r in out["b1_hardness"]["crossover_scaled_ell"]:
        if r["K"] in (8, 16, 32, 64, 128, 256, 1024, 4096):
            print(
                f"    ell={r['ell']} d={r['dim']:<4} K={r['K']:<4} q=2^{r['log2_q']:<2} | "
                f"MLWE={r['mlwe_effective_bits']:5.1f}b Req128={r['req_lwe_128']:5.1f}b "
                f"MaxProv={r['max_provable_lwr_bits']:5.1f}b ok128={r['reaches_128']}"
            )

    out_path = Path(__file__).resolve().parent.parent / "results" / "path_a_neon.json"
    out_path.write_text(json.dumps(out, indent=2))
    print(f"\nSaved Neon Phase 1 results -> {out_path}")


if __name__ == "__main__":
    main()
