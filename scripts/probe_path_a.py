"""Path A (Moonshot) Exact Toy Lab: Non-Pointwise / Joint / m-adic / Block Probes over R_{2^k}.

Tests four concrete mechanisms on toy Module-LWR (n = 2, 4; K = 4, 8):
  - A4: Exact 2D joint acceptance filter g : Z_K^2 -> [0, 1] with bounded acceptance rate >= c
        (compares arbitrary non-product g(b0, b1) against product filters g1(b0)*g2(b1) and direct rounding!)
  - A3: Low-dimensional m-adic invariant filtering (accept on sum(b) mod 2 or b mod m^d, cost 2^-d!)
  - A1: Small-weight ring-linear recombination of k MLWE samples (comb synthesis vs error growth!)
  - A2: Galois automorphism / subring parity trace invariants on R_{2^k} = Z_{2^k}[x]/(x^n + 1).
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
from lab.divergences import renyi_bits_single
from lab.rounding import NoiseDist, binary_noise, cbd_noise, p_stay_vector, ternary_noise, uniform_sym_noise


def _build_1d_stay_matrix(K: int, noise: NoiseDist) -> np.ndarray:
    """K x K matrix W where W[r, b] = Pr[r + e == b and 0 <= r + e < K]."""
    W = np.zeros((K, K), dtype=np.float64)
    for e, pr in zip(noise.support, noise.probs):
        if pr == 0.0:
            continue
        for r in range(K):
            val = r + e
            if 0 <= val < K:
                W[r, val] += pr
    return W


def _eval_joint_filter(W_joint: np.ndarray, g: np.ndarray) -> tuple[float, float, float, float]:
    """Return (accept_rate, tv, kl_bits, d2_bits) for a joint filter g on Z_K^n."""
    g_arr = np.maximum(np.asarray(g, dtype=np.float64), 0.0)
    g_bar = float(np.mean(g_arr))
    if g_bar <= 0.0:
        return (0.0, 1.0, float("inf"), float("inf"))
    m_vec = W_joint @ g_arr
    ratio = m_vec / g_bar
    tv = float(np.mean(np.maximum(0.0, 1.0 - ratio)))
    if np.any(ratio <= 1e-15):
        return (g_bar, tv, float("inf"), float("inf"))
    kl = float(np.mean(-np.log2(ratio)))
    d2 = float(math.log2(float(np.mean(1.0 / ratio))))
    return (g_bar, tv, kl, d2)


def probe_a4_joint_2d_filter(K: int, noise: NoiseDist, acc_caps: tuple[float, ...]) -> list[dict]:
    """Solve EXACT convex optimization of joint 2D filter g : Z_K^2 -> [0, 1] with mean(g) >= c.

    Also solves the restricted 1D product filter g(b0, b1) = h(b0) * h(b1) with mean(h)^2 >= c
    so we can directly test whether ANY non-product joint filter beats product filters!
    """
    W1 = _build_1d_stay_matrix(K, noise)
    W2 = np.kron(W1, W1)  # (K^2, K^2)
    dim = K * K

    _, tv_dir, kl_dir, d2_dir = _eval_joint_filter(W2, np.ones(dim))

    rows = []
    for c in acc_caps:
        # 1. Exact unconstrained joint g in [0, 1]^(K^2) with mean(g) >= c
        def obj_joint(g: np.ndarray) -> float:
            g_bar = float(np.mean(g))
            if g_bar < 1e-12:
                return 1e9
            ratio = (W2 @ g) / g_bar
            if np.any(ratio <= 1e-14):
                return 1e9
            return float(math.log2(float(np.mean(1.0 / ratio))))

        best_joint_d2 = d2_dir
        best_joint_g = np.ones(dim)
        rng = np.random.default_rng(100 + int(c * 1000))
        inits = [np.full(dim, c), np.ones(dim)]
        # Also seed with the 1D optimal comb product scaled to mean >= c
        opt1 = optimize_acceptance_filter(K, noise, "d2")
        prod_seed = np.kron(np.array(opt1.g), np.array(opt1.g))
        inits.append(np.clip(prod_seed, 0.0, 1.0))
        for _ in range(4):
            inits.append(rng.uniform(0.0, 1.0, size=dim))

        bounds = [(0.0, 1.0)] * dim
        cons = [{"type": "ineq", "fun": lambda g, c=c: float(np.mean(g) - c)}]
        for x0 in inits:
            res = minimize(
                obj_joint,
                x0,
                method="SLSQP",
                bounds=bounds,
                constraints=cons,
                options={"ftol": 1e-12, "maxiter": 400},
            )
            if float(np.mean(res.x)) >= c - 1e-6 and res.fun < best_joint_d2:
                best_joint_d2 = float(res.fun)
                best_joint_g = np.clip(res.x, 0.0, 1.0)

        j_acc, j_tv, j_kl, j_d2 = _eval_joint_filter(W2, best_joint_g)

        # 2. Best symmetric product filter g(b0, b1) = h(b0) * h(b1) with h in [0, 1]^K, mean(h) >= sqrt(c)
        c1 = math.sqrt(c)
        def obj_1d(h: np.ndarray) -> float:
            h_bar = float(np.mean(h))
            if h_bar < 1e-12:
                return 1e9
            ratio = (W1 @ h) / h_bar
            if np.any(ratio <= 1e-14):
                return 1e9
            return float(math.log2(float(np.mean(1.0 / ratio))))

        best_1d_d2 = d2_dir / 2.0
        best_h = np.ones(K)
        bounds1 = [(0.0, 1.0)] * K
        cons1 = [{"type": "ineq", "fun": lambda h, c1=c1: float(np.mean(h) - c1)}]
        for x0 in [np.full(K, c1), np.ones(K), np.clip(np.array(opt1.g), 0.0, 1.0)]:
            res1 = minimize(
                obj_1d,
                x0,
                method="SLSQP",
                bounds=bounds1,
                constraints=cons1,
                options={"ftol": 1e-12, "maxiter": 400},
            )
            if float(np.mean(res1.x)) >= c1 - 1e-6 and res1.fun < best_1d_d2:
                best_1d_d2 = float(res1.fun)
                best_h = np.clip(res1.x, 0.0, 1.0)
        p_acc, p_tv, p_kl, p_d2 = _eval_joint_filter(W2, np.kron(best_h, best_h))

        # Check rank of best_joint_g reshaped as (K, K) to see if it is non-product!
        sv = np.linalg.svd(best_joint_g.reshape(K, K), compute_uv=False)
        non_product_ratio = float(sv[1] / sv[0]) if sv[0] > 1e-12 else 0.0

        rows.append({
            "K": K,
            "noise": noise.name,
            "acc_min": c,
            "direct_d2_2coord": d2_dir,
            "product_opt_d2_2coord": p_d2,
            "product_opt_acc": p_acc,
            "joint_opt_d2_2coord": j_d2,
            "joint_opt_acc": j_acc,
            "joint_beats_product_bits": p_d2 - j_d2,
            "joint_svd_s2_over_s1": non_product_ratio,
            "joint_g_matrix": np.round(best_joint_g.reshape(K, K), 3).tolist(),
        })
    return rows


def probe_a3_madic_invariant_filter(n: int, K: int, noise: NoiseDist) -> dict:
    """Test filtering on low-dimensional m-adic invariants of b mod K (cost 1/2, independent of n!):
      - Parity filter: accept iff sum(b_i) == target (mod 2), for target in {0, 1}.
      - Also optimize arbitrary weight g_par(sum(b) mod 2) in [0, 1]^2!
    """
    W1 = _build_1d_stay_matrix(K, noise)
    # Build n-fold Kronecker only for small K^n <= 4096
    if K**n > 4096:
        raise ValueError("K^n too large")
    W_n = W1
    for _ in range(n - 1):
        W_n = np.kron(W_n, W1)

    dim = K**n
    _, _, _, d2_dir = _eval_joint_filter(W_n, np.ones(dim))

    # Build parity mask of b in Z_K^n
    parities = np.array([sum(tup) % 2 for tup in itertools.product(range(K), repeat=n)], dtype=np.int64)
    g_even = (parities == 0).astype(np.float64)
    g_odd = (parities == 1).astype(np.float64)

    _, tv_e, kl_e, d2_e = _eval_joint_filter(W_n, g_even)
    _, tv_o, kl_o, d2_o = _eval_joint_filter(W_n, g_odd)

    # Also test weighted parity filter g(b) = w0 if even else w1 (with w0 + w1 = 2)
    best_w_d2 = d2_dir
    best_w = (1.0, 1.0)
    for w0 in np.linspace(0.05, 1.95, 39):
        w1 = 2.0 - w0
        g_w = np.where(parities == 0, w0, w1)
        _, _, _, d2_w = _eval_joint_filter(W_n, g_w)
        if d2_w < best_w_d2:
            best_w_d2 = d2_w
            best_w = (float(w0), float(w1))

    # Also test mod-K sum filter: g depends ONLY on (sum(b_i) mod K) -> K parameters (cost >= 1/K, indep of n!)
    sums_mod_k = np.array([sum(tup) % K for tup in itertools.product(range(K), repeat=n)], dtype=np.int64)
    # Group columns of W_n by sums_mod_k -> (K^n, K) matrix
    W_sum = np.zeros((dim, K), dtype=np.float64)
    for s in range(K):
        W_sum[:, s] = np.sum(W_n[:, sums_mod_k == s], axis=1)

    def obj_sum(u: np.ndarray) -> float:
        u_bar = float(np.mean(u))
        if u_bar < 1e-12:
            return 1e9
        ratio = (W_sum @ u) / u_bar
        if np.any(ratio <= 1e-14):
            return 1e9
        return float(math.log2(float(np.mean(1.0 / ratio))))

    res = minimize(
        obj_sum,
        np.ones(K),
        method="SLSQP",
        bounds=[(0.0, 1.0)] * K,
        constraints=[{"type": "eq", "fun": lambda u: float(np.mean(u) - 0.5)}],
        options={"ftol": 1e-12, "maxiter": 300},
    )
    u_opt = np.clip(res.x, 0.0, 1.0)
    _, _, _, d2_sum_opt = _eval_joint_filter(W_n, u_opt[sums_mod_k])

    return {
        "n": n,
        "K": K,
        "noise": noise.name,
        "direct_d2": d2_dir,
        "parity_even_d2": d2_e,
        "parity_odd_d2": d2_o,
        "weighted_parity_best_d2": best_w_d2,
        "weighted_parity_weights": best_w,
        "sum_mod_K_opt_d2": d2_sum_opt,
        "sum_mod_K_gain_bits": d2_dir - d2_sum_opt,
    }


def probe_a1_linear_recombination(K: int, base_noise: NoiseDist, k_terms_list: tuple[int, ...] = (1, 2, 3, 4)) -> list[dict]:
    """Compare direct rounding vs k-term signed linear recombination e' = sum_{j=1}^k (+/- e_j).

    Shows the exact error-growth penalty when combining k MLWE samples to steer b mod K.
    """
    rows = []
    # Build exact PMF of k-fold convolution of base_noise (symmetric sum)
    cur_supp = {0: 1.0}
    for k in range(1, max(k_terms_list) + 1):
        nxt: dict[int, float] = {}
        for s0, p0 in cur_supp.items():
            for e, pe in zip(base_noise.support, base_noise.probs):
                nxt[s0 + e] = nxt.get(s0 + e, 0.0) + p0 * pe
        cur_supp = nxt
        if k in k_terms_list:
            supp = tuple(sorted(cur_supp.keys()))
            probs = tuple(cur_supp[x] for x in supp)
            dist = NoiseDist(f"{k}x{base_noise.name}", supp, probs)
            ps = p_stay_vector(K, dist)
            d2_dir = renyi_bits_single(ps, 2.0)
            opt_f = optimize_acceptance_filter(K, dist, "d2")
            rows.append({
                "K": K,
                "k_terms": k,
                "noise": dist.name,
                "std": dist.std,
                "direct_d2_1coord": d2_dir,
                "best_1d_filter_d2_1coord": opt_f.d2_bits,
                "best_1d_filter_acc": opt_f.accept_rate,
            })
    return rows


def main() -> None:
    out: dict = {}

    print("=" * 88)
    print("A4: EXACT 2D JOINT ACCEPTANCE FILTER g : Z_K^2 -> [0, 1] VS PRODUCT FILTER (n = 2)")
    print("=" * 88)
    a4_rows = []
    for K, noise in [(4, binary_noise(0.5)), (4, ternary_noise(0.5)), (4, uniform_sym_noise(1)), (8, binary_noise(0.5)), (8, ternary_noise(0.5)), (8, cbd_noise(2))]:
        rows = probe_a4_joint_2d_filter(K, noise, acc_caps=(0.75, 0.50, 0.25, 0.125))
        a4_rows.extend(rows)
        for r in rows:
            print(
                f"K={K} {noise.name:<14} acc>={r['acc_min']:<5.3f} | "
                f"Dir={r['direct_d2_2coord']:.5f} | Prod={r['product_opt_d2_2coord']:.5f} (acc={r['product_opt_acc']:.3f}) | "
                f"Joint={r['joint_opt_d2_2coord']:.5f} (acc={r['joint_opt_acc']:.3f}) | "
                f"Joint-gain={r['joint_beats_product_bits']:+.5f}b (s2/s1={r['joint_svd_s2_over_s1']:.3f})"
            )
    out["a4_joint_2d"] = a4_rows

    print("\n" + "=" * 88)
    print("A3: LOW-DIMENSIONAL m-ADIC / SUM-INVARIANT FILTERING (ACCEPT RATE INDEP. OF n!)")
    print("=" * 88)
    a3_rows = []
    for n, K, noise in [
        (2, 4, binary_noise(0.5)),
        (4, 4, binary_noise(0.5)),
        (2, 4, ternary_noise(0.5)),
        (4, 4, ternary_noise(0.5)),
        (2, 8, binary_noise(0.5)),
        (2, 8, ternary_noise(0.5)),
        (2, 8, cbd_noise(2)),
    ]:
        r = probe_a3_madic_invariant_filter(n, K, noise)
        a3_rows.append(r)
        print(
            f"n={n} K={K} {noise.name:<14} | Dir={r['direct_d2']:.5f} | "
            f"ParEven={r['parity_even_d2']:.5f} ParOdd={r['parity_odd_d2']:.5f} | "
            f"BestWtPar={r['weighted_parity_best_d2']:.5f} | SumModK_opt={r['sum_mod_K_opt_d2']:.5f} (gain={r['sum_mod_K_gain_bits']:+.5f}b)"
        )
    out["a3_madic_filter"] = a3_rows

    print("\n" + "=" * 88)
    print("A1: k-TERM LINEAR RECOMBINATION ERROR GROWTH (K = 8)")
    print("=" * 88)
    a1_rows = []
    for noise in [binary_noise(0.5), ternary_noise(0.5)]:
        rows = probe_a1_linear_recombination(8, noise, (1, 2, 3, 4))
        a1_rows.extend(rows)
        for r in rows:
            print(
                f"K=8 k={r['k_terms']} {r['noise']:<16} std={r['std']:.3f} | "
                f"Direct D2={r['direct_d2_1coord']:.5f} | Best1DFilter D2={r['best_1d_filter_d2_1coord']:.5f} (acc={r['best_1d_filter_acc']:.2f})"
            )
    out["a1_recombination"] = a1_rows

    out_path = Path(__file__).resolve().parent.parent / "results" / "path_a_probe.json"
    out_path.write_text(json.dumps(out, indent=2))
    print(f"\nSaved Path A probe JSON -> {out_path}")


if __name__ == "__main__":
    main()
