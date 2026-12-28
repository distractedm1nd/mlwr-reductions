"""Phase 0 Empirical & Barrier Audit Runner.

Computes exact SOTA baseline numbers across:
  1. Direct-rounding divergences (TV, KL, R_2, BGM+16, Optimal Renyi-alpha, Exact Neyman-Pearson)
     on toy, Kopis-768, Kopis-1024, SMAUG-128, and polynomial regimes (K = 256, 4096, 65536).
  2. Path B Noise-Shape Optimization: compares standard distributions (Binary, Ternary, Uniform,
     CBD, Discrete Gaussian) against numerically optimal chi* at matched Shannon entropy & variance.
  3. Path A Probabilistic Acceptance-Filter Optimization: tests whether ANY single-sample
     rejection profile g : Z_K -> [0, 1] beats direct rounding (g == 1) in D_2, KL, or TV!
  4. Power-of-Two Cyclotomic Ring R_{2^k} = Z_{2^k}[x]/(x^n+1) exact unit & LHL parity-bias audit.
  5. Lossy-mode (AKPW13 / BGM+16 Thm 2) entropic feasibility audit on Kopis-768 & higher ranks.

Writes structured JSON to `results/phase0_audit.json` and prints crisp tables to stdout.
"""

from __future__ import annotations

from dataclasses import asdict
import json
from pathlib import Path
import sys
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from lab.barriers import (
    check_pointwise_map_on_toy,
    evaluate_acceptance_filter,
    optimize_acceptance_filter,
)
from lab.divergences import analyze_direct_rounding, optimal_renyi_search_loss, renyi_bits_single
from lab.optimize_noise import (
    audit_lossy_mode_feasibility,
    optimize_noise_and_alpha_for_search,
    optimize_noise_for_renyi,
)
from lab.power2_ring import analyze_small_ring_lhl, verify_unit_theorem_exhaustive
from lab.rounding import (
    binary_noise,
    cbd_noise,
    discrete_gaussian_noise,
    p_stay_vector,
    round_floor,
    ternary_noise,
    uniform_onesided_noise,
    uniform_sym_noise,
)
from lab.schemes import SCHEMES


def run_all() -> dict:
    results: dict = {}

    print("=" * 88)
    print("1. DIRECT ROUNDING SOTA AUDIT (BGM+16 vs Exact R2 vs Opt-Renyi vs Exact Neyman-Pearson)")
    print("=" * 88)
    direct_rows = []
    configs = [
        ("kopis-768-pk", [binary_noise(0.5), ternary_noise(0.5), uniform_sym_noise(1), cbd_noise(1), cbd_noise(2), discrete_gaussian_noise(1.0, 4), uniform_sym_noise(2)]),
        ("kopis-1024-pk", [binary_noise(0.5), ternary_noise(0.5), uniform_sym_noise(1), cbd_noise(2)]),
        ("smaug-128-pk", [binary_noise(0.5), ternary_noise(0.5), uniform_sym_noise(1)]),
        ("poly-k256", [ternary_noise(0.5), cbd_noise(2), discrete_gaussian_noise(1.5, 8), uniform_sym_noise(4), discrete_gaussian_noise(3.2, 16)]),
        ("poly-k4096", [cbd_noise(2), discrete_gaussian_noise(3.2, 18), uniform_sym_noise(8), discrete_gaussian_noise(8.0, 40)]),
        ("poly-k65536", [discrete_gaussian_noise(3.2, 18), discrete_gaussian_noise(8.0, 40), discrete_gaussian_noise(32.0, 160)]),
    ]
    header = f"{'Scheme':<15} {'K':>6} {'N':>5} {'Noise':<14} {'H(e)':>5} {'TV_N':>8} {'BGM_req':>8} {'R2_req':>8} {'OptR_a':>6} {'OptR_req':>8} {'NP_req':>8}"
    print(header)
    print("-" * len(header))
    for sname, noises in configs:
        sc = SCHEMES[sname]
        K = sc.bin_width
        assert K is not None
        for noise in noises:
            rep = analyze_direct_rounding(K=K, N=sc.num_coords, noise=noise, target_lwr_bits=sc.target_security_bits)
            direct_rows.append({"scheme": sname, **asdict(rep)})
            bgm_s = f"{rep.bgm16_req_lwe_bits:8.1f}" if np.isfinite(rep.bgm16_req_lwe_bits) else "     inf"
            print(
                f"{sname:<15} {K:>6} {sc.num_coords:>5} {noise.name:<14} {noise.shannon_entropy_bits:>5.2f} "
                f"{rep.tv_n:>8.4f} {bgm_s} {rep.exact_r2_req_lwe_bits:>8.1f} "
                f"{rep.opt_renyi_alpha:>6.2f} {rep.opt_renyi_req_lwe_bits:>8.1f} {rep.neyman_pearson_req_lwe_bits:>8.1f}"
            )
    results["direct_rounding"] = direct_rows

    print("\n" + "=" * 88)
    print("2. PATH B: OPTIMAL NOISE SHAPE chi* AT MATCHED ENTROPY / VARIANCE (K=8, K=256)")
    print("=" * 88)
    opt_rows = []
    # Match against CBD_2 (H = 2.0306 bits, Var = 1.0) and Ternary(0.5) (H = 1.5 bits, Var = 0.5)
    # and Discrete Gaussian sigma=1.5 (H ~ 2.63 bits, Var = 2.25)
    benchmarks = [
        (8, 768, 128.0, "entropy", 1.0, 2, binary_noise(0.5)),
        (8, 768, 128.0, "min_entropy", 1.0, 2, binary_noise(0.5)),
        (8, 768, 128.0, "entropy", 1.5, 2, ternary_noise(0.5)),
        (8, 768, 128.0, "min_entropy", 1.0, 2, ternary_noise(0.5)),
        (8, 768, 128.0, "entropy", cbd_noise(2).shannon_entropy_bits, 3, cbd_noise(2)),
        (8, 768, 128.0, "variance", 0.5, 2, ternary_noise(0.5)),
        (8, 768, 128.0, "variance", 1.0, 3, cbd_noise(2)),
        (256, 768, 128.0, "entropy", discrete_gaussian_noise(3.2, 16).shannon_entropy_bits, 12, discrete_gaussian_noise(3.2, 16)),
        (256, 768, 128.0, "variance", discrete_gaussian_noise(3.2, 16).variance, 12, discrete_gaussian_noise(3.2, 16)),
    ]
    for K, N, lam, ctype, cval, B, ref_noise in benchmarks:
        ref_ps = p_stay_vector(K, ref_noise)
        ref_d2 = renyi_bits_single(ref_ps, 2.0)
        ref_req, ref_a, _ = optimal_renyi_search_loss(ref_ps, N, lam)

        opt_d2 = optimize_noise_for_renyi(K, B, ctype, cval, alpha=2.0, symmetric=False)
        opt_req, opt_a, opt_joint = optimize_noise_and_alpha_for_search(
            K, B, N, lam, ctype, cval, symmetric=False
        )
        ratio_d2 = ref_d2 / opt_d2.d2_single_bits if opt_d2.d2_single_bits > 0 else float("inf")
        print(
            f"K={K:<3} {ctype:<8}>={cval:<5.2f} vs {ref_noise.name:<14} | "
            f"D2: {ref_d2:.5f} -> {opt_d2.d2_single_bits:.5f} ({ratio_d2:.2f}x tighter) | "
            f"ReqLWE: {ref_req:.1f} -> {opt_req:.1f} bits (a*={opt_a:.2f})"
        )
        if B <= 3:
            p_str = ", ".join(f"{e}:{pr:.3f}" for e, pr in zip(opt_d2.noise.support, opt_d2.noise.probs) if pr > 1e-3)
            print(f"    chi*(D2): {{{p_str}}}")
        opt_rows.append({
            "K": K,
            "N": N,
            "constraint_type": ctype,
            "constraint_value": cval,
            "ref_name": ref_noise.name,
            "ref_d2_single": ref_d2,
            "opt_d2_single": opt_d2.d2_single_bits,
            "d2_improvement_factor": ratio_d2,
            "ref_req_lwe_bits": ref_req,
            "opt_req_lwe_bits": opt_req,
            "opt_alpha": opt_a,
            "opt_d2_probs": dict(zip(opt_d2.noise.support, opt_d2.noise.probs)),
        })
    results["noise_optimization"] = opt_rows

    print("\n" + "=" * 88)
    print("3. PATH A: PROBABILISTIC ACCEPTANCE FILTER g : Z_K -> [0, 1] VS DIRECT ROUNDING")
    print("=" * 88)
    filter_rows = []
    for K, noise in [
        (8, binary_noise(0.5)),
        (8, ternary_noise(0.5)),
        (8, uniform_sym_noise(1)),
        (8, cbd_noise(2)),
        (8, uniform_sym_noise(2)),
        (16, uniform_sym_noise(2)),
        (16, cbd_noise(2)),
    ]:
        direct = evaluate_acceptance_filter(K, noise, np.ones(K), "direct")
        opt_d2 = optimize_acceptance_filter(K, noise, "d2")
        opt_kl = optimize_acceptance_filter(K, noise, "kl")
        opt_tv = optimize_acceptance_filter(K, noise, "tv")
        # Also evaluate classic safe-interior hard rejection [B, K-1-B] if K > 2B
        B = noise.max_abs
        safe_d2 = float("inf")
        safe_acc = 0.0
        if K > 2 * B:
            g_safe = np.zeros(K)
            g_safe[B : K - B] = 1.0
            safe_rep = evaluate_acceptance_filter(K, noise, g_safe, "safe_interior")
            safe_d2 = safe_rep.d2_bits
            safe_acc = safe_rep.accept_rate
        print(
            f"K={K:<2} {noise.name:<12} | Direct D2={direct.d2_bits:.5f} KL={direct.kl_bits:.5f} TV={direct.tv_vs_lwr:.4f} | "
            f"Opt-g D2={opt_d2.d2_bits:.5f} ({direct.d2_bits/opt_d2.d2_bits:.2f}x, acc={opt_d2.accept_rate:.2f}) "
            f"KL={opt_kl.kl_bits:.5f} ({direct.kl_bits/opt_kl.kl_bits:.2f}x) TV={opt_tv.tv_vs_lwr:.4f} | "
            f"SafeInt D2={safe_d2:.5f} (acc={safe_acc:.2f})"
        )
        print(f"    g*(D2) = {[round(v, 3) for v in opt_d2.g]}")
        filter_rows.append({
            "K": K,
            "noise": noise.name,
            "direct": asdict(direct),
            "opt_d2": asdict(opt_d2),
            "opt_kl": asdict(opt_kl),
            "opt_tv": asdict(opt_tv),
            "d2_speedup": direct.d2_bits / opt_d2.d2_bits if opt_d2.d2_bits > 0 else float("inf"),
            "kl_speedup": direct.kl_bits / opt_kl.kl_bits if opt_kl.kl_bits > 0 else float("inf"),
            "safe_interior_d2": safe_d2,
            "safe_interior_acc": safe_acc,
        })
    results["acceptance_filters"] = filter_rows

    print("\n" + "=" * 88)
    print("4. POWER-OF-TWO CYCLOTOMIC RING R_{2^k} = Z_{2^k}[x]/(x^n+1) ALGEBRA & LHL AUDIT")
    print("=" * 88)
    ring_units = [verify_unit_theorem_exhaustive(n, lk) for (n, lk) in [(2, 3), (2, 4), (4, 2), (4, 3)]]
    for u in ring_units:
        print(f"Exhaustive R_{{2^{int(np.log2(u['q']))}}} (n={u['n']}): |R|={u['ring_size']}, units={u['units']} ({u['unit_fraction']:.3f}), exact_half={u['exact_half_units']}")
    ring_lhl = []
    for n, ell, lq, lp, sv in [
        (2, 1, 3, 1, (-1, 0, 1)),
        (2, 2, 3, 1, (-1, 0, 1)),
        (2, 3, 3, 1, (-1, 0, 1)),
        (2, 2, 4, 2, (-1, 0, 1)),
        (4, 1, 3, 1, (-1, 0, 1)),
        (4, 2, 3, 1, (0, 1)),
    ]:
        rep = analyze_small_ring_lhl(n=n, ell=ell, log2_q=lq, log2_p=lp, secret_vals=sv)
        ring_lhl.append(asdict(rep))
        print(
            f"n={n} ell={ell} q={rep.q} p={rep.p} s in {sv}: "
            f"Pr[s in m^ell]={rep.prob_all_s_in_maximal_ideal:.4f}, "
            f"TV(<a,s>|good)={rep.exact_tv_as_to_uniform_given_good_s:.5f}, "
            f"TV(<a,s> all)={rep.exact_tv_as_to_uniform_overall:.5f}, "
            f"TV(mod K)={rep.exact_tv_offsets_mod_K_overall:.5f}, "
            f"Pr[even sum]={rep.parity_bias_prob_even_sum_offsets:.4f}"
        )
    results["power2_ring"] = {"exhaustive_units": ring_units, "lhl_regularity": ring_lhl}

    print("\n" + "=" * 88)
    print("5. LOSSY MODE (AKPW13 / BGM+16 THM 2) FEASIBILITY AUDIT")
    print("=" * 88)
    lossy_rows = []
    for label, n, ell, k, q, p, N_c, h_s_coord, es_b in [
        ("Kopis-768 (CBD4, k=1)", 256, 3, 1, 8192, 1024, 768, 1.87, 4.0),
        ("Kopis-768 (Unif s, k=1, B_Es=4?)", 256, 3, 1, 8192, 1024, 768, 13.0, 4.0),
        ("Rank-8 CBD4 (k=1, K=8)", 256, 8, 1, 8192, 1024, 768, 1.87, 4.0),
        ("Rank-10 CBD4 (k=1, K=64)", 256, 10, 1, 65536, 1024, 768, 1.87, 4.0),
    ]:
        rep = audit_lossy_mode_feasibility(n, ell, k, q, p, N_c, h_s_coord, es_b)
        lossy_rows.append({"label": label, **asdict(rep)})
        print(
            f"{label:<34} | H(s)={rep.secret_min_entropy_bits:7.1f} - Cs={rep.leak_Cs_bits:6.1f} "
            f"- border={rep.expected_border_coords:5.1f} = rem {rep.remaining_entropy_bits:7.1f} bits "
            f"(LHL ok: {rep.feasible_for_lhl})"
        )
    results["lossy_feasibility"] = lossy_rows

    out_path = Path(__file__).resolve().parent.parent / "results" / "phase0_audit.json"
    out_path.write_text(json.dumps(results, indent=2, default=str))
    print(f"\nSaved full Phase 0 audit JSON -> {out_path}")
    return results


if __name__ == "__main__":
    run_all()
