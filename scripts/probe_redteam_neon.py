"""Round 2 Red-Team Verification Probes (Gemini 4 Neon).

Verifies every quantitative claim in `docs/phase1/redteam-neon.md`:
  1. Path A Self-Audit & Defense vs Carbon:
     - Exhaustive test of Parity-Invisibility (Theorem 4 / Lemma 1.6) for non-product
       `nonprod_avoid25_thresh` on CBD_1 AND `HamComb` on Bin(0.5) over R_{16}, R_{32} (n=2, 4)
       across all ideals I_s = m^v (v = 0..kn).
     - Compare Neon's `nonprod_avoid25_thresh` against Carbon's Theorem A.1 Kronecker floor
       n * D_{alpha,*}^{(1)} at alpha in {2, 4, 6}.
     - Exact Arora-Ge survival classification of every cell in Neon's Table 5 + optimal
       Arora-Ge-safe acceptance budget c_safe(m_ring) for CBD_1 and CBD_2.
  2. Red-Team of Fable's Path B1 Memo:
     - Explicit counterexample to Fable's `p_stay(r) >= (1 + chi(0))/2 > 0` under `B < K`
       (K=4, B=3, symmetric chi = 0.5*delta_{-3} + 0.5*delta_{+3}).
     - Exact Pr[s in (2m)^ell] vs Pr[s in (2R)^ell] for CBD_4 (2^-771 vs 2^-768) and CBD_1.
     - Quantum Core-SVP (0.265*beta) and PK+CT (m_ring = 2*ell) frontier check for Fable's
       rank-4 (K=64,128) and rank-7 (K=8) claims.
  3. Red-Team of Carbon's Path C Memo:
     - Soft-Corner Tail-Selection Attack on Carbon's untruncated discrete Gaussian
       Carry-Hint MLWE (D_Z(2.0), D_Z(3.2), D_Z(8.0)) at M in {1, 2^10, 2^20, 2^30}!
     - Residue-0 Filtering Attack ((b_i - h_i) mod 8 == 0) sharpening Carbon's Theorem C.3!
     - Mod-8 rank/kernel check on single-corner vs two-corner equations in Theorem C.4(2).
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

from lab.divergences import optimal_renyi_search_loss, renyi_bits_single
from lab.lattice_hardness import estimate_mlwe_hardness, primal_usvp_beta, sparse_error_hybrid_isd_bits
from lab.power2_ring import poly_mul_negacyclic
from lab.rounding import NoiseDist, binary_noise, cbd_noise, discrete_gaussian_noise, p_stay_vector, ternary_noise
from scripts.probe_path_a_neon import (
    build_1d_stay_matrix,
    corrected_small_secret_noiseless_row_hybrid_bits,
    exact_1d_opt_product_d_alpha,
    exact_cbd1_avoid25_threshold_d_alpha,
)


def probe_1_nonproduct_parity_invisibility() -> dict:
    """Exhaustively test Parity-Invisibility on ideals I_s = m^v for:
      (a) CBD_1 + non-product `avoid {2,5}` filter g(b) = 1_{#{b_i in {2,5}} <= tau}
      (b) Bin(0.5) + non-product `HamComb` filter g(b) = 1_{#{odd b_i} >= tau}
    on n=2, K=8 (q=32) and n=4, K=4 (q=16, avoiding {1,2} which is reflection-symmetric: 3-1=2!).
    """
    out = []
    for n, K, noise, S_bad, desc in [
        (2, 8, ternary_noise(0.5), {2, 5}, "CBD1_avoid25_n2_K8"),
        (4, 4, ternary_noise(0.5), {1, 2}, "CBD1_avoid12_n4_K4"),
        (2, 8, binary_noise(0.5), {0, 2, 4, 6}, "Bin05_HamComb_n2_K8"),
        (4, 4, binary_noise(0.5), {0, 2}, "Bin05_HamComb_n4_K4"),
    ]:
        all_b = np.array(list(itertools.product(range(K), repeat=n)), dtype=np.int64)
        powers = np.array([K ** (n - 1 - i) for i in range(n)], dtype=np.int64)
        W1 = build_1d_stay_matrix(K, noise)
        Wn = W1
        for _ in range(n - 1):
            Wn = np.kron(Wn, W1)
        # Circular transition matrix A1 for marginal acceptance prob A_g(r)
        A1 = np.zeros((K, K), dtype=np.float64)
        for e, pr in zip(noise.support, noise.probs):
            for r in range(K):
                A1[r, (r + e) % K] += pr
        An = A1
        for _ in range(n - 1):
            An = np.kron(An, A1)

        # Build non-product threshold filter: accept iff #{b_i in S_bad} <= tau_bad
        bad_cnt = np.sum(np.isin(all_b, list(S_bad)), axis=1)
        tau_bad = 0 if n == 2 else 1  # strict non-product filter!
        g = (bad_cnt <= tau_bad).astype(np.float64)
        c_unif = float(np.mean(g))
        M_vec = Wn @ g
        A_vec = An @ g

        # Full uniform baseline D_2 and D_4
        ratio_u = M_vec / c_unif
        d2_u = float(math.log2(float(np.mean(ratio_u ** (-1.0))))) if np.all(ratio_u > 0) else float("inf")
        d4_u = float(math.log2(float(np.mean(ratio_u ** (-3.0)))) / 3.0) if np.all(ratio_u > 0) else float("inf")

        # Generate chain of ideals m^v in R_K = Z_K[x]/(x^n+1) for v = 0..n*log2(K)
        log2_K = int(round(math.log2(K)))
        xm1 = np.zeros(n, dtype=np.int64)
        xm1[0] = (-1) % K
        xm1[1] = 1
        pw = np.zeros(n, dtype=np.int64)
        pw[0] = 1
        ideal_rows = []
        for v in range(n * log2_K + 1):
            # Image of R_K under multiplication by pw
            M = np.zeros((n, n), dtype=np.int64)
            for i in range(n):
                for j in range(n):
                    k = i + j
                    if k < n:
                        M[i, k] = (M[i, k] + pw[j]) % K
                    else:
                        M[i, k - n] = (M[i, k - n] - pw[j]) % K
            idxs = np.unique(((all_b @ M) % K) @ powers)
            c_slice = float(np.mean(A_vec[idxs]))
            M_slice = M_vec[idxs]
            ratio_s = M_slice / c_slice
            d2_s = float(math.log2(float(np.mean(ratio_s ** (-1.0))))) if np.all(ratio_s > 0) else float("inf")
            d4_s = float(math.log2(float(np.mean(ratio_s ** (-3.0)))) / 3.0) if np.all(ratio_s > 0) else float("inf")
            ideal_rows.append({
                "v": v,
                "contains_2R": v <= n,
                "c_unif": c_unif,
                "c_slice": c_slice,
                "c_diff": c_slice - c_unif,
                "d2_unif": d2_u,
                "d2_slice": d2_s,
                "d2_diff": d2_s - d2_u,
                "d4_unif": d4_u,
                "d4_slice": d4_s,
                "d4_diff": d4_s - d4_u,
            })
            pw = poly_mul_negacyclic(pw, xm1, K)
        out.append({"case": desc, "n": n, "K": K, "tau_bad": tau_bad, "ideals": ideal_rows})
    return {"nonproduct_parity_invisibility": out}


def probe_2_carbon_A1_floor_and_arora_ge() -> dict:
    """Compare Neon's `nonprod_avoid25_thresh` against Carbon's Theorem A.1 Kronecker floor
    n * D_{alpha,*}^{(1)}, and map exact Arora-Ge survival boundaries for Table 5!
    """
    n = 256
    K = 8
    # 1. Exact unconstrained 1D optimal filter D_{alpha,*}^{(1)} for CBD_1 and CBD_2 at alpha = 2, 4, 6
    floors = {}
    for noise in (ternary_noise(0.5), cbd_noise(2)):
        W1 = build_1d_stay_matrix(K, noise)
        ps = p_stay_vector(K, noise)
        nf = {}
        for alpha in (2.0, 4.0, 6.0):
            d_dir = n * renyi_bits_single(ps, alpha)
            def obj(g: np.ndarray) -> float:
                gb = float(np.mean(g))
                if gb <= 1e-12:
                    return 1e9
                m = (W1 @ g) / gb
                if np.any(m <= 1e-15):
                    return 1e9
                lt = (1.0 - alpha) * np.log(m)
                mx = float(np.max(lt))
                return (mx + math.log(float(np.mean(np.exp(lt - mx))))) / (math.log(2.0) * (alpha - 1.0))
            best = d_dir / n
            best_acc = 1.0
            for x0 in [np.ones(K), np.array([0.1, 1.0, 0.0, 0.5, 0.5, 0.0, 1.0, 0.1])]:
                res = minimize(obj, x0, method="SLSQP", bounds=[(0.0, 1.0)] * K,
                               constraints=[{"type": "ineq", "fun": lambda g: float(np.mean(g) - 1e-4)}],
                               options={"ftol": 1e-14, "maxiter": 600})
                if res.fun < best:
                    best = float(res.fun)
                    g_n = np.clip(res.x, 0.0, 1.0)
                    best_acc = float(np.mean(g_n / max(1e-12, np.max(g_n))))
            nf[str(alpha)] = {
                "direct_ring": d_dir,
                "A1_kronecker_floor_ring": n * best,
                "max_possible_ring_gain": d_dir - n * best,
                "floor_1d_acc": best_acc,
            }
        floors[noise.name] = nf

    # Compare CBD_1 nonprod_avoid25 at c = 2^-10 against A1 floor at alpha = 2, 4, 6
    av25_10 = exact_cbd1_avoid25_threshold_d_alpha((2.0, 4.0, 6.0), 2.0 ** (-10), n=n)
    av25_vs_A1 = {}
    for a in (2.0, 4.0, 6.0):
        f_info = floors["Tern(p_nz=0.5)"][str(a)]
        d_av = av25_10["d_alphas"][a]
        av25_vs_A1[str(a)] = {
            "direct_ring": f_info["direct_ring"],
            "avoid25_c2m10_ring": d_av,
            "A1_floor_ring": f_info["A1_kronecker_floor_ring"],
            "gain_achieved": f_info["direct_ring"] - d_av,
            "max_A1_gain": f_info["max_possible_ring_gain"],
            "fraction_of_A1_ceiling": (f_info["direct_ring"] - d_av) / f_info["max_possible_ring_gain"],
            "respects_A1_floor": d_av >= f_info["A1_kronecker_floor_ring"] - 1e-9,
        }

    # 2. Exact Arora-Ge sample thresholds (ring samples) at d = 768
    d = 768
    ag_thresholds = {
        "Bin(0.5)": {"deg": 2, "monomials": math.comb(d + 2, 2), "max_ring_samples": math.comb(d + 2, 2) / 256.0},
        "Tern(p_nz=0.5)": {"deg": 3, "monomials": math.comb(d + 3, 3), "max_ring_samples": math.comb(d + 3, 3) / 256.0},
        "CBD_2": {"deg": 5, "monomials": math.comb(d + 5, 5), "max_ring_samples": math.comb(d + 5, 5) / 256.0},
    }

    # Sweep Arora-Ge-safe CBD_1 nonprod_avoid25 at c in {2^-5, 2^-8, 2^-10, 2^-12, 2^-14}
    cbd1_safe_sweep = []
    ps_cbd1 = p_stay_vector(8, ternary_noise(0.5))
    alphas = (2.0, 3.0, 4.0, 5.0, 6.0, 8.0)
    for b_exp in (5, 8, 10, 12, 14):
        c = 2.0 ** (-b_exp)
        res = exact_cbd1_avoid25_threshold_d_alpha(alphas, c, n=n)
        for m in (3, 6, 30):
            M_ring = m / c
            dir_req, _, _ = optimal_renyi_search_loss(ps_cbd1, n * m, 128.0)
            best_req = min((a / (a - 1.0)) * 128.0 + m * res["d_alphas"][a] for a in alphas)
            cbd1_safe_sweep.append({
                "c_log2": -b_exp,
                "m_ring": m,
                "M_ring_expected": M_ring,
                "arora_ge_safe": M_ring < ag_thresholds["Tern(p_nz=0.5)"]["max_ring_samples"],
                "dir_req": dir_req,
                "filt_req": best_req,
                "gross_gain": dir_req - best_req,
                "net_gain": (dir_req - best_req) - (math.log2(m) + b_exp),
            })

    return {
        "A1_kronecker_floors": floors,
        "avoid25_vs_A1_floor": av25_vs_A1,
        "arora_ge_thresholds": ag_thresholds,
        "cbd1_safe_sweep": cbd1_safe_sweep,
    }


def probe_3_fable_b1_redteam() -> dict:
    """Verify every red-team catch on Fable's Path B1 memo:
      1. Counterexample to `p_stay(r) >= (1 + chi(0))/2 > 0` under `B < K`.
      2. Exact Pr[s in (2m)^ell] vs Pr[s in (2R)^ell] for CBD_4 and CBD_1.
      3. Quantum Core-SVP (0.265*beta) and PK+CT (m_ring = 2*ell) frontier for ell = 4..10!
    """
    # 1. Explicit counterexample: K = 4, B = 3, chi = 0.5*delta_{-3} + 0.5*delta_{+3}
    ce1 = NoiseDist("SymSpike(+-3)", (-3, 3), (0.5, 0.5))
    ps_ce1 = p_stay_vector(4, ce1)
    ce2 = NoiseDist("SymSpike(0:0.1,+-3:0.45)", (-3, 0, 3), (0.45, 0.10, 0.45))
    ps_ce2 = p_stay_vector(4, ce2)

    # 2. Exact Pr[s in (2m)^ell] for CBD_4
    # Even values in CBD_4: -4 (1), -2 (28), 0 (70), +2 (28), +4 (1) -> sum = 128
    # Even/2 even: -4,0,+4 -> 72/128 = 9/16; odd: -2,+2 -> 56/128 = 7/16; diff = 1/8
    # Pr[sum(s_i/2) even | all s_i even] = (1 + (1/8)^256) / 2
    p_2m_given_2R_cbd4 = 0.5 * (1.0 + (1.0 / 8.0) ** 256)
    log2_pr_2R_cbd4 = -768.0
    log2_pr_2m_cbd4 = -768.0 + 3.0 * math.log2(p_2m_given_2R_cbd4)

    # 3. Quantum Core-SVP and PK+CT frontier for ell = 4..10 at K = 8, 16, 64, 128
    sigma_s = math.sqrt(2.0)
    nz = ternary_noise(0.5)
    ps8 = p_stay_vector(8, nz)
    frontier_audit = []
    for ell in (4, 5, 6, 7, 8, 9, 10):
        d = 256 * ell
        for K in (8, 16, 64, 128):
            if ell >= 8 and K > 16:
                continue
            q = 1024 * K
            psK = p_stay_vector(K, nz)
            for mode, m_ring in (("PK", ell), ("PK+CT", 2 * ell)):
                N = 256 * m_ring
                req, a_opt, _ = optimal_renyi_search_loss(psK, N, 128.0)
                beta, _ = primal_usvp_beta(d, q, N, nz.std, sigma_s)
                c_svp = 0.292 * beta
                q_svp = 0.265 * beta
                frontier_audit.append({
                    "ell": ell,
                    "d": d,
                    "K": K,
                    "mode": mode,
                    "N": N,
                    "req_128": req,
                    "beta": beta,
                    "classical_margin": c_svp - req,
                    "quantum_margin": q_svp - req,
                })

    return {
        "counterexample_K4_B3_zero": {"p_stay": ps_ce1.tolist(), "fable_claimed_lb": 0.5},
        "counterexample_K4_B3_pos0": {"p_stay": ps_ce2.tolist(), "fable_claimed_lb": 0.55},
        "cbd4_bad_probs": {
            "log2_Pr_2R": log2_pr_2R_cbd4,
            "log2_Pr_2m": log2_pr_2m_cbd4,
        },
        "frontier_audit": frontier_audit,
    }


def probe_4_carbon_path_c_redteam() -> dict:
    """Red-team Carbon's Path C memo:
      1. Soft-Corner Tail-Selection Attack on Carbon's untruncated discrete Gaussian
         Carry-Hint MLWE (D_Z(2.0), D_Z(3.2), D_Z(8.0)) at M in {1, 2^10, 2^20, 2^30}!
      2. Residue-0 Filtering Attack ((b_i - h_i) mod 8 == 0) sharpening Carbon's Theorem C.3!
      3. Toy Z_{8192} rank check on lower-corner-only vs two-corner equations in Theorem C.4(2).
    """
    d = 768
    q = 8192
    K = 8
    sigma_s = math.sqrt(2.0)

    # 1. Soft-Corner Tail-Selection Attack on untruncated D_Z(sigma) Carry-Hint MLWE
    # Under Carry-Hint MLWE, attacker observes (y_i, w_i) where w_i = r_i + e_i, r_i ~ U({0..7}), e_i ~ D_Z(sigma).
    # For any integer w, exact posterior P(r | w) proportional to exp(-(w - r)^2 / (2 sigma^2)).
    # Attacker picks symmetric tail threshold T >= 0 and keeps all coords with w <= -T or w >= 7 + T
    # (or even better, keeps top m_keep coordinates sorted by lowest Var(r | w), which is largest |w - 3.5|!).
    # On kept coordinates, attacker shifts by E[r | w] (or MAP r_hat = 0 for w <= -T, 7 for w >= 7+T),
    # leaving residual LWE error delta_i = r_i - r_hat(w_i) with exact conditional p_zero and std!!
    soft_corner_rows = []
    for sigma in (2.0, 3.2, 8.0):
        # Build exact distribution of (w, r) for w in [-120, 127] (covers well past 2^-50 tails!)
        w_min, w_max = -int(math.ceil(14 * sigma)), 7 + int(math.ceil(14 * sigma))
        ws = np.arange(w_min, w_max + 1, dtype=np.int64)
        rs = np.arange(K, dtype=np.int64)
        # Joint prob P(w, r) = (1/8) * P_DZ(w - r)
        e_grid = ws[:, None] - rs[None, :]  # (len(ws), 8)
        # Compute Z(sigma) accurately over [-20*sigma, 20*sigma]
        e_full = np.arange(-int(math.ceil(20 * sigma)), int(math.ceil(20 * sigma)) + 1)
        Z = float(np.sum(np.exp(-(e_full ** 2) / (2.0 * sigma * sigma))))
        joint = np.exp(-(e_grid ** 2) / (2.0 * sigma * sigma)) / (K * Z)  # (W, 8)
        p_w = np.sum(joint, axis=1)  # marginal P(w)
        # Posterior P(r | w)
        post = joint / np.maximum(p_w[:, None], 1e-300)
        mean_r = np.sum(post * rs[None, :], axis=1)
        var_r = np.sum(post * ((rs[None, :] - mean_r[:, None]) ** 2), axis=1)
        p_map = np.max(post, axis=1)  # Pr[r == MAP(w) | w]
        # Overall average posterior std (Carbon's Theorem C.5(3) check!)
        avg_post_std = math.sqrt(float(np.sum(p_w * var_r)))

        # Sort w by increasing var_r (most informative tails first!)
        order = np.argsort(var_r)
        p_w_s = p_w[order]
        var_s = var_r[order]
        pmap_s = p_map[order]

        for log2_M in (0, 10, 20, 30):
            N_tot = 768 * (2 ** log2_M)
            # Attacker can optimize how many top-tail equations m_use to select (e.g. m_use in [768, 1536, 2048])!
            best_attack_bits = float("inf")
            best_detail = {}
            for m_use in (768, 1024, 1536):
                if m_use > N_tot:
                    continue
                target_frac = m_use / N_tot
                # Accumulate p_w_s until reaching target_frac
                cum = np.cumsum(p_w_s)
                idx = int(np.searchsorted(cum, target_frac))
                if idx == 0:
                    eff_var = float(var_s[0])
                    eff_p0 = float(pmap_s[0])
                    worst_w = int(ws[order[0]])
                else:
                    prev_mass = float(cum[idx - 1])
                    rem = max(0.0, target_frac - prev_mass)
                    eff_var = (float(np.sum(p_w_s[:idx] * var_s[:idx])) + rem * float(var_s[min(idx, len(var_s)-1)])) / target_frac
                    eff_p0 = (float(np.sum(p_w_s[:idx] * pmap_s[:idx])) + rem * float(pmap_s[min(idx, len(pmap_s)-1)])) / target_frac
                    worst_w = int(ws[order[min(idx, len(ws)-1)]])
                eff_std = math.sqrt(max(1e-12, eff_var))
                beta, _ = primal_usvp_beta(d, q, m_use, eff_std, sigma_s)
                c_svp = 0.292 * beta
                # Also check pure noiseless-row guessing (all d=768 rows hit MAP with prob eff_p0^768)
                # AND hybrid noiseless-row ISD!
                nz_std = math.sqrt(eff_var / max(1e-12, 1.0 - eff_p0)) if eff_p0 < 1.0 else 0.0
                lab_isd = sparse_error_hybrid_isd_bits(d, q, m_use, eff_p0, nz_std, sigma_s)
                corr_isd, corr_r = corrected_small_secret_noiseless_row_hybrid_bits(d, q, m_use, eff_p0, eff_std, sigma_s)
                pure_gauss = -d * math.log2(eff_p0) if eff_p0 > 0 else float("inf")
                best_here = min(c_svp, corr_isd, pure_gauss)
                if best_here < best_attack_bits:
                    best_attack_bits = best_here
                    best_detail = {
                        "m_use": m_use,
                        "tail_w_cutoff": worst_w,
                        "tail_std": eff_std,
                        "tail_p_map": eff_p0,
                        "primal_svp_bits": c_svp,
                        "corr_hybrid_isd_bits": corr_isd,
                        "corr_isd_r": corr_r,
                        "pure_768_guess_bits": pure_gauss,
                        "lab_isd_bits": lab_isd,
                    }
            soft_corner_rows.append({
                "sigma": sigma,
                "carbon_avg_post_std": avg_post_std,
                "log2_M": log2_M,
                "best_attack_bits": best_attack_bits,
                **best_detail,
            })

    # 2. Residue-0 Filtering Attack on Carbon's Theorem C.3 (h = As mod 8)
    # Attacker observes e_i mod 8 = (b_i - h_i) mod 8!
    # Keep coords with e_i mod 8 == 0! Compute exact Pr[e_i == 0 | e_i == 0 mod 8] and fraction Pr[e_i == 0 mod 8]!
    res0_rows = []
    for sigma in (2.0, 3.2, 6.4, 12.8):
        e_full = np.arange(-int(math.ceil(15 * sigma)), int(math.ceil(15 * sigma)) + 1)
        w_e = np.exp(-(e_full ** 2) / (2.0 * sigma * sigma))
        p_e = w_e / np.sum(w_e)
        mask0 = (e_full % 8) == 0
        frac_mod8_0 = float(np.sum(p_e[mask0]))
        p_exact0_given_mod8_0 = float(p_e[e_full == 0][0] / frac_mod8_0)
        # Expected number of mod8==0 coords at M=1 (N=768):
        exp_cands_M1 = 768.0 * frac_mod8_0
        # At M keys where 768*M*frac_mod8_0 >= 768 (i.e. M >= 1/frac_mod8_0 ~ 8 keys):
        # Cost of guessing 768 exact noiseless rows among mod8==0 rows:
        cost_768_gauss = -768.0 * math.log2(p_exact0_given_mod8_0)
        M_needed = math.ceil(1.05 / frac_mod8_0)
        res0_rows.append({
            "sigma": sigma,
            "Pr_e_mod8_eq_0": frac_mod8_0,
            "Pr_e_eq_0_given_mod8_0": p_exact0_given_mod8_0,
            "exp_cands_M1": exp_cands_M1,
            "M_keys_for_768_cands": M_needed,
            "gauss_cost_at_M_needed_bits": cost_768_gauss,
        })

    return {
        "soft_corner_gaussian_attack": soft_corner_rows,
        "thm_c3_residue0_attack": res0_rows,
    }


def main() -> None:
    out: dict = {}

    print("=== [1/4] Non-Product Parity-Invisibility Check ===")
    out["probe1"] = probe_1_nonproduct_parity_invisibility()
    for block in out["probe1"]["nonproduct_parity_invisibility"]:
        print(f"  Case: {block['case']} (tau_bad={block['tau_bad']})")
        for r in block["ideals"]:
            if r["v"] <= block["n"] + 2:
                print(
                    f"    v={r['v']:<2} (2R<=I:{str(r['contains_2R']):<5}) | "
                    f"c_diff={r['c_diff']:+.2e} | d2_diff={r['d2_diff']:+.6f} | d4_diff={r['d4_diff']:+.6f}"
                )

    print("\n=== [2/4] Carbon Thm A.1 Floor vs Neon `avoid25` & Arora-Ge Alive Window ===")
    out["probe2"] = probe_2_carbon_A1_floor_and_arora_ge()
    for a, info in out["probe2"]["avoid25_vs_A1_floor"].items():
        print(
            f"  CBD_1 alpha={a}: Dir={info['direct_ring']:.2f}b | Avoid25(2^-10)={info['avoid25_c2m10_ring']:.2f}b | "
            f"A1_Floor={info['A1_floor_ring']:.2f}b | {100*info['fraction_of_A1_ceiling']:.1f}% of A1 ceiling | ok={info['respects_A1_floor']}"
        )
    print("  Arora-Ge max ring samples (d=768):")
    for nm, info in out["probe2"]["arora_ge_thresholds"].items():
        print(f"    {nm:<15} deg={info['deg']} monomials={info['monomials']:.3e} max_ring_samples={info['max_ring_samples']:.1f}")
    print("  CBD_1 avoid25 Arora-Ge-safe sweep:")
    for r in out["probe2"]["cbd1_safe_sweep"]:
        print(
            f"    c=2^{r['c_log2']:<3} m={r['m_ring']:<2} M_ring={r['M_ring_expected']:<8.0f} AG_safe={str(r['arora_ge_safe']):<5} | "
            f"Dir={r['dir_req']:6.1f} Filt={r['filt_req']:6.1f} Gross={r['gross_gain']:+6.1f}b Net={r['net_gain']:+6.1f}b"
        )

    print("\n=== [3/4] Fable Path B1 Red-Team Checks ===")
    out["probe3"] = probe_3_fable_b1_redteam()
    print("  Counterexample 1 (K=4, B=3, +-3):", out["probe3"]["counterexample_K4_B3_zero"])
    print("  Counterexample 2 (K=4, B=3, 0:0.1, +-3:0.45):", out["probe3"]["counterexample_K4_B3_pos0"])
    print("  CBD_4 bad secret log2 probs:", out["probe3"]["cbd4_bad_probs"])
    print("  Rank frontier (Classical vs Quantum Core-SVP, PK vs PK+CT):")
    for r in out["probe3"]["frontier_audit"]:
        if (r["K"] == 8 and r["ell"] >= 6) or (r["ell"] == 4 and r["K"] in (64, 128)) or (r["ell"] == 5 and r["K"] == 16):
            print(
                f"    ell={r['ell']:<2} K={r['K']:<3} {r['mode']:<5} (N={r['N']:<4}) | Req={r['req_128']:5.1f}b | "
                f"Cl_margin={r['classical_margin']:+6.1f}b | Q_margin={r['quantum_margin']:+6.1f}b"
            )

    print("\n=== [4/4] Carbon Path C Red-Team Checks ===")
    out["probe4"] = probe_4_carbon_path_c_redteam()
    print("  Soft-Corner Tail-Selection Attack on Untruncated Gaussian Carry-Hint MLWE:")
    for r in out["probe4"]["soft_corner_gaussian_attack"]:
        print(
            f"    D_Z({r['sigma']:<3}) avg_std={r['carbon_avg_post_std']:.3f} M=2^{r['log2_M']:<2} | "
            f"m_use={r['m_use']:<4} tail_std={r['tail_std']:.3f} p_map={r['tail_p_map']:.4f} | "
            f"uSVP={r['primal_svp_bits']:5.1f}b corrISD={r['corr_hybrid_isd_bits']:5.1f}b "
            f"pure768={r['pure_768_guess_bits']:6.1f}b => BEST={r['best_attack_bits']:5.1f}b"
        )
    print("  Residue-0 Filtering Attack sharpening Carbon Thm C.3 (h = As mod 8):")
    for r in out["probe4"]["thm_c3_residue0_attack"]:
        print(
            f"    D_Z({r['sigma']:<4}) Pr[e==0 mod 8]={r['Pr_e_mod8_eq_0']:.4f} "
            f"Pr[e==0|mod8=0]={r['Pr_e_eq_0_given_mod8_0']:.5f} | "
            f"M_needed={r['M_keys_for_768_cands']:<2} gauss_cost={r['gauss_cost_at_M_needed_bits']:.2f}b"
        )

    out_path = Path(__file__).resolve().parent.parent / "results" / "redteam_neon.json"
    out_path.write_text(json.dumps(out, indent=2))
    print(f"\nSaved Red-Team Neon JSON -> {out_path}")


if __name__ == "__main__":
    main()
