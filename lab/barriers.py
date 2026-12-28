"""Newton-Richelson pointwise barrier & Path A non-pointwise / rejection-profile lab.

Tests candidate LWE -> LWR maps on exact small parameters and solves convex/linear
programs over randomized acceptance profiles g : Z_K -> [0, 1] to check whether ANY
single-sample rejection-sampling filter (with arbitrary probabilistic acceptance on
b mod K) can beat direct rounding in R_2, KL, or TV!

Let's derive the exact math of a probabilistic filter g : Z_K -> [0, 1]:
  Given an LWE sample (a, b = x + e mod q) with x mod K = r:
    - Accept the sample with probability g(b mod K), and if accepted output (a, floor(b/K)).
    - Under Uniform (a, u): acceptance probability is G_bar = mean(g), and conditioned on
      acceptance, (a, floor(u/K)) is STILL EXACTLY UNIFORM!
    - Under LWE (x mod K = r):
        * Total acceptance prob given r:     A(r) = sum_e chi(e) * g((r + e) mod K)
        * Exact-match acceptance prob:       M(r) = sum_{e : 0 <= r+e < K} chi(e) * g(r + e)
        * Marginal acceptance prob:          A_bar = (1/K) sum_r A(r) = G_bar
        * Likelihood ratio of genuine LWR (a, y*) to accepted-rLWE (a, y*):
            P_LWR(a, y*) / P_acc(a, y*) = G_bar / M(r)!!
    - WAIT A SECOND! Look at that exact identity:
        Under ANY filter g : Z_K -> [0, 1] with mean G_bar > 0:
          1. Single-coordinate exact-match TV distance:
               TV_1(g) = 1 - (1/K) sum_r min(1, M(r) / G_bar)
             (Notice: for uniform-A LWR vs accepted-rLWE, TV = 1/2 * sum_r |1/K - M(r)/(K*G_bar)|
              + (1/2) * Pr[wrong bin | acc], which simplifies cleanly!)
          2. Single-coordinate multiplicative R_2(LWR || acc-rLWE):
               R_2(g) = (1/K) sum_r (G_bar / M(r))
             Since G_bar = mean(g) and M(r) is linear in g, R_2(g) is SCALE-INVARIANT in g
             and STRICTLY CONVEX on {g >= 0 : mean(g) = 1}!!
             So we can find the GLOBALLY OPTIMAL probabilistic filter g* in milliseconds via
             convex optimization, and test whether g* beats g == 1 (direct rounding)!!

This is an extraordinary Phase 0 falsification + discovery tool!
"""

from __future__ import annotations

from dataclasses import dataclass
import math
import numpy as np
from scipy.optimize import minimize

from lab.divergences import renyi_bits_single
from lab.rounding import NoiseDist, p_stay_vector, round_floor


@dataclass(frozen=True)
class FilterEvalReport:
    """Exact single-coordinate evaluation of an acceptance filter g : Z_K -> [0, 1]."""

    K: int
    noise_name: str
    filter_name: str
    g: tuple[float, ...]
    accept_rate: float
    wrong_bin_rate_given_accept: float
    tv_vs_lwr: float
    kl_bits: float
    d2_bits: float
    dinf_bits: float


def evaluate_acceptance_filter(
    K: int,
    noise: NoiseDist,
    g: np.ndarray,
    filter_name: str = "custom",
) -> FilterEvalReport:
    """Exact evaluation of accepting (a, b) with probability g[b mod K] and outputting floor(b/K).

    Compares genuine LWR P(r, y) = (1/K) * 1_{y = 0} (relative to bin 0) against
    the accepted distribution Q_g(r, y) = (1/(K * G_bar)) * sum_{e : bin(r+e)=y} chi(e) g[(r+e) mod K].
    """
    g_arr = np.asarray(g, dtype=np.float64)
    if len(g_arr) != K or np.any(g_arr < -1e-12):
        raise ValueError("g must have length K and non-negative entries")
    g_arr = np.maximum(g_arr, 0.0)
    g_bar = float(np.mean(g_arr))
    if g_bar <= 0.0:
        raise ValueError("g must have positive mean")

    # Compute A(r) = total accept prob given r, and M(r) = correct-bin accept prob given r
    A = np.zeros(K, dtype=np.float64)
    M = np.zeros(K, dtype=np.float64)
    for e, pr in zip(noise.support, noise.probs):
        if pr == 0.0:
            continue
        for r in range(K):
            val = r + e
            gw = g_arr[val % K]
            A[r] += pr * gw
            if 0 <= val < K:
                M[r] += pr * gw

    # Exact Q_g probability of outputting the TRUE bin y* at offset r is M(r) / (K * g_bar)
    # While P_LWR puts mass 1/K on (r, y*) and 0 elsewhere!
    # Therefore:
    #   TV(P_LWR, Q_g) = sum_r max(0, 1/K - M(r)/(K*g_bar))
    #   (Wait: check! For any P supported on S, TV(P, Q) = sum_{x in S} max(0, P(x) - Q(x))!
    #    Because sum_{x in S} (P(x)-Q(x))_+ + sum_{x not in S} (0 - Q(x))_+ = sum_{x in S} (P(x)-Q(x))_+!
    #    EXACT!)
    ratio_q_over_p = M / g_bar  # = Q_g(r, y*) / P_LWR(r, y*)
    tv = float(np.mean(np.maximum(0.0, 1.0 - ratio_q_over_p)))
    wrong_rate = float(1.0 - np.mean(M) / g_bar)

    if np.any(ratio_q_over_p <= 0.0):
        kl_bits = float("inf")
        d2_bits = float("inf")
        dinf_bits = float("inf")
    else:
        kl_bits = float(np.mean(-np.log2(ratio_q_over_p)))
        d2_bits = float(math.log2(float(np.mean(1.0 / ratio_q_over_p))))
        dinf_bits = float(-math.log2(float(np.min(ratio_q_over_p))))

    return FilterEvalReport(
        K=K,
        noise_name=noise.name,
        filter_name=filter_name,
        g=tuple(float(v) for v in g_arr),
        accept_rate=g_bar,
        wrong_bin_rate_given_accept=wrong_rate,
        tv_vs_lwr=tv,
        kl_bits=kl_bits,
        d2_bits=d2_bits,
        dinf_bits=dinf_bits,
    )


def optimize_acceptance_filter(
    K: int,
    noise: NoiseDist,
    objective: str = "d2",
) -> FilterEvalReport:
    """Globally optimize probabilistic filter g : Z_K -> [0, 1] (normalized to max(g)=1)
    to minimize `d2`, `kl`, or `tv` of (LWR || accepted-rLWE).

    Because R_2(g) = mean(1 / (M(r)/g_bar)) is convex on {g >= 0 : mean(g) = 1},
    this finds the global optimum over ALL single-sample rejection filters!
    """
    if objective not in ("d2", "kl", "tv"):
        raise ValueError("objective must be 'd2', 'kl', or 'tv'")

    # Build linear matrix W of shape (K, K) such that M(r) = (W @ g)[r]
    W = np.zeros((K, K), dtype=np.float64)
    for e, pr in zip(noise.support, noise.probs):
        if pr == 0.0:
            continue
        for r in range(K):
            val = r + e
            if 0 <= val < K:
                W[r, val] += pr

    def fun(g: np.ndarray) -> float:
        m_vec = W @ g  # mean(g) == 1 by constraint, so ratio = m_vec
        if objective == "tv":
            return float(np.mean(np.maximum(0.0, 1.0 - m_vec)))
        if np.any(m_vec <= 1e-14):
            return 1e9
        if objective == "kl":
            return float(np.mean(-np.log2(m_vec)))
        return float(math.log2(float(np.mean(1.0 / m_vec))))

    x0 = np.ones(K, dtype=np.float64)
    bounds = [(1e-9, float(K))] * K
    constraints = [{"type": "eq", "fun": lambda g: float(np.mean(g) - 1.0)}]

    res = minimize(
        fun,
        x0,
        method="SLSQP",
        bounds=bounds,
        constraints=constraints,
        options={"ftol": 1e-13, "maxiter": 500},
    )
    g_opt = np.maximum(res.x, 0.0)
    # Rescale so max(g_opt) = 1.0 (valid acceptance probability in [0, 1])
    if np.max(g_opt) > 0:
        g_opt = g_opt / float(np.max(g_opt))
    return evaluate_acceptance_filter(K, noise, g_opt, filter_name=f"opt_{objective}")


@dataclass(frozen=True)
class PointwiseAffineReport:
    """Toy verification of Newton-Richelson (CRYPTO 2023) affine-agreement obstruction."""

    q: int
    p: int
    K: int
    noise_name: str
    map_name: str
    exact_match_prob_vs_lwr: float
    best_affine_agreement: float
    best_affine_params: tuple[int, int]  # (c, d) for round_p(c*b + d)
    tv_single_sample: float


def check_pointwise_map_on_toy(
    q: int,
    p: int,
    noise: NoiseDist,
    f_map: list[int],
    map_name: str,
) -> PointwiseAffineReport:
    """Evaluate a deterministic pointwise map f : Z_q -> Z_p on toy LWE (a, b = x + e mod q).

    Checks:
      1. Exact TV distance between (x, f(x + e)) and (x, floor_p(x)) for uniform x in Z_q.
      2. Best affine rounding agreement max_{c in Z_q^x, d in Z_q} Pr_b[f(b) == floor_p(c*b + d)].
    """
    if len(f_map) != q:
        raise ValueError("f_map must have length q")
    K = q // p

    match_prob = 0.0
    for x in range(q):
        y_lwr = round_floor(x, q, p)
        p_hit = 0.0
        for e, pr in zip(noise.support, noise.probs):
            if f_map[(x + e) % q] == y_lwr:
                p_hit += pr
        match_prob += p_hit / q

    # TV(LWR, (x, f(x+e))) = 1 - match_prob (since LWR is deterministic given x)
    tv = 1.0 - match_prob

    # Check maximum agreement with any affine rounded map b |-> floor_p(c*b + d)
    best_ag = -1.0
    best_cd = (1, 0)
    for c in range(1, q):
        if math.gcd(c, q) != 1:
            continue
        for d in range(q):
            ag = sum(1 for b in range(q) if f_map[b] == round_floor((c * b + d) % q, q, p)) / q
            if ag > best_ag:
                best_ag = ag
                best_cd = (c, d)

    return PointwiseAffineReport(
        q=q,
        p=p,
        K=K,
        noise_name=noise.name,
        map_name=map_name,
        exact_match_prob_vs_lwr=match_prob,
        best_affine_agreement=best_ag,
        best_affine_params=best_cd,
        tv_single_sample=tv,
    )
