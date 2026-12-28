"""Path B numerical optimization: optimal LWE noise shapes chi* for a given bin width K.

Given a bin width K = q/p, support {-B, ..., B}, and a lower bound on LWE noise
hardness (either Shannon entropy H(chi) >= H0, variance Var(chi) >= sigma0^2, or
min-entropy H_inf(chi) >= h0), finds the discrete distribution chi* minimizing:
  - D_alpha(LWR || rLWE) for fixed alpha, OR
  - minimum required Search-LWE bits over (chi, alpha) for (N, target_lwr_bits).

Also computes the AKPW13 / BGM+16 lossy-mode entropic feasibility condition.
"""

from __future__ import annotations

from dataclasses import dataclass
import math
import numpy as np
from scipy.optimize import minimize

from lab.divergences import optimal_renyi_search_loss, renyi_bits_single
from lab.rounding import NoiseDist, p_stay_vector


@dataclass(frozen=True)
class NoiseOptResult:
    """Result of optimizing discrete noise distribution chi on {-B, ..., B}."""

    K: int
    B: int
    constraint_type: str
    constraint_value: float
    alpha: float
    noise: NoiseDist
    d_alpha_single_bits: float
    d2_single_bits: float
    kl_single_bits: float
    tv_single: float
    success: bool
    message: str


def _p_stay_from_probs(K: int, support: np.ndarray, probs: np.ndarray) -> np.ndarray:
    out = np.zeros(K, dtype=np.float64)
    for e, pr in zip(support, probs):
        lo = max(0, int(-e))
        hi = min(K, int(K - e))
        if lo < hi:
            out[lo:hi] += pr
    return out


def optimize_noise_for_renyi(
    K: int,
    B: int,
    constraint_type: str,
    constraint_value: float,
    alpha: float = 2.0,
    symmetric: bool = False,
    n_restarts: int = 8,
    seed: int = 42,
) -> NoiseOptResult:
    """Optimize discrete noise chi on {-B, ..., B} to minimize D_alpha(LWR || rLWE).

    Args:
        K: Bin width q / p.
        B: Half-width of support {-B, ..., B}.
        constraint_type: One of "entropy" (Shannon bits >= val),
            "variance" (Var(e) >= val), "min_entropy" (-log2 max p >= val).
        constraint_value: Minimum required value of the chosen hardness metric.
        alpha: Renyi order (>= 1.0, finite).
        symmetric: If True, constrain chi(-e) = chi(e).
        n_restarts: Number of random/structured initializations.
        seed: RNG seed for reproducibility.
    """
    if math.isinf(alpha) or alpha < 1.0:
        raise ValueError("alpha must be finite and >= 1.0")
    if constraint_type not in ("entropy", "variance", "min_entropy"):
        raise ValueError(f"Unknown constraint_type: {constraint_type}")

    support = np.arange(-B, B + 1, dtype=np.int64)
    m = len(support)

    # Parameterize via symmetric half if requested, else full simplex
    def unpack(x: np.ndarray) -> np.ndarray:
        if symmetric:
            # x has length B + 1: [p_0, p_1, ..., p_B] with p_0 + 2*sum(p_1..p_B) = 1
            p = np.zeros(m, dtype=np.float64)
            p[B] = x[0]
            for j in range(1, B + 1):
                p[B - j] = x[j]
                p[B + j] = x[j]
            return p
        return x

    def obj(x: np.ndarray) -> float:
        p = np.clip(unpack(x), 0.0, 1.0)
        ps = _p_stay_from_probs(K, support, p)
        if np.any(ps <= 1e-15):
            return 1e6
        return renyi_bits_single(ps, alpha)

    def sum_constraint(x: np.ndarray) -> float:
        return float(np.sum(unpack(x)) - 1.0)

    def hardness_constraint(x: np.ndarray) -> float:
        p = np.clip(unpack(x), 1e-15, 1.0)
        p = p / np.sum(p)
        if constraint_type == "entropy":
            h = float(-np.sum(p * np.log2(p)))
            return h - constraint_value
        if constraint_type == "variance":
            mu = float(np.sum(support * p))
            var = float(np.sum(((support - mu) ** 2) * p))
            return var - constraint_value
        # min_entropy: max(p) <= 2^(-val)
        return float(2.0 ** (-constraint_value) - np.max(p))

    dim = (B + 1) if symmetric else m
    bounds = [(0.0, 1.0)] * dim
    constraints = [
        {"type": "eq", "fun": sum_constraint},
        {"type": "ineq", "fun": hardness_constraint},
    ]

    rng = np.random.default_rng(seed)
    inits: list[np.ndarray] = []
    # Structured starts: uniform, peaked-at-0, binomial-like
    u = np.full(m, 1.0 / m)
    inits.append(u[B:] if symmetric else u)
    # Peaked-at-0 geometric decay
    geom = np.exp(-0.8 * np.abs(support))
    geom /= geom.sum()
    inits.append(geom[B:] if symmetric else geom)
    # One-sided start (if not symmetric)
    if not symmetric:
        onesided = np.where(support >= 0, np.exp(-0.7 * np.maximum(0, support)), 1e-3)
        onesided /= onesided.sum()
        inits.append(onesided)

    for _ in range(max(0, n_restarts - len(inits))):
        raw = rng.dirichlet(np.ones(m))
        if symmetric:
            raw = 0.5 * (raw + raw[::-1])
            inits.append(raw[B:])
        else:
            inits.append(raw)

    best_res = None
    best_val = float("inf")
    for x0 in inits:
        # Ensure initial sum is 1 for symmetric parameterization
        if symmetric:
            s0 = x0[0] + 2.0 * np.sum(x0[1:])
            x0 = x0 / s0
        else:
            x0 = x0 / np.sum(x0)
        res = minimize(
            obj,
            x0,
            method="SLSQP",
            bounds=bounds,
            constraints=constraints,
            options={"ftol": 1e-12, "maxiter": 400},
        )
        # Check feasibility tightly
        if res.fun < best_val and abs(sum_constraint(res.x)) < 1e-6 and hardness_constraint(res.x) >= -1e-5:
            best_val = float(res.fun)
            best_res = res

    if best_res is None:
        p_best = u
        ok = False
        msg = "No feasible solution found (constraint may exceed support capacity)."
    else:
        p_best = np.clip(unpack(best_res.x), 0.0, 1.0)
        p_best /= p_best.sum()
        ok = bool(best_res.success or best_val < float("inf"))
        msg = str(best_res.message)

    dist = NoiseDist(
        name=f"Opt({constraint_type}>={constraint_value:g},a={alpha:g},B={B})",
        support=tuple(int(e) for e in support),
        probs=tuple(float(pr) for pr in p_best),
    )
    ps = p_stay_vector(K, dist)
    return NoiseOptResult(
        K=K,
        B=B,
        constraint_type=constraint_type,
        constraint_value=constraint_value,
        alpha=alpha,
        noise=dist,
        d_alpha_single_bits=renyi_bits_single(ps, alpha),
        d2_single_bits=renyi_bits_single(ps, 2.0),
        kl_single_bits=renyi_bits_single(ps, 1.0),
        tv_single=float(1.0 - np.mean(ps)),
        success=ok,
        message=msg,
    )


def optimize_noise_and_alpha_for_search(
    K: int,
    B: int,
    N: int,
    target_lwr_bits: float,
    constraint_type: str,
    constraint_value: float,
    alpha_grid: tuple[float, ...] = (1.25, 1.5, 2.0, 3.0, 5.0, 10.0, 20.0),
    symmetric: bool = False,
) -> tuple[float, float, NoiseOptResult]:
    """Jointly optimize (noise shape chi, Renyi order alpha) for minimum required Search-LWE bits."""
    best_req = float("inf")
    best_alpha = 2.0
    best_opt: NoiseOptResult | None = None

    for a in alpha_grid:
        opt = optimize_noise_for_renyi(
            K=K,
            B=B,
            constraint_type=constraint_type,
            constraint_value=constraint_value,
            alpha=a,
            symmetric=symmetric,
        )
        if not opt.success:
            continue
        ps = p_stay_vector(K, opt.noise)
        req, a_ref, _ = optimal_renyi_search_loss(ps, N, target_lwr_bits)
        if req < best_req:
            best_req = req
            best_alpha = a_ref
            best_opt = opt

    assert best_opt is not None, "Optimization failed on all alpha grid points"
    return (best_req, best_alpha, best_opt)


@dataclass(frozen=True)
class LossyFeasibilityReport:
    """AKPW13 / BGM+16 Lossy-Mode LWR feasibility audit for a given parameter set."""

    n: int
    ell: int
    lossy_rank_k: int
    q: int
    p: int
    N_coords: int
    secret_min_entropy_bits: float
    leak_Cs_bits: float
    expected_border_coords: float
    remaining_entropy_bits: float
    feasible_for_lhl: bool


def audit_lossy_mode_feasibility(
    n: int,
    ell: int,
    lossy_rank_k: int,
    q: int,
    p: int,
    N_coords: int,
    secret_min_entropy_per_coord: float,
    Es_inf_bound: float,
    target_lhl_margin_bits: float = 256.0,
) -> LossyFeasibilityReport:
    """Check whether AKPW13 / BGM+16 lossy matrix A = B*C + E retains enough secret entropy.

    In lossy mode, leaking C*s costs k*n*log2(q) bits; border coordinates (where |(B(Cs))_i mod K|
    is within Es_inf_bound of a bin boundary) occur on average with fraction min(1, 2*Es_inf_bound / K),
    leaking at most 1 bit per border coordinate (upper bound on leakage; exact leakage is smaller if
    Es is concentrated). For LHL on a fresh sample, remaining entropy must exceed target_lhl_margin_bits.
    """
    K = q / p
    h_s = n * ell * secret_min_entropy_per_coord
    leak_cs = lossy_rank_k * n * math.log2(q)
    border_frac = min(1.0, (2.0 * Es_inf_bound) / K)
    exp_border = N_coords * border_frac
    rem = h_s - leak_cs - exp_border
    return LossyFeasibilityReport(
        n=n,
        ell=ell,
        lossy_rank_k=lossy_rank_k,
        q=q,
        p=p,
        N_coords=N_coords,
        secret_min_entropy_bits=h_s,
        leak_Cs_bits=leak_cs,
        expected_border_coords=exp_border,
        remaining_entropy_bits=rem,
        feasible_for_lhl=(rem >= target_lhl_margin_bits),
    )
