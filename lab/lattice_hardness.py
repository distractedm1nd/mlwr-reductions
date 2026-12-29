"""Concrete MLWE / MLWR lattice & sparse-noise hybrid-ISD hardness estimator.

Implements standard post-quantum cryptanalysis cost models (Alkim-Ducas-Poppelmann-Schwabe
2016 Core-SVP primal uSVP + Bai-Galbraith scaling for small secrets, plus combinatorial
noiseless-subset / hybrid-ISD bounds for sparse-error LWE) to ground Phase 1 noise-shaping
and crossover-K claims in concrete security bits.

Note: Core-SVP (0.292 * beta classical, 0.265 * beta quantum) is the standard conservative
NIST PQC / Saber / Kyber benchmark; it is a heuristic lower-envelope estimate, NOT a theorem.
"""

from __future__ import annotations

from dataclasses import dataclass
import math

from lab.rounding import NoiseDist


def _bkz_delta(beta: int) -> float:
    """Root Hermite factor delta_0(beta) via Chen's / ADPS16 GSA formula."""
    if beta <= 50:
        # Smooth approximation for small block sizes
        return 1.0219 if beta <= 2 else (
            ((math.pi * beta) ** (1.0 / beta) * beta / (2.0 * math.pi * math.e))
            ** (1.0 / (2.0 * (beta - 1)))
        )
    return ((math.pi * beta) ** (1.0 / beta) * beta / (2.0 * math.pi * math.e)) ** (
        1.0 / (2.0 * (beta - 1))
    )


def primal_usvp_beta(
    dim: int,
    q: int,
    max_samples: int,
    sigma_e: float,
    sigma_s: float,
) -> tuple[int, int]:
    """Find minimum BKZ blocksize `beta` for ADPS16 primal uSVP (with Bai-Galbraith scaling).

    Bai-Galbraith rescales the secret block by `nu = sigma_e / sigma_s` so the target short
    vector `(nu * s, e, 1)` is balanced with per-coordinate std `sigma_e` and lattice
    determinant `q^m * nu^dim` in total dimension `d = dim + m + 1`.

    Primal uSVP succeeds when (ADPS16 condition):
      sigma_e * sqrt(beta) <= delta(beta)^(2*beta - d - 1) * det^(1/d).

    Returns:
      (min_beta, optimal_m_samples_used)
    """
    if sigma_e <= 0.0:
        return (2, min(max_samples, dim))
    nu = max(1e-9, sigma_e / max(1e-9, sigma_s))
    log_q = math.log(q)
    log_nu = math.log(nu)

    best_beta = dim + max_samples + 1
    best_m = max_samples

    # Coarse + fine sweep over sample count m in [1, max_samples]
    m_candidates = sorted(
        set(
            list(range(max(1, dim // 4), min(max_samples, 3 * dim) + 1, max(1, dim // 64)))
            + [max_samples, min(max_samples, dim)]
        )
    )
    for m in m_candidates:
        d = dim + m + 1
        log_det_over_d = (m * log_q + dim * log_nu) / d
        # Binary search beta in [2, min(best_beta, d)]
        lo, hi = 2, min(best_beta, d)
        while lo < hi:
            mid = (lo + hi) // 2
            delta = _bkz_delta(mid)
            lhs = math.log(sigma_e) + 0.5 * math.log(mid)
            rhs = (2 * mid - d - 1) * math.log(delta) + log_det_over_d
            if lhs <= rhs:
                hi = mid
            else:
                lo = mid + 1
        if lo < best_beta:
            # Verify final lo
            delta = _bkz_delta(lo)
            lhs = math.log(sigma_e) + 0.5 * math.log(lo)
            rhs = (2 * lo - d - 1) * math.log(delta) + log_det_over_d
            if lhs <= rhs:
                best_beta = lo
                best_m = m

    return (best_beta, best_m)


def sparse_error_hybrid_isd_bits(
    dim: int,
    q: int,
    max_samples: int,
    p_zero: float,
    sigma_e_nonzero: float,
    sigma_s: float,
) -> float:
    """Estimate classical cost (bits) of hybrid noiseless-subset + primal uSVP on sparse-error LWE.

    If `p_zero = Pr[e_i = 0]` is high, an attacker can pick `r` equations out of `max_samples`
    hoping all `r` are noiseless (success prob `p_zero^r`, expected trials `p_zero^(-r)`),
    eliminate `r` secret coordinates mod `q` (reducing effective secret dimension to `dim - r`),
    and solve the remaining `(dim - r)`-dimensional LWE instance on `max_samples - r` samples!

    (Conservative lower bound: ignores Gaussian-elimination overhead and rank-deficiency
    over Z_{2^k}, giving an attacker-favorable check against sparse-error traps.)
    """
    if p_zero <= 0.0:
        return float("inf")
    if p_zero >= 1.0:
        return 0.0

    best_bits = float("inf")
    # Sweep number of guessed noiseless equations r in [0, min(dim, max_samples)]
    max_r = min(dim, max_samples)
    step = max(1, max_r // 48)
    r_grid = sorted(set(list(range(0, max_r + 1, step)) + [max_r]))
    for r in r_grid:
        guess_bits = -r * math.log2(p_zero)
        if guess_bits >= best_bits:
            break
        rem_dim = dim - r
        rem_m = max_samples - r
        if rem_dim <= 20:
            # Trivial remaining lattice / brute force
            lat_bits = 0.292 * max(2, rem_dim)
        elif rem_m <= 0:
            # Underdetermined without remaining noisy equations: must still guess/search secret
            lat_bits = 0.292 * rem_dim
        else:
            # Remaining equations have unconditional error std sigma_e
            beta, _ = primal_usvp_beta(
                dim=rem_dim,
                q=q,
                max_samples=rem_m,
                sigma_e=max(0.5, sigma_e_nonzero * math.sqrt(max(1e-9, 1.0 - p_zero))),
                sigma_s=sigma_s,
            )
            lat_bits = 0.292 * beta
        total = guess_bits + lat_bits
        if total < best_bits:
            best_bits = total
    return best_bits


@dataclass(frozen=True)
class LatticeHardnessReport:
    """Combined classical/quantum Core-SVP and sparse-hybrid-ISD hardness report."""

    dim: int
    q: int
    max_samples: int
    noise_name: str
    sigma_e: float
    sigma_s: float
    p_zero: float
    primal_beta: int
    primal_opt_m: int
    classical_core_svp_bits: float
    quantum_core_svp_bits: float
    hybrid_isd_bits: float
    effective_classical_bits: float


def estimate_mlwe_hardness(
    dim: int,
    q: int,
    max_samples: int,
    noise: NoiseDist,
    sigma_s: float,
) -> LatticeHardnessReport:
    """Estimate concrete MLWE hardness under ADPS16 Core-SVP + sparse-error hybrid-ISD."""
    sigma_e = noise.std
    p_zero = sum(pr for e, pr in zip(noise.support, noise.probs) if e == 0)
    nz_var = sum((e * e) * pr for e, pr in zip(noise.support, noise.probs) if e != 0)
    p_nz = max(1e-12, 1.0 - p_zero)
    sigma_e_nz = math.sqrt(nz_var / p_nz) if nz_var > 0 else 0.0

    beta, opt_m = primal_usvp_beta(dim, q, max_samples, sigma_e, sigma_s)
    c_svp = 0.292 * beta
    q_svp = 0.265 * beta
    isd_bits = sparse_error_hybrid_isd_bits(dim, q, max_samples, p_zero, sigma_e_nz, sigma_s)
    eff = min(c_svp, isd_bits)

    return LatticeHardnessReport(
        dim=dim,
        q=q,
        max_samples=max_samples,
        noise_name=noise.name,
        sigma_e=sigma_e,
        sigma_s=sigma_s,
        p_zero=p_zero,
        primal_beta=beta,
        primal_opt_m=opt_m,
        classical_core_svp_bits=c_svp,
        quantum_core_svp_bits=q_svp,
        hybrid_isd_bits=isd_bits,
        effective_classical_bits=eff,
    )


def estimate_mlwr_rounding_hardness(
    dim: int,
    q: int,
    p: int,
    max_samples: int,
    sigma_s: float,
) -> LatticeHardnessReport:
    """Estimate concrete MLWR hardness treating deterministic rounding error as U([-K/2, K/2))."""
    K = q / p
    sigma_round = math.sqrt((K * K - 1.0) / 12.0)
    beta, opt_m = primal_usvp_beta(dim, q, max_samples, sigma_round, sigma_s)
    c_svp = 0.292 * beta
    q_svp = 0.265 * beta
    return LatticeHardnessReport(
        dim=dim,
        q=q,
        max_samples=max_samples,
        noise_name=f"Round(K={K:g})",
        sigma_e=sigma_round,
        sigma_s=sigma_s,
        p_zero=1.0 / K,
        primal_beta=beta,
        primal_opt_m=opt_m,
        classical_core_svp_bits=c_svp,
        quantum_core_svp_bits=q_svp,
        hybrid_isd_bits=c_svp,
        effective_classical_bits=c_svp,
    )
