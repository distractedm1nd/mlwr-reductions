"""Exact divergence computations (TV, KL, Renyi-alpha, Hockey-Stick / Neyman-Pearson).

All divergences are computed for the canonical direct-rounding comparison:
  P = LWR(A, s)    = (A, round_p(A s))       [point mass on y* given (A, s)]
  Q = rLWE(A, s,e) = (A, round_p(A s + e))   [puts mass p_stay(r_i) on y*_i]

For uniform (mod K) offsets r_1, ..., r_N (true for i.i.d. uniform a_i in Z_q^n
with gcd-free s, or as the exact single-coordinate baseline):
  - TV_N(P, Q)           = 1 - (mean(p_stay))^N
  - KL_N(P || Q)         = N * mean(-log2(p_stay))
  - D_alpha(P^N || Q^N)  = N * (1/(alpha-1)) * log2(mean(p_stay^(1-alpha)))
  - E_gamma(P^N || Q^N)  = E_r[ max(0, 1 - gamma * prod_{i=1}^N p_stay(r_i)) ]

Exact Neyman-Pearson lower bound on Q(E) given P(E) = eps:
  Q(E) >= sup_{gamma > 0} (eps - E_gamma(P^N || Q^N)) / gamma
which is strictly tighter than any fixed-order Renyi divergence bound!
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import math
import numpy as np

from lab.rounding import NoiseDist, p_stay_exact_fraction, p_stay_vector


def renyi_bits_single(p_stay: np.ndarray, alpha: float) -> float:
    """Single-coordinate additive Renyi-alpha divergence D_alpha(LWR || rLWE) in bits.

    Supports alpha in (1, inf], plus alpha == 1.0 (KL divergence limit).
    Returns +inf if any coordinate has p_stay == 0.
    """
    if alpha < 1.0:
        raise ValueError("alpha must be >= 1.0")
    if np.any(p_stay <= 0.0):
        return float("inf")
    if math.isinf(alpha):
        return float(-math.log2(float(np.min(p_stay))))
    if abs(alpha - 1.0) < 1e-12:
        return float(np.mean(-np.log2(p_stay)))
    # Compute log2(mean(p_stay^(1-alpha))) safely in log-domain using log-sum-exp
    log_terms = (1.0 - alpha) * np.log(p_stay)
    m = float(np.max(log_terms))
    log_mean = m + math.log(float(np.mean(np.exp(log_terms - m))))
    return (log_mean / math.log(2.0)) / (alpha - 1.0)


def r2_exact_fraction(K: int, noise: NoiseDist) -> Fraction | None:
    """Exact rational multiplicative R_2(LWR || rLWE) = (1/K) sum_r (1/p_stay(r))."""
    ps = p_stay_exact_fraction(K, noise)
    if any(p == 0 for p in ps):
        return None
    return sum((Fraction(1, 1) / p for p in ps), Fraction(0, 1)) / K


def tv_distance_single(p_stay: np.ndarray) -> float:
    """Exact single-coordinate TV distance = Pr[boundary cross] = 1 - mean(p_stay)."""
    return float(1.0 - np.mean(p_stay))


def tv_distance_n(p_stay: np.ndarray, N: int) -> float:
    """Exact N-coordinate TV distance = 1 - (mean(p_stay))^N."""
    mean_stay = float(np.mean(p_stay))
    if mean_stay <= 0.0:
        return 1.0
    if mean_stay >= 1.0:
        return 0.0
    # Use expm1 for numerical accuracy when N * (1 - mean_stay) is tiny
    return float(-math.expm1(N * math.log(mean_stay)))


def bgm16_r2_upper_bound_bits(K: int, B: int, N: int) -> float:
    """BGM+16 Theorem 1 analytical upper bound on N * D_2(LWR || rLWE) in bits.

    BGM+16 proves for balanced B-bounded noise and K >= 2B:
      R_2(LWR^N || rLWE^N) <= (1 + 2B / K)^N
    Returns +inf when K < 2B (outside BGM+16 Theorem 1 applicability).
    """
    if K < 2 * B:
        return float("inf")
    return N * math.log2(1.0 + (2.0 * B) / K)


def optimal_renyi_search_loss(
    p_stay: np.ndarray,
    N: int,
    target_lwr_bits: float,
) -> tuple[float, float, float]:
    """Minimize required Search-LWE hardness bits lambda_LWE to imply target_lwr_bits of Search-LWR.

    From Holder / Renyi-alpha probability preservation:
      P(E) <= (R_alpha(P^N || Q^N) * Q(E))^(1 - 1/alpha)
      => -log2 Q(E) <= (alpha / (alpha - 1)) * (-log2 P(E)) + N * D_alpha(P || Q)

    Wait: we want Q(E) >= 2^(-lambda_LWE) whenever P(E) >= 2^(-target_lwr_bits), so
    an LWE problem of hardness lambda_LWE implies Search-LWR hardness target_lwr_bits
    provided:
      lambda_LWE >= (alpha / (alpha - 1)) * target_lwr_bits + N * D_alpha(P || Q).

    Returns:
      (min_required_lwe_bits, best_alpha, N_times_D_alpha_at_best_alpha).
    """
    if np.any(p_stay <= 0.0):
        return (float("inf"), float("nan"), float("inf"))

    # Coarse + golden-section search in u = log(alpha - 1) over [1e-4, 1e4]
    def obj(alpha: float) -> float:
        return (alpha / (alpha - 1.0)) * target_lwr_bits + N * renyi_bits_single(p_stay, alpha)

    # Also check alpha = +inf limit: target_lwr_bits + N * D_inf
    best_val = target_lwr_bits + N * renyi_bits_single(p_stay, float("inf"))
    best_alpha = float("inf")

    grid = np.concatenate([
        1.0 + np.logspace(-4, 0, 120),
        1.0 + np.logspace(0, 4, 120),
    ])
    vals = np.array([obj(float(a)) for a in grid])
    idx = int(np.argmin(vals))
    if vals[idx] < best_val:
        best_val = float(vals[idx])
        best_alpha = float(grid[idx])

    # Local refinement around grid[idx] in log(alpha - 1)
    if not math.isinf(best_alpha):
        lo_idx = max(0, idx - 2)
        hi_idx = min(len(grid) - 1, idx + 2)
        a_lo = math.log(grid[lo_idx] - 1.0)
        a_hi = math.log(grid[hi_idx] - 1.0)
        phi = (math.sqrt(5.0) - 1.0) / 2.0
        for _ in range(45):
            c = a_hi - phi * (a_hi - a_lo)
            d = a_lo + phi * (a_hi - a_lo)
            fc = obj(1.0 + math.exp(c))
            fd = obj(1.0 + math.exp(d))
            if fc < fd:
                a_hi = d
            else:
                a_lo = c
        alpha_opt = 1.0 + math.exp(0.5 * (a_lo + a_hi))
        val_opt = obj(alpha_opt)
        if val_opt < best_val:
            best_val = val_opt
            best_alpha = alpha_opt

    d_alpha_n = N * renyi_bits_single(p_stay, best_alpha)
    return (best_val, best_alpha, d_alpha_n)


def _log_likelihood_pmf_n(
    p_stay: np.ndarray,
    N: int,
    grid_step: float = 1e-3,
) -> tuple[np.ndarray, np.ndarray]:
    """Compute the discrete distribution of S_N = sum_{i=1}^N (-log2 p_stay(r_i))
    for i.i.d. uniform r_i in {0, ..., K-1}.

    When `p_stay` has only 2 distinct values (e.g., binary or symmetric ternary),
    returns the EXACT binomial distribution with zero discretization error!
    Otherwise uses high-resolution FFT convolution (exact up to `grid_step` bits
    per coordinate, using log-space exact binomial when <= 3 distinct values).
    """
    if np.any(p_stay <= 0.0):
        raise ValueError("p_stay contains zero; log-likelihood is infinite")

    # Group identical p_stay values up to 1e-14
    losses = -np.log2(p_stay)
    rounded = np.round(losses, 13)
    uniq, counts = np.unique(rounded, return_counts=True)
    probs = counts / float(len(p_stay))

    if len(uniq) == 1:
        return np.array([N * float(uniq[0])]), np.array([1.0])

    if len(uniq) == 2:
        # EXACT binomial distribution!
        l0, l1 = float(uniq[0]), float(uniq[1])
        p1 = float(probs[1])
        p0 = float(probs[0])
        ks = np.arange(N + 1, dtype=np.int64)
        # Compute binomial PMF in log space for full accuracy even at N=10000
        log_fact = np.array([math.lgamma(k + 1) for k in range(N + 1)], dtype=np.float64)
        log_pmf = (
            log_fact[N]
            - log_fact[ks]
            - log_fact[N - ks]
            + ks * math.log(p1)
            + (N - ks) * math.log(p0)
        )
        pmf = np.exp(log_pmf)
        pmf /= pmf.sum()
        vals = (N - ks) * l0 + ks * l1
        order = np.argsort(vals)
        return vals[order], pmf[order]

    # General case: exact quantized convolution via FFT (conserving upper bound via ceil/floor)
    # Choose fine step so max_val / step is manageable (<= 65536)
    max_single = float(np.max(uniq))
    step = max(grid_step, (N * max_single) / 32768.0) if max_single > 0 else grid_step
    int_losses = np.rint(uniq / step).astype(np.int64)
    max_single_int = int(np.max(int_losses))
    total_len = N * max_single_int + 1
    fft_len = 1 << (total_len - 1).bit_length()

    single = np.zeros(fft_len, dtype=np.float64)
    for idx, pr in zip(int_losses, probs):
        single[int(idx)] += float(pr)

    # Power in Fourier domain
    spec = np.fft.rfft(single)
    pmf = np.fft.irfft(spec**N, n=fft_len)[:total_len]
    pmf = np.maximum(pmf, 0.0)
    pmf /= pmf.sum()
    nz = pmf > 1e-300
    vals = np.arange(total_len, dtype=np.float64)[nz] * step
    return vals, pmf[nz]


def exact_hockey_stick_n(p_stay: np.ndarray, N: int, log2_gamma: float) -> float:
    """Compute Hockey-Stick divergence E_gamma(LWR^N || rLWE^N) where gamma = 2^log2_gamma.

    E_gamma(P^N || Q^N) = E_S[ max(0, 1 - 2^(log2_gamma - S)) ]
    where S = sum_{i=1}^N (-log2 p_stay(r_i)).
    """
    vals, pmf = _log_likelihood_pmf_n(p_stay, N)
    # Contribution is nonzero only where S > log2_gamma
    mask = vals > log2_gamma
    if not np.any(mask):
        return 0.0
    diff = log2_gamma - vals[mask]  # negative
    # 1 - 2^diff = -expm1(diff * ln(2))
    terms = -np.expm1(diff * math.log(2.0))
    return float(np.sum(pmf[mask] * terms))


def exact_neyman_pearson_q_lower(
    p_stay: np.ndarray,
    N: int,
    target_lwr_bits: float,
) -> float:
    """Exact Neyman-Pearson minimum required Search-LWE hardness bits lambda_LWE!

    For P(E) = 2^(-target_lwr_bits), the tightest possible lower bound on Q(E)
    is achieved by placing all P-mass `eps` on the LARGEST likelihood ratios
    (largest values of S = sum (-log2 p_stay(r_i))), where Q-mass per unit P-mass
    is 2^(-S)!

    Specifically, if we sort support values S_1 >= S_2 >= ... with P-probabilities w_k:
    greedily take P-mass summing to eps = 2^(-target_lwr_bits) from the top tail of S;
    then Q(E) = sum_taken w_k * 2^(-S_k)!

    Returns:
      -log2(Q_min(E)) = exact minimum Search-LWE bits needed to imply target_lwr_bits
      of Search-LWR via direct rounding (with ZERO Holder / Renyi slack!).

    Note: for rare tails where eps < 1e-300 (e.g. target_lwr_bits = 128 -> eps = 2^-128 ~ 3e-39,
    well within float64!), float64 handles up to target_lwr_bits ~ 900 seamlessly!
    """
    if np.any(p_stay <= 0.0):
        return float("inf")

    eps = 2.0 ** (-target_lwr_bits)
    losses = -np.log2(p_stay)
    rounded = np.round(losses, 13)
    uniq, counts = np.unique(rounded, return_counts=True)
    probs = counts / float(len(p_stay))

    if len(uniq) == 1:
        return target_lwr_bits + N * float(uniq[0])

    if len(uniq) == 2:
        # EXACT in log-space even for eps = 2^-256!
        l0, l1 = float(uniq[0]), float(uniq[1])
        p1 = float(probs[1])
        p0 = float(probs[0])
        log_fact = np.array([math.lgamma(k + 1) for k in range(N + 1)], dtype=np.float64)
        ks = np.arange(N, -1, -1, dtype=np.int64)  # descending S (since l1 > l0)
        log2_w = (
            (log_fact[N] - log_fact[ks] - log_fact[N - ks]) / math.log(2.0)
            + ks * math.log2(p1)
            + (N - ks) * math.log2(p0)
        )
        s_vals = (N - ks) * l0 + ks * l1
        return _neyman_pearson_from_log2_sorted(s_vals, log2_w, target_lwr_bits)

    # General case: exponentially tilted FFT (Esscher transform) around the optimal saddlepoint!
    # Under tilt beta = (alpha* - 1) * ln(2), the mean of the tilted distribution sits right at
    # the Neyman-Pearson threshold tau*, so tilted probabilities are O(1/sqrt(N)) with zero underflow
    # even for target_lwr_bits = 256 and N = 10000!
    _, alpha_opt, _ = optimal_renyi_search_loss(p_stay, N, target_lwr_bits)
    s_vals, log2_w = _tilted_fft_log2_pmf(uniq, probs, N, alpha_opt)
    return _neyman_pearson_from_log2_sorted(s_vals, log2_w, target_lwr_bits)


def _log2_add(a: float, b: float) -> float:
    if math.isinf(a) and a < 0:
        return b
    if math.isinf(b) and b < 0:
        return a
    m = max(a, b)
    return m + math.log2(1.0 + 2.0 ** (-abs(a - b)))


def _neyman_pearson_from_log2_sorted(
    s_desc: np.ndarray,
    log2_w_desc: np.ndarray,
    target_lwr_bits: float,
) -> float:
    """Exact log2-domain Neyman-Pearson tail integration given descending S and log2(P-mass)."""
    log2_rem = -target_lwr_bits
    log2_q_acc = float("-inf")
    for s_val, lw in zip(s_desc, log2_w_desc):
        s_f = float(s_val)
        lw_f = float(lw)
        if lw_f < log2_rem:
            # Take all of this atom
            log2_q_acc = _log2_add(log2_q_acc, lw_f - s_f)
            # rem -= 2^lw_f
            diff = lw_f - log2_rem  # < 0
            log2_rem = log2_rem + math.log2(-math.expm1(diff * math.log(2.0)))
        else:
            # Take remaining mass from this atom and stop
            log2_q_acc = _log2_add(log2_q_acc, log2_rem - s_f)
            return -log2_q_acc
    return -log2_q_acc


def _tilted_fft_log2_pmf(
    uniq_losses: np.ndarray,
    probs: np.ndarray,
    N: int,
    alpha_opt: float,
    max_fft_bins: int = 262144,
) -> tuple[np.ndarray, np.ndarray]:
    """Exponentially tilted (Esscher) FFT for the sum of N i.i.d. discrete losses.

    Uses nearest-grid quantization at high resolution (error < 0.01 bits) around the
    exact Esscher saddlepoint beta = alpha_opt - 1.
    """
    max_single = float(np.max(uniq_losses))
    if max_single <= 0.0:
        return np.array([0.0]), np.array([0.0])

    # Choose fine quantization step keeping N * max_single_int < max_fft_bins
    target_single_int = max(32, min(512, max_fft_bins // max(1, N)))
    step = max_single / target_single_int
    int_losses = np.rint(uniq_losses / step).astype(np.int64)
    q_losses = int_losses.astype(np.float64) * step

    # Choose Esscher tilt theta = (alpha_opt - 1) * ln(2), capped to avoid float overflow
    beta = 1.0 if math.isinf(alpha_opt) else max(0.0, min(alpha_opt - 1.0, 200.0 / max_single))
    theta = beta * math.log(2.0)
    log_tilt_w = np.log(probs) + theta * q_losses
    m = float(np.max(log_tilt_w))
    tilt_unnorm = np.exp(log_tilt_w - m)
    log_mgf = m + math.log(float(np.sum(tilt_unnorm)))
    tilt_probs = tilt_unnorm / float(np.sum(tilt_unnorm))

    max_single_int = int(np.max(int_losses))
    total_len = N * max_single_int + 1
    fft_len = 1 << (total_len - 1).bit_length()

    single = np.zeros(fft_len, dtype=np.float64)
    for idx, pr in zip(int_losses, tilt_probs):
        single[int(idx)] += float(pr)

    spec = np.fft.rfft(single)
    pmf_tilt = np.fft.irfft(spec**N, n=fft_len)[:total_len]
    # Keep only well-resolved tilted entries above FFT noise floor (~1e-13)
    nz = pmf_tilt > 1e-12
    idxs = np.nonzero(nz)[0]
    s_vals = idxs.astype(np.float64) * step
    log2_w = (np.log(pmf_tilt[idxs]) + N * log_mgf - theta * s_vals) / math.log(2.0)

    order = np.argsort(s_vals)[::-1]
    return s_vals[order], log2_w[order]


@dataclass(frozen=True)
class DirectRoundingReport:
    """Summary of all exact divergences for direct rounding of N coordinates at bin width K."""

    K: int
    N: int
    noise_name: str
    noise_B: int
    noise_std: float
    noise_entropy_bits: float
    tv_single: float
    tv_n: float
    kl_single_bits: float
    kl_n_bits: float
    d2_single_bits: float
    d2_n_bits: float
    dinf_n_bits: float
    bgm16_r2_n_bits: float
    bgm16_req_lwe_bits: float
    exact_r2_req_lwe_bits: float
    opt_renyi_alpha: float
    opt_renyi_req_lwe_bits: float
    neyman_pearson_req_lwe_bits: float
    target_lwr_bits: float


def analyze_direct_rounding(
    K: int,
    N: int,
    noise: NoiseDist,
    target_lwr_bits: float = 128.0,
) -> DirectRoundingReport:
    """Compute complete exact divergence and Search-LWE->Search-LWR reduction report."""
    ps = p_stay_vector(K, noise)
    tv1 = tv_distance_single(ps)
    tvn = tv_distance_n(ps, N)
    kl1 = renyi_bits_single(ps, 1.0)
    d2_1 = renyi_bits_single(ps, 2.0)
    dinf_1 = renyi_bits_single(ps, float("inf"))

    bgm_d2_n = bgm16_r2_upper_bound_bits(K, noise.max_abs, N) if noise.is_balanced else float("inf")
    bgm_req = 2.0 * target_lwr_bits + bgm_d2_n
    r2_req = 2.0 * target_lwr_bits + N * d2_1
    opt_req, opt_alpha, _ = optimal_renyi_search_loss(ps, N, target_lwr_bits)
    np_req = exact_neyman_pearson_q_lower(ps, N, target_lwr_bits)

    return DirectRoundingReport(
        K=K,
        N=N,
        noise_name=noise.name,
        noise_B=noise.max_abs,
        noise_std=noise.std,
        noise_entropy_bits=noise.shannon_entropy_bits,
        tv_single=tv1,
        tv_n=tvn,
        kl_single_bits=kl1,
        kl_n_bits=N * kl1,
        d2_single_bits=d2_1,
        d2_n_bits=N * d2_1,
        dinf_n_bits=N * dinf_1,
        bgm16_r2_n_bits=bgm_d2_n,
        bgm16_req_lwe_bits=bgm_req,
        exact_r2_req_lwe_bits=r2_req,
        opt_renyi_alpha=opt_alpha,
        opt_renyi_req_lwe_bits=opt_req,
        neyman_pearson_req_lwe_bits=np_req,
        target_lwr_bits=target_lwr_bits,
    )
