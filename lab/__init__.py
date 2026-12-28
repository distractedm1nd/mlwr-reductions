"""Empirical divergence, barrier, and algebra lab for MLWE -> MLWR reductions."""

from lab.schemes import SCHEMES, SchemeParams
from lab.rounding import (
    NoiseDist,
    binary_noise,
    cbd_noise,
    discrete_gaussian_noise,
    p_stay_vector,
    p_stay_exact_fraction,
    round_floor,
    round_nearest,
    ternary_noise,
    uniform_onesided_noise,
    uniform_sym_noise,
)
from lab.divergences import (
    DirectRoundingReport,
    analyze_direct_rounding,
    bgm16_r2_upper_bound_bits,
    exact_hockey_stick_n,
    exact_neyman_pearson_q_lower,
    optimal_renyi_search_loss,
    renyi_bits_single,
    tv_distance_n,
)

__all__ = [
    "SCHEMES",
    "SchemeParams",
    "NoiseDist",
    "binary_noise",
    "cbd_noise",
    "discrete_gaussian_noise",
    "p_stay_vector",
    "p_stay_exact_fraction",
    "round_floor",
    "round_nearest",
    "ternary_noise",
    "uniform_onesided_noise",
    "uniform_sym_noise",
    "DirectRoundingReport",
    "analyze_direct_rounding",
    "bgm16_r2_upper_bound_bits",
    "exact_hockey_stick_n",
    "exact_neyman_pearson_q_lower",
    "optimal_renyi_search_loss",
    "renyi_bits_single",
    "tv_distance_n",
]
