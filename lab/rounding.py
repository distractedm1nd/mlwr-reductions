"""Exact rounding maps and discrete noise distributions over Z_q."""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import math
import numpy as np


def round_floor(x: int, q: int, p: int) -> int:
    """Floor rounding Z_q -> Z_p: floor(p * (x mod q) / q) mod p."""
    return ((p * (x % q)) // q) % p


def round_nearest(x: int, q: int, p: int) -> int:
    """Nearest rounding Z_q -> Z_p matching Kopis/Saber when p | q: floor((p*(x mod q) + q//2) / q) mod p."""
    return ((p * (x % q) + (q // 2)) // q) % p


@dataclass(frozen=True)
class NoiseDist:
    """Finite discrete integer noise distribution on Z.

    `support` holds distinct integer offsets and `probs` holds nonnegative
    probabilities summing to 1. Optionally stores exact `Fraction` probabilities
    when constructed from exact rational formulas.
    """

    name: str
    support: tuple[int, ...]
    probs: tuple[float, ...]
    exact_probs: tuple[Fraction, ...] | None = None

    def __post_init__(self) -> None:
        if len(self.support) != len(self.probs) or len(self.support) == 0:
            raise ValueError("support and probs must be non-empty and same length")
        if len(set(self.support)) != len(self.support):
            raise ValueError("support values must be distinct")
        if any(p < -1e-15 for p in self.probs):
            raise ValueError("probabilities must be non-negative")
        s = sum(self.probs)
        if abs(s - 1.0) > 1e-9:
            raise ValueError(f"probabilities must sum to 1, got {s}")
        if self.exact_probs is not None:
            if len(self.exact_probs) != len(self.support):
                raise ValueError("exact_probs length mismatch")
            if sum(self.exact_probs) != Fraction(1, 1):
                raise ValueError(f"exact_probs must sum to 1, got {sum(self.exact_probs)}")

    @property
    def max_abs(self) -> int:
        """L_infty bound B = max |e| over nonzero-probability support."""
        nz = [abs(e) for e, p in zip(self.support, self.probs) if p > 0.0]
        return max(nz) if nz else 0

    @property
    def mean(self) -> float:
        return sum(e * p for e, p in zip(self.support, self.probs))

    @property
    def variance(self) -> float:
        mu = self.mean
        return sum(((e - mu) ** 2) * p for e, p in zip(self.support, self.probs))

    @property
    def std(self) -> float:
        return math.sqrt(self.variance)

    @property
    def expected_abs(self) -> float:
        return sum(abs(e) * p for e, p in zip(self.support, self.probs))

    @property
    def shannon_entropy_bits(self) -> float:
        return -sum(p * math.log2(p) for p in self.probs if p > 0.0)

    @property
    def min_entropy_bits(self) -> float:
        pmax = max(self.probs)
        return -math.log2(pmax) if pmax > 0.0 else float("inf")

    @property
    def is_balanced(self) -> bool:
        """BGM+16 balanced condition: Pr[e <= 0] >= 1/2 and Pr[e >= 0] >= 1/2."""
        p_le = sum(p for e, p in zip(self.support, self.probs) if e <= 0)
        p_ge = sum(p for e, p in zip(self.support, self.probs) if e >= 0)
        return p_le >= 0.5 - 1e-12 and p_ge >= 0.5 - 1e-12

    def shifted(self, shift: int) -> NoiseDist:
        """Return e + shift."""
        return NoiseDist(
            name=f"{self.name}+{shift}",
            support=tuple(e + shift for e in self.support),
            probs=self.probs,
            exact_probs=self.exact_probs,
        )


def binary_noise(p1: float = 0.5) -> NoiseDist:
    """Binary noise on {0, 1} with Pr[1] = p1."""
    exact = None
    if abs(p1 - 0.5) < 1e-15:
        exact = (Fraction(1, 2), Fraction(1, 2))
    return NoiseDist(
        name=f"Bin({p1:g})",
        support=(0, 1),
        probs=(1.0 - p1, p1),
        exact_probs=exact,
    )


def ternary_noise(p_nonzero: float = 0.5) -> NoiseDist:
    """Symmetric ternary noise on {-1, 0, 1} with Pr[+/-1] = p_nonzero/2, Pr[0] = 1 - p_nonzero."""
    p_side = p_nonzero / 2.0
    p0 = 1.0 - p_nonzero
    exact = None
    if abs(p_nonzero - 0.5) < 1e-15:
        exact = (Fraction(1, 4), Fraction(1, 2), Fraction(1, 4))
    elif abs(p_nonzero - 2.0 / 3.0) < 1e-15:
        exact = (Fraction(1, 3), Fraction(1, 3), Fraction(1, 3))
    return NoiseDist(
        name=f"Tern(p_nz={p_nonzero:g})",
        support=(-1, 0, 1),
        probs=(p_side, p0, p_side),
        exact_probs=exact,
    )


def uniform_sym_noise(B: int) -> NoiseDist:
    """Uniform distribution on {-B, ..., B}."""
    if B < 0:
        raise ValueError("B must be >= 0")
    supp = tuple(range(-B, B + 1))
    n = 2 * B + 1
    return NoiseDist(
        name=f"U[-{B},{B}]",
        support=supp,
        probs=tuple(1.0 / n for _ in supp),
        exact_probs=tuple(Fraction(1, n) for _ in supp),
    )


def uniform_onesided_noise(B: int) -> NoiseDist:
    """Uniform distribution on {0, ..., B}."""
    if B < 0:
        raise ValueError("B must be >= 0")
    supp = tuple(range(0, B + 1))
    n = B + 1
    return NoiseDist(
        name=f"U[0,{B}]",
        support=supp,
        probs=tuple(1.0 / n for _ in supp),
        exact_probs=tuple(Fraction(1, n) for _ in supp),
    )


def cbd_noise(eta: int) -> NoiseDist:
    """Centered binomial distribution CBD_eta on {-eta, ..., eta} (variance = eta/2)."""
    if eta < 1:
        raise ValueError("eta must be >= 1")
    n_trials = 2 * eta
    denom = 2**n_trials
    supp = tuple(range(-eta, eta + 1))
    exact = tuple(Fraction(math.comb(n_trials, k + eta), denom) for k in supp)
    probs = tuple(float(f) for f in exact)
    return NoiseDist(name=f"CBD_{eta}", support=supp, probs=probs, exact_probs=exact)


def discrete_gaussian_noise(sigma: float, tail_cut: int | None = None) -> NoiseDist:
    """Truncated discrete Gaussian D_{Z, sigma} proportional to exp(-x^2 / (2 sigma^2))."""
    if sigma <= 0:
        raise ValueError("sigma must be > 0")
    B = tail_cut if tail_cut is not None else max(1, int(math.ceil(6.0 * sigma)))
    supp = tuple(range(-B, B + 1))
    weights = np.array([math.exp(-(x * x) / (2.0 * sigma * sigma)) for x in supp], dtype=np.float64)
    probs = weights / weights.sum()
    return NoiseDist(name=f"D_Z(s={sigma:g})", support=supp, probs=tuple(float(p) for p in probs))


def p_stay_vector(K: int, noise: NoiseDist) -> np.ndarray:
    """Exact vector p_stay[r] = Pr_{e ~ noise}[0 <= r + e < K] for r in {0, ..., K-1}.

    Valid when p | q with bin width K = q / p (and assuming noise support width < q,
    so wrap-around mod q cannot land back in the same bin; for exact wrap-around on
    arbitrary (q, p), use `p_stay_general_qp`).
    """
    if K < 2:
        raise ValueError("K must be >= 2")
    out = np.zeros(K, dtype=np.float64)
    for e, prob in zip(noise.support, noise.probs):
        if prob == 0.0:
            continue
        lo = max(0, -e)
        hi = min(K, K - e)
        if lo < hi:
            out[lo:hi] += prob
    return out


def p_stay_exact_fraction(K: int, noise: NoiseDist) -> list[Fraction]:
    """Exact rational vector p_stay[r] = Pr[0 <= r + e < K] for r in {0, ..., K-1}."""
    if noise.exact_probs is None:
        raise ValueError(f"NoiseDist {noise.name} does not carry exact_probs")
    out = [Fraction(0, 1) for _ in range(K)]
    for e, prob in zip(noise.support, noise.exact_probs):
        lo = max(0, -e)
        hi = min(K, K - e)
        for r in range(lo, hi):
            out[r] += prob
    return out


def p_stay_general_qp(q: int, p: int, noise: NoiseDist, nearest: bool = True) -> np.ndarray:
    """Exact p_stay[x] = Pr_{e ~ noise}[round(x + e) == round(x)] for every x in Z_q.

    Handles both p | q and non-dividing (q, p), including wrap-around modulo q.
    """
    rnd = round_nearest if nearest else round_floor
    base = np.array([rnd(x, q, p) for x in range(q)], dtype=np.int64)
    out = np.zeros(q, dtype=np.float64)
    for e, prob in zip(noise.support, noise.probs):
        if prob == 0.0:
            continue
        shifted = np.roll(base, -e % q)
        out += prob * (shifted == base)
    return out
