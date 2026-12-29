"""Concrete MLWR / LWR parameter sets (toy, deployed schemes, and theoretical regimes)."""

from __future__ import annotations

from dataclasses import dataclass
import math


@dataclass(frozen=True)
class SchemeParams:
    """Parameters for an LWR / Module-LWR instance.

    Attributes:
        name: Human-readable identifier.
        n: Ring degree (1 for plain LWR; 256 for Kopis/Saber/SMAUG).
        ell: Module rank (secret vector has `ell` ring elements, dimension `d = n * ell`).
        q: Large modulus.
        p: Rounded modulus (`p < q`).
        samples_ring: Number of ring samples `m_ring` in one PK (or PK+CT).
            Total scalar rounded coordinates is `N = n * samples_ring`.
        secret_desc: Human description of secret distribution.
        secret_entropy_per_coord: Approximate Shannon entropy per secret coordinate (bits).
        target_security_bits: Target security level lambda (bits).
        notes: Source / context notes.
    """

    name: str
    n: int
    ell: int
    q: int
    p: int
    samples_ring: int
    secret_desc: str
    secret_entropy_per_coord: float
    target_security_bits: float
    notes: str = ""

    @property
    def dim(self) -> int:
        """Total scalar secret dimension d = n * ell."""
        return self.n * self.ell

    @property
    def num_coords(self) -> int:
        """Total scalar rounded coordinates N = n * samples_ring."""
        return self.n * self.samples_ring

    @property
    def ratio_exact(self) -> float:
        """Modulus ratio q / p."""
        return self.q / self.p

    @property
    def bin_width(self) -> int | None:
        """Exact integer bin width K = q / p if p divides q, else None."""
        return self.q // self.p if self.q % self.p == 0 else None

    @property
    def log2_q(self) -> float:
        return math.log2(self.q)

    @property
    def log2_p(self) -> float:
        return math.log2(self.p)

    @property
    def total_secret_entropy_bits(self) -> float:
        return self.dim * self.secret_entropy_per_coord


def _cbd_entropy(eta: int) -> float:
    """Exact Shannon entropy (in bits) of centered binomial CBD_eta (sum of eta +/- pairs)."""
    # CBD_eta = B(2*eta, 1/2) - eta
    n_trials = 2 * eta
    total = 2**n_trials
    ent = 0.0
    for k in range(n_trials + 1):
        p = math.comb(n_trials, k) / total
        if p > 0:
            ent -= p * math.log2(p)
    return ent


SCHEMES: dict[str, SchemeParams] = {
    "toy-16-4": SchemeParams(
        name="toy-16-4",
        n=2,
        ell=2,
        q=16,
        p=4,
        samples_ring=2,
        secret_desc="U({-1,0,1})",
        secret_entropy_per_coord=math.log2(3),
        target_security_bits=8.0,
        notes="Tiny counterexample lab parameter set (K=4, N=4).",
    ),
    "toy-32-4": SchemeParams(
        name="toy-32-4",
        n=4,
        ell=2,
        q=32,
        p=4,
        samples_ring=2,
        secret_desc="U({-1,0,1})",
        secret_entropy_per_coord=math.log2(3),
        target_security_bits=12.0,
        notes="Tiny counterexample lab parameter set matching K=8 (N=8).",
    ),
    "kopis-768-pk": SchemeParams(
        name="kopis-768-pk",
        n=256,
        ell=3,
        q=2**13,
        p=2**10,
        samples_ring=3,
        secret_desc="CBD_4 (mu=8)",
        secret_entropy_per_coord=_cbd_entropy(4),
        target_security_bits=128.0,
        notes="Xiphos-768 / Kopis-768 single public key (ell=3, q=8192, p=1024, K=8, N=768).",
    ),
    "kopis-768-pk-ct": SchemeParams(
        name="kopis-768-pk-ct",
        n=256,
        ell=3,
        q=2**13,
        p=2**10,
        samples_ring=6,
        secret_desc="CBD_4 (mu=8)",
        secret_entropy_per_coord=_cbd_entropy(4),
        target_security_bits=128.0,
        notes="Kopis-768 PK + ciphertext vector (2*ell=6 ring samples, N=1536, K=8).",
    ),
    "kopis-1024-pk": SchemeParams(
        name="kopis-1024-pk",
        n=256,
        ell=4,
        q=2**13,
        p=2**10,
        samples_ring=4,
        secret_desc="CBD_3 (mu=6)",
        secret_entropy_per_coord=_cbd_entropy(3),
        target_security_bits=192.0,
        notes="Xiphos-1024 / Kopis-1024 single public key (ell=4, q=8192, p=1024, K=8, N=1024).",
    ),
    "kopis-1280-pk": SchemeParams(
        name="kopis-1280-pk",
        n=256,
        ell=5,
        q=2**16,
        p=2**10,
        samples_ring=5,
        secret_desc="CBD_2 (mu=4)",
        secret_entropy_per_coord=_cbd_entropy(2),
        target_security_bits=128.0,
        notes=(
            "Track B Kopis-1280 single public key (one diversified key; ell=5, q=65536, p=1024, "
            "K=64, N=1280; 163.0b cl / 145.2b q Search-MLWR; vacuous at M=10^6)."
        ),
    ),
    "kopis-1280-ct": SchemeParams(
        name="kopis-1280-ct",
        n=256,
        ell=5,
        q=2**16,
        p=2**10,
        samples_ring=6,
        secret_desc="CBD_2 (mu=4)",
        secret_entropy_per_coord=_cbd_entropy(2),
        target_security_bits=128.0,
        notes=(
            "Track B Kopis-1280 6-sample uniform-regressor proxy (ell=5, m=6, q=65536, p=1024, "
            "K=64, N=1536; 157.0b cl / 139.2b q Search-MLWR)."
        ),
    ),
    "kopis-1280-pk-ct": SchemeParams(
        name="kopis-1280-pk-ct",
        n=256,
        ell=5,
        q=2**16,
        p=2**10,
        samples_ring=10,
        secret_desc="CBD_2 (mu=4)",
        secret_entropy_per_coord=_cbd_entropy(2),
        target_security_bits=128.0,
        notes=(
            "Track B Kopis-1280 10-sample uniform-regressor proxy (two diversified keys sharing s; "
            "ell=5, m=10, q=65536, p=1024, K=64, N=2560; 134.5b cl / 118.5b q Search-MLWR, "
            "classical-only >= 128b)."
        ),
    ),
    "saber-pk": SchemeParams(
        name="saber-pk",
        n=256,
        ell=3,
        q=2**13,
        p=2**10,
        samples_ring=3,
        secret_desc="CBD_4 (mu=8)",
        secret_entropy_per_coord=_cbd_entropy(4),
        target_security_bits=128.0,
        notes="NIST Round 3 Saber PK (same MLWR lattice params as Kopis-768).",
    ),
    "smaug-128-pk": SchemeParams(
        name="smaug-128-pk",
        n=256,
        ell=2,
        q=2**10,
        p=2**8,
        samples_ring=2,
        secret_desc="sparse ternary",
        secret_entropy_per_coord=1.0,
        target_security_bits=128.0,
        notes="SMAUG-T Level 1 PK (q=1024, p=256, K=4, N=512).",
    ),
    "poly-k256": SchemeParams(
        name="poly-k256",
        n=256,
        ell=3,
        q=2**18,
        p=2**10,
        samples_ring=3,
        secret_desc="CBD_4 (mu=8)",
        secret_entropy_per_coord=_cbd_entropy(4),
        target_security_bits=128.0,
        notes="Intermediate polynomial modulus regime: K = q/p = 256, N = 768.",
    ),
    "poly-k4096": SchemeParams(
        name="poly-k4096",
        n=256,
        ell=3,
        q=2**22,
        p=2**10,
        samples_ring=3,
        secret_desc="CBD_4 (mu=8)",
        secret_entropy_per_coord=_cbd_entropy(4),
        target_security_bits=128.0,
        notes="BGM+16-feasible polynomial modulus regime: K = q/p = 4096, N = 768.",
    ),
    "poly-k65536": SchemeParams(
        name="poly-k65536",
        n=256,
        ell=3,
        q=2**26,
        p=2**10,
        samples_ring=3,
        secret_desc="CBD_4 (mu=8)",
        secret_entropy_per_coord=_cbd_entropy(4),
        target_security_bits=128.0,
        notes="Large polynomial modulus regime: K = q/p = 65536, N = 768.",
    ),
}
