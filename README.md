# `mlwr-reductions`

Empirical divergence lab, barrier audit, and (upcoming) Lean 4 formalization workspace for investigating **MLWE $\to$ MLWR** reductions over power-of-two cyclotomic rings $R_{2^k} = \mathbb{Z}_{2^k}[x]/(x^n + 1)$.

## Layout

- `lab/schemes.py` — Toy, deployed (Kopis-768/1024, Saber, SMAUG-128), and polynomial-regime MLWR parameter sets.
- `lab/rounding.py` — Exact rounding maps, discrete noise distributions, and exact rational/float `p_stay` stay probabilities.
- `lab/divergences.py` — Exact TV, KL, Rényi-$\alpha$, BGM+16 bounds, optimal Rényi-$\alpha^*$, Hockey-Stick $E_\gamma$, and exact Neyman–Pearson tail bounds (via log-space binomial + Esscher-tilted FFT).
- `lab/optimize_noise.py` — Convex/SLSQP noise-shape optimizer $\chi^*$ (under entropy, min-entropy, or variance constraints) and AKPW13/BGM+16 lossy-mode feasibility audit.
- `lab/power2_ring.py` — Exact $R_{2^k} = \mathbb{Z}_{2^k}[x]/(x^n+1)$ negacyclic arithmetic, local-ring unit theorem ($R_{2^k}^\times = \{f : \sum f_i \text{ odd}\}$), Hensel inversion, and exact LHL / intra-bin parity-bias calculator.
- `lab/barriers.py` — Newton–Richelson pointwise affine-agreement testbed and global convex optimizer for probabilistic acceptance filters $g : \mathbb{Z}_K \to [0, 1]$.
- `scripts/run_phase0_audit.py` — Reproduces all Phase 0 tables and writes `results/phase0_audit.json`.
- `docs/sota-baseline.md` — Literature matrix (BPR12 through BTV26 / HMRS25 / Basso et al. 2025/1382).
- `docs/phase0-findings.md` — Quantitative Phase 0 findings and Phase 1 research agenda.

## Quickstart

```bash
uv sync
uv run pytest -v
uv run python scripts/run_phase0_audit.py
```

## Roadmap

- **Phase 0 (Complete):** Exact SOTA baseline, divergence & noise-optimization lab, $R_{2^k}$ local-ring LHL audit, and probabilistic acceptance-filter optimizer.
- **Phase 1 (Next):** Multi-model research & adversarial counterexample gauntlet on Paths A (non-pointwise/block over $R_{2^k}$), B (tight power-of-two Search-MLWR with optimal $\chi^*$ + exact $\mathfrak{m}$-adic regularity), and C (LWE-OD / Hint-MLWE $\to$ $M$-key MLWR).
- **Phase 2:** Lean 4 formalization of every theorem that survives Phase 1's counterexample gauntlet.
