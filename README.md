# `mlwr-reductions`

Empirical divergence lab, barrier audit, and pure-`ℚ` Lean 4 formalization workspace for investigating **MLWE $\to$ MLWR** reductions over power-of-two cyclotomic rings $R_{2^k} = \mathbb{Z}_{2^k}[x]/(x^n + 1)$.

## Layout

- `lab/schemes.py` — Toy, deployed (Kopis-768/1024, Saber, SMAUG-128), and polynomial-regime MLWR parameter sets.
- `lab/rounding.py` — Exact rounding maps, discrete noise distributions, and exact rational/float `p_stay` stay probabilities.
- `lab/divergences.py` — Exact TV, KL, Rényi-$\alpha$, BGM+16 bounds, optimal Rényi-$\alpha^*$, Hockey-Stick $E_\gamma$, and exact Neyman–Pearson tail bounds (via log-space binomial + Esscher-tilted FFT).
- `lab/optimize_noise.py` — Convex/SLSQP noise-shape optimizer $\chi^*$ (under entropy, min-entropy, or variance constraints) and AKPW13/BGM+16 lossy-mode feasibility audit.
- `lab/power2_ring.py` — Exact $R_{2^k} = \mathbb{Z}_{2^k}[x]/(x^n+1)$ negacyclic arithmetic, local-ring unit theorem ($R_{2^k}^\times = \{f : \sum f_i \text{ odd}\}$), Hensel inversion, and exact LHL / intra-bin parity-bias calculator.
- `lab/barriers.py` — Newton–Richelson pointwise affine-agreement testbed and global convex optimizer for probabilistic acceptance filters $g : \mathbb{Z}_K \to [0, 1]$.
- `lab/lattice_hardness.py` — ADPS16 Core-SVP (classical & quantum) + Bai–Galbraith + sparse-error hybrid-ISD concrete MLWE/MLWR hardness estimator.
- `scripts/run_phase0_audit.py` — Reproduces all Phase 0 tables and writes `results/phase0_audit.json`.
- `scripts/probe_path_a.py`, `scripts/probe_path_a_neon.py`, `scripts/probe_redteam_neon.py` — Phase 1 Path A & Round 2 red-team verification scripts.
- `docs/sota-baseline.md` — Literature matrix (BPR12 through BTV26 / HMRS25 / Basso et al. 2025/1382).
- `docs/phase0-findings.md` — Quantitative Phase 0 findings.
- `docs/phase1-synthesis.md` — Severity-ranked Phase 1 multi-model committee synthesis, red-team ledger, and Phase 2 Lean 4 blueprint (full Round 1 & Round 2 memos under `docs/phase1/`).

## Quickstart

```bash
uv sync
uv run pytest -v
uv run python scripts/run_phase0_audit.py
```

## Roadmap

- **Phase 0 (Complete):** Exact SOTA baseline, divergence & noise-optimization lab, $R_{2^k}$ local-ring LHL audit, and probabilistic acceptance-filter optimizer.
- **Phase 1 (Complete):** 3-model committee (Claude Fable 5.2, Gemini 4 Neon, Gemini 4 Carbon) Round 1 leads + Round 2 adversarial red-teaming across Paths A, B1, and C (`14/14` machine-verified tests in `tests/`).
- **Phase 2 P0 (Complete, committee-audited):** Pure-`ℚ` Lean 4 formalization of Path B1 + single-ring barriers (`MLWR/{Power2Ring,ParityInvisibility,SearchReduction,Barriers,TrustBoundary,CensusCheck}.lean`, `lake build --wfail`, zero `ℝ`/`rpow`/`native_decide`/`sorry`).
- **Phase 2 P1 (In Progress):** Non-pointwise multi-ring reflection-invariant filter extension (`MLWR/MultiRingFilter.lean`).
