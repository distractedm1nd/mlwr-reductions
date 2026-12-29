# Phase 1 Synthesis: Multi-Model Committee Research & Adversarial Red-Teaming

**Committee:**
- **Claude Fable 5.2** — Lead **Path B1** (`path-b1-fable.md`), Cross-Check **Path C**, Round 2 Red-Team (`redteam-fable.md`)
- **Gemini 4 Neon** — Lead **Path A** (`path-a-neon.md`, `probe_path_a_neon.py`), Cross-Check **Path B1**, Round 2 Red-Team (`redteam-neon.md`, `probe_redteam_neon.py`)
- **Gemini 4 Carbon** — Lead **Path C** (`path-c-carbon.md`), Cross-Check **Path A**, Round 2 Red-Team (`redteam-carbon.md`)
- **Coordinator (Gemini Neon)** — Concrete lattice/hybrid-ISD estimator (`lab/lattice_hardness.py`), toy Path A probe (`scripts/probe_path_a.py`), and independent machine verification suite (`tests/test_phase1_verifications.py`, **14/14 passing in `0.67s`**).
*(Note: Codex GPT-6.3 Astra declined reduction-research and hardness-validation scopes; Path A was reassigned cleanly to Gemini 4 Neon and numerical QA was performed by the coordinator.)*

---

## 1. Severity-Ranked Red-Team Ledger (Disputes Caught & Resolved)

| Severity | Target | Issue Caught in Round 2 | Resolution & Verification |
|---|---|---|---|
| **CRITICAL / HIGH** | **Carbon (Path C §1.3.2)** | **Fable retrieved the primary HMRS25 PDF** (PQCrypto 2026, DOI `10.1007/978-3-032-22695-2_10`) and **refuted Carbon's description of `qLWE -> LWE-OD`**: HMRS25 uses *output-value rejection sampling* (no lossy matrix $A = BC + E$, no wrap-around wall $\sigma = 19.6$, no $-2660$b entropy wall), requires **prime $q$ over unstructured $\mathbb{F}_q^n$** (inapplicable to Kopis $R_{2^{13}}$ without generalization), and reproduces BGM+16 §4 at strictly worse $q \cdot (q/p)$ data complexity. | Discard Carbon's §1.3.2 mechanism; retain the negative conclusion with the **real** HMRS25 barriers (`q ∈ P` + unstructured + $q(q/p)$ rejection). |
| **HIGH** | **Neon (Path A Exec. Verdict & Table 5)** | **Arora–Ge kills ALL $c = 2^{-30}$ multi-ring claims** (independently caught by Carbon, Fable, and Neon self-audit): `Bin(0.5)` saturates deg-2 at `1,157` ring samples (`43–51`b break); `CBD_1` at $c = 2^{-30}$ saturates deg-3 at `297,222` ring samples (`62–74`b break); `CBD_2` at $c = 2^{-30}, m \ge 30$ saturates deg-5 (`97–115`b $< 128$b). Under Arora–Ge-safe $c$, `Bin(0.5)` **never** beats $c=1$ `CBD_1`. | Retract all $c = 2^{-30}$ rows and the `Bin(0.5) > CBD_1` claim. Retain **Arora–Ge-safe `CBD_1` `avoid {2,5}`** at $c \in [2^{-8}, 2^{-11}], m \le 30$ (`255.3`b at $m=3, c=2^{-10}$, verified to `8.88e-16` by all 4 agents). |
| **HIGH** | **Fable (Path B1 §1.5)** | **Positivity proof bug under $B < K$:** Neon disproved Fable's claim $p_{\text{stay}}(r) \ge \frac{1}{2}(1 + \chi(0)) > 0$ under $B < K$ via explicit counterexamples at $K=4, B=3$ ($\chi = \frac{1}{2}\delta_{\pm 3} \implies p_{\text{stay}}(1) = 0, \rho_\alpha = \infty$). | Verified in `test_fable_theorem_b1_positivity_bug_counterexample`. **Lean 4 fix:** require $2B \le K$ (or $\chi(0) > 0$ / $\forall r, p_{\text{stay}}(r) > 0$). |
| **HIGH** | **Carbon (Path C §1.4.3)** | **Soft-Corner Tail-Selection Attack (Neon):** Filtering the 768 coordinates with largest $|w_i - 3.5|$ collapses untruncated `D_Z(2.0)` Carry-Hint MLWE from Carbon's claimed `178.7`b down to **`155.3`b** ($M=2^{10}$), **`100.0`b** ($2^{20}$), and **`50.4`b** ($2^{30}$ — **destroyed!**); `D_Z(3.2)` drops `−31.3`b to `153.0`b. | Verified in `test_carbon_bijections_and_soft_corner_tail_attack`. Strengthens Carbon's Trichotomy (even untruncated Gaussian Carry-Hint collapses at large $M$ unless $\sigma \gtrsim 8$). |
| **MEDIUM-HIGH** | **Neon (§2.1) vs Fable (§1.4) `P_bad`** | **Exact bad-secret probability bug (`Carbon Prop R.1`):** For `CBD_η`, $\Pr[s \in (2\mathfrak{m})^\ell] = 2^{-(n+1)\ell}(1 + \delta_\eta^n)^\ell > 2^{-(n+1)\ell}$ ($\delta_1 = 1 \implies 2^{-768}$; $\delta_4 = 1/8 \implies 2^{-771}(1 + 2^{-768})^3 > 2^{-771}$). **Neon's `<= 2^{-771}` is literally FALSE** (would fail in Lean 4!). Fable's formal upper bound $P_{\text{bad}} = \Pr[s \in (2R_q)^\ell] = 2^{-n\ell} = 2^{-768}$ is **100% exact for every `CBD_η`** (and `0` for nonzero fixed-weight SMAUG). | Verified in `test_exact_bad_secret_probability_dispute_resolved`. **Adopt Fable's $P_{\text{bad}} = \Pr[s \in (2R_q)^\ell] = 2^{-n\ell}$ in Lean 4.** |
| **MEDIUM** | **Fable (Path B1 §2.4)** | **Quantum Core-SVP (`0.265β`) & PK+CT frontier shift:** Under quantum Core-SVP, Fable's $\ell=4$ ($K=64,128$), $\ell=5$ ($K=16$), and $\ell=7$ ($K=8$, `+19.3`b cl.) are all **vacuous** (`−16.5`, `−12.1`, `−17.1`, `−21.4`b). First post-quantum $K=8$ PK rank under B1 alone is **$\ell = 8$** (`+10.5`b); PK+CT at $K=8$ stays vacuous past $\ell = 10$ (`−178.2`b cl. / `−239.1`b qu.). | Report Classical PK, Quantum PK, and PK+CT side-by-side; note Path A + B1 synergy drops $K=8$ non-vacuity to **$\ell = 6$ cl. / $\ell = 7$ qu.**. |
| **MEDIUM** | **Neon (Path A §1.4.2)** | Missing proof that Parity-Invisibility extends to non-product filters on $s \in \mathfrak{m}^3$. | **Patched independently by all 3 agents:** Coordinatewise reflection-invariant Parity-Invisibility holds exactly for `avoid {2,5}` (`7 - 2 = 5`), verified in `test_chain_ring_and_generalized_reflection_parity_invisibility`; fails for `HamComb` and A3 coset filters at $v=1$. |
| **MEDIUM** | **Carbon (Path A §2.4, Path C §1.4.1/C.5)** | (a) Table 2.4 row 3 compared 1-ring `20`b Theorem A.2 saving to 3-ring `135.7`b total (reconciled: sequential amortization saves $m_{\text{ring}} \Delta(c)$); (b) C.5(4) overclaimed `277.6`b floor for non-sample-preserving $A$-preserving filters (`avoid25` hits `255.3`b); (c) residue-0 filtering sharpens C.3 (`D_Z(3.2)` broken in `93.3`b at $M=8$). | Reconciled in `redteam-carbon.md` & `redteam-neon.md`. |
| **LOW** | **Fable (Lean §1.5–1.6) & Neon (Hybrid-ISD)** | (a) Carbon's 4 Lean cleanups (`AdjoinRoot`, pure-`ℚ` discrete Jensen without `ℝ`/`rpow`, unnormalized restricted sum avoiding `P(G)=0`, `roundNear` via `ZMod q` shift `+K/2`); (b) Neon's `corrected_hybrid_isd` (`135.1`b) floors at ~`24`b as $p_0 \to 1$, bracketing `Spike(0.889)` in `[109, 135]`b (both agree it is broken). | Adopt Carbon's Lean cleanups L1–L4; treat hybrid-ISD heuristics as a bracket `[109, 135]`b. |

---

## 2. Per-Path Summary: Proved vs. Measured vs. Conjecture

**Concrete Kopis-768 Baseline (`lab/lattice_hardness.py`, calibrated ±1b to Saber/Kyber specs):**
- **Kopis-768 MLWR PK ($d = 768, q = 2^{13}, p = 2^{10}, K = 8, \text{CBD}_4$ secret):** Classical Core-SVP = **`189.5`b** ($\beta = 649$), Quantum Core-SVP = **`172.0`b**.
- **Kopis-768 `CBD_1`-MLWE ($d = 768, q = 2^{13}$):** Classical Core-SVP = **`162.4`b** ($\beta = 556$), Quantum Core-SVP = **`147.3`b**. (`CBD_2`-MLWE: `169.9`b cl. / `154.2`b qu.)

### Path B1 — Exact Power-of-Two Search-MLWE $\to$ Search-MLWR over $R_{2^k}$ (Fable Lead; Neon Cross-Check)
- **Proved / Machine-Verified:**
  1. **Finite Chain Ring:** $R_{2^k} = \mathbb{Z}_{2^k}[x]/(x^n + 1)$ ($n = 2^r$) has principal maximal ideal $\mathfrak{m} = (x - 1)$ with $(x-1)^n = 2u$ ($u \in R_{2^k}^\times$), total ideal chain $\mathfrak{m}^0 \supset \dots \supset \mathfrak{m}^{kn} = (0)$ of index $2^v$, and $I_s = (s_1, \dots, s_\ell) = \mathfrak{m}^{\nu(s)}$.
  2. **Generalized Parity-Invisibility Theorem:** For even $K$, reflection-symmetric noise $\chi(-e) = \chi(e)$, and *any* coordinatewise reflection-invariant function $F : \mathbb{Z}_K^n \to \mathbb{R}$ (covering both product $p_{\text{stay}}^{1-\alpha}$ and non-product reflection-symmetric filters), $\mathbb{E}_{u \sim U(c + I_s)}[F(u \bmod K)] = \mathbb{E}_{U(\mathbb{Z}_K^n)}[F]$ **EXACTLY (zero bits lost!)** on every $I_s \supseteq 2 R_{2^k}$ ($\nu(s) \le n$). The Phase 0 $2^{-\ell} = 1/8$ "bad secret" event costs **0 bits**.
  3. **Theorem B1 (All-Rational Integer-$\alpha$ Search Reduction, fixed with $2B \le K$ or $\forall r, p_{\text{stay}}(r) > 0$):**
     $$\big(\max\{0,\, \mathrm{Adv}_{\text{MLWR}}(\mathcal{A}) - P_{\text{bad}}\}\big)^\alpha \;\le\; \rho_\alpha^{nm} \cdot \mathrm{Adv}_{\text{MLWE}}(\mathcal{B})^{\alpha - 1}, \qquad P_{\text{bad}} = \Pr[s \in (2 R_q)^\ell] = 2^{-n\ell}\text{ for }\text{CBD}_\eta.$$
     Purely over `ℚ` (integer $\alpha \ge 2$, $\rho_4(\text{CBD}_1, K=8) = 145/108$), zero `ℝ`/`rpow`/`native_decide`.
  4. **Noise-Shape Optimality & Two Sparse Traps:** Under $H_\infty(\chi) \ge 1$ alone, **`CBD_1` is a global minimizer** for every $K \ge 4$ and $\alpha > 1$ (proved in Lean as `cbd1_optimal_minEntropy_ge_one`; strict uniqueness is paper-only via greedy cap-fill). Adding a variance floor triggers a **second sparse trap** (far-tail spikes at $\pm B$), and strictly worsens the lattice margin.
- **Measured (Exact Bits vs. BGM+16 & Kopis-768):**
  - **Kopis-768 PK ($K=8, N=768, \text{CBD}_1, \lambda=128$):** BGM+16 = **`503.2`b** $\to$ Exact $R_2$ = **`344.7`b** $\to$ Theorem B1 ($\alpha=4$) = **`279.5`b** / real $\alpha^* = 4.44$ = **`278.7`b** / Exact NP = **`277.6`b** (`−224.5`b vs BGM+16; **`−116.3`b** short of actual `162.4`b `CBD_1`-MLWE). Max provable Search-MLWR at $K = 8, \ell = 3$ is **`42.6`b** (vs `0`b for BGM+16!).
  - **Kopis-768 PK+CT ($N=1536, \text{CBD}_1$):** BGM+16 = `750.5`b $\to$ Theorem B1 = **`386.3`b** (`α=4`: `388.3`b).
  - **Non-Existence of $K_{\min}$ at $\ell = 3$:** Because both required bits and actual MLWE Core-SVP scale through $\sigma/K$ at fixed $d = 768, p = 2^{10}$, **NO $K \in [8, 4096]$ reaches 128 bits at $\ell = 3$** (margin plateaus at **`−43.6`b** at $K = 128, 256$; max provable Search-MLWR peaks at **`90.1`b**).
  - **Exact Non-Vacuity Rank Frontier (PK, 128-bit, `CBD_1`):**
    - Classical Core-SVP (`0.292β`): $\ell = 4$ marginal (`+0.4`/`+3.6`b at $K = 64, 128$); $\ell = 5 \Rightarrow K_{\min} = 16$ (`+8.4`b); **$\ell = 7 \Rightarrow K_{\min} = 8$ (`+19.3`b, `420.5`b req. vs `439.8`b actual)**.
    - Quantum Core-SVP (`0.265β`): $\ell = 7$ is vacuous (`−21.4`b); **first post-quantum $K = 8$ rank is $\ell = 8$ (`+10.5`b)**. PK+CT at $K = 8$ remains vacuous past $\ell = 10$ (`−178.2`b cl.).
- **Conjecture / Barrier:** Lattice hardness estimates rely on heuristic ADPS16 Core-SVP; closing $\ell = 3, K = 8$ for 128 bits requires a non-pointwise or worst-case reduction that avoids $N D_\alpha$ scaling.

### Path A (Moonshot) — Non-Pointwise / Block / Galois / Coset Filters over $R_{2^k}$ (Neon Lead; Carbon Cross-Check)
- **Proved / Machine-Verified:**
  1. **Hard Barriers for Algebraic Mechanisms A1, A2, A3:**
     - **A1 (Linear recombination & adaptive steering):** Reduces to convex mixture of convolved-noise filters; hitting a $2^{-256}$ comb needs $W \ge 16$ terms, while already at $k = 2..3$ error growth kills even unconstrained 1D optimal filtering. Adaptive subset sums ($|S| \ge 2$) suffer internal carry non-cancellation (`Carbon Theorem A.3`: $D_2 = \infty$ already at $w=2, K=4$).
     - **A2 (Galois automorphisms / trace / subring):** $\sigma_j$ changes $s \to \sigma_j(s)$ (at most $\log_2 n = 8$ bits); characteristic-2 trace $\text{Tr}_{R_n/R_{n/2}} = 2 f_{\text{even}}$ destroys top bits & doubles noise; even-subring projection yields $R_{n/2}^{2\ell}$ MLWR (cannot re-glue into negacyclic $R_n$).
     - **A3 ($\mathfrak{m}^d$-coset filtering):** Exact closed-form $R_2 = [(1 + 1/K)^{n/d} - \frac{1}{2}(2/K)^{n/d}]^d$ (`err = 0.00e+00`); at $n = 256, K = 8$, gain is `4.3e-168`b ($d=1$) and `1.4e-4`b ($d=32$); strictly worsens $D_2$ for symmetric noise.
  2. **Universal Single-Ring Barriers (`Carbon Theorem A.1` + `Neon Theorem 3`):**
     - Kronecker Tensorization Floor: $D_\alpha(P_{\text{MLWR}}^{(1)} \| Q_G^{(1)}) \ge n \cdot D_{\alpha,*}^{(1)}$ for *every* joint $n$-D filter $G$.
     - Loophole-Free Acceptance-Budget Floor: $D_\alpha(P_{\text{MLWR}}^{(1)} \| Q_T^{(1)}) \ge \inf_F D_\alpha(P_{\text{LWR}} \| Q_F) - \log_2(1/c)$. (Closing the floor-only loophole where randomized rounding $F^*(b) = \lfloor (b - \mathrm{Bern}(1/2))/K \rfloor$ turns `Bin(0.5)` into `CBD_1` for free at $c=1$, saving `85.9`b on floor-only `Bin(0.5)`.)
  3. **Genuine Non-Pointwise SOTA Breakthrough (Arora–Ge-Safe Multi-Ring Dominating-Set Filter):**
     - On **`CBD_1` at $K = 8, n = 256$**, the coordinatewise reflection-invariant non-product filter $g(b) = \mathbf{1}_{\#\{b_i \in \{2,5\}\} \le \tau_{\text{bad}}}$ at $c = 2^{-10}$ (capturing `85%` of Carbon's $c \to 0$ Theorem A.1 ceiling and `96.7%` of the 10-bit Theorem A.2 ceiling at $\alpha = 6$, with exact Parity-Invisibility on $I_s \supseteq 2 R_{2^k}$!) achieves:
       - **$m_{\text{ring}} = 3$ (Kopis-768 PK, `3,072` ring samples = `1.0%` of deg-3 Arora–Ge limit):** **`255.3`b** (`255.09`b at $\alpha^* = 5.80$; **`+23.4`b gross / `+11.8`b NET** over direct rounding `278.7`b, beating Exact Neyman–Pearson `277.6`b!).
       - **$m_{\text{ring}} = 6$ (PK+CT, `2.1%` of Arora–Ge):** **`354.4`b** (`+31.9`b gross / `+19.3`b net).
       - **Path A + B1 Synergy (`Carbon §2.2`):** Lowers the $K = 8$ non-vacuity frontier by **one full module rank** — **$\ell = 6$ classical** (`+1.7`b net / `+14.2`b gross) and **$\ell = 7$ post-quantum** (`+12.3`b gross / `+0.3`b net at $c = 2^{-11}$)!
- **Retracted / Still Barrier:** All $c = 2^{-30}$ cells (`Bin(0.5)`, `CBD_1`, `CBD_2` $m \ge 30$) are killed by Arora–Ge; even at `255.3`b, single-ring barriers guarantee no polynomial-$1/c$ per-ring filter closes Kopis-768 PK (`162.4`b actual).

### Path C — Direct LWE-OD / Hint-MLWE $\to$ $M$-Key Kopis MLWR at $K = 8$ (Carbon Lead; Fable Cross-Check)
- **Proved / Machine-Verified:**
  1. **Exact Sufficiency & Carry-Hint Bijections (`Theorems C.1, C.2, C.4(1)`):**
     - $M$-key Kopis-768 MLWR at $K = 8$ is $1\times$-tightly isomorphic ($\text{TV} = 0, D_\infty = 0$, zero $M$-loss) to dithered MLWE-OD ($\chi^{\text{dither}}_x = U(\{-(x \bmod 8), \dots, 7 - (x \bmod 8)\})$).
     - The minimal exact hint closing MLWE $\to$ MLWR is the signed bin-carry $c_i = \lfloor ((x_i \bmod 8) + e_i)/8 \rfloor$ (`0.125`b/coord for `Bin(0.5)`, `0.203`b for `CBD_1`, `0.308`b for `CBD_2`), deterministically equivalent to the 1-bit unsigned crossing bit for all $B \le 4$, with exact bijection $(A, b, c) \Longleftrightarrow (A, \lfloor As/8 \rfloor, (As \bmod 8) + e)$.
  2. **Brutal Non-Tautologicality Verdict (`Theorems C.3, C.4(2), C.5` + Neon Soft-Corner + Fable HMRS25 Refutation):** **No Hint-MLWE or LWE-OD variant provides a non-tautological hardness proof of Kopis-768 MLWR at $K = 8$:**
     - $h = (As) \bmod 8$ is universally vacuous across all $\chi$ (broken in `0`b for `CBD_1..3`, `0.74`b at $M=6$ for `D_Z(2.0)`, and `93.3`b at $M=8$ for `D_Z(3.2)` via residue-0 filtering).
     - Bounded-noise Carry-Hint MLWE collapses via known-location corner equations $w_i \in \{-B, 7+B\}$ (verified at full $d = 768$ over $\mathbb{Z}_{8192}$ by Fable: **broken at $M = 11$ (`Bin`), $21$ (`CBD_1`), $84$ (`CBD_2`), $1350$ (`CBD_4`)**).
     - Untruncated Gaussian Carry-Hint MLWE collapses via Neon's **Soft-Corner Tail-Selection Attack** (`D_Z(2.0)` falls to `100.0`b at $M = 2^{20}$ and **`50.4`b** at $M = 2^{30}$), and when $\sigma \gtrsim 8$ survives, it embeds raw MLWR verbatim alongside extra leakage (strictly *stronger* / less conservative than raw MLWR: `173.4`b vs `189.5`b).
     - KLSS23 Hint-MLWE requires Gaussian-masked linear hints with width blowing up as $\sqrt{M}$; HMRS25 (`2025/2225`) requires prime $q$ over unstructured $\mathbb{F}_q^n$ and reproduces BGM+16 §4 at worse $q(q/p)$ data complexity.
     - Single-secret $M$-key Kopis diversification (Case b) suffers $\Theta(M)$ bits of direct-rounding divergence (`83,857`b at $M = 2^{10}$), while raw $K = 8$ MLWR stays immune to Arora–Ge past $M = 2^{30}$.
- **Scope Caveat (Conjecture / Open):** Theorem C.5 rules out $A$-preserving reductions; non-$A$-preserving / rewinding reductions remain theoretically open (though lossy-mode is ruled out at $\ell = 3$ by the $-2660$b entropy wall).

---

## 3. Where the Committee Disagreed (and Resolution)

| Disagreement | Positions | Coordinator Resolution |
|---|---|---|
| **1. Phase 2 Lean 4 Scope** | **Fable:** Path B1 alone (~1.5k LOC) + optional single-ring lower bound; exclude Path A filter & Path C. **Carbon & Neon:** Unified 3-tier package — P0 Path B1 (`AdjoinRoot` + pure-`ℚ` Jensen), P1 Path A reflection-invariant multi-ring filter (reusing the same Parity-Invisibility lemma!), P2 tiny Path C bijection (~150 LOC). | **Adopt Fable's strict P0 core + Carbon/Neon's unified Parity-Invisibility interface (see §4):** prove Parity-Invisibility ONCE in its generalized reflection-invariant form (same proof length as product-only!), ship P0 Path B1 + single-ring lower bound first, and keep Path A multi-ring (`avoid {2,5}`) as a cleanly separable P1 module (never bloating the P0 trust base). Exclude Path C tautology from the security-reduction core. |
| **2. `P_bad` Set (`(2R)^ℓ` vs `(2m)^ℓ`)** | **Fable (R1) & Carbon (R2):** Use $P_{\text{bad}} = \Pr[s \in (2R_q)^\ell] = 2^{-n\ell} = 2^{-768}$ (exact for all `CBD_η`). **Neon (R1) & Fable (R2):** Adopted tighter `(2m)^ℓ` claiming `2^{-771}`. | **Resolved in favor of Fable R1 / Carbon R2 (`(2R_q)^ℓ = 2^{-768}`):** Carbon proved `Pr[s ∈ (2m)^ℓ] = 2^{-(n+1)ℓ}(1 + δ_η^n)^ℓ > 2^{-(n+1)ℓ}` (`test_exact_bad_secret_probability_dispute_resolved`), so `≤ 2^{-771}` is literally false in Lean! `(2R_q)^ℓ` is exact, clean, and loses 0 practical bits. |
| **3. Hybrid-ISD Model on `Spike(0.889)`** | **`lab` (`109.5`b)** vs **Neon (`135.1`b)**. | **Bracket `[109, 135]`b (`Fable §3.2`):** Neon's model artificially floors at ~`24`b as $p_0 \to 1$; both heuristics agree variance-floor spikes are unsafe. Never canonize either as exact. |

---

## 4. Concrete Phase 2 Lean 4 Recommendation

**Primary Target (P0 — ~1,100–1,300 LOC, 100% pure `ℚ`, zero `ℝ`/`rpow`/`native_decide`, Mathlib + Lean kernel only):**
1. **`MLWR/Power2Ring.lean` (~350 LOC):** Define `Rq n k := AdjoinRoot (X^n + 1 : Polynomial (ZMod (2^k)))` (Carbon Fix L3), coefficient `LinearEquiv`, unit characterization (`IsUnit f ↔ ε f = 1`), `(X - 1)^n = 2 * u`, and `Corollary 1.3'` (`∃ j, s_j ∉ 2R → 2R ⊆ I_s`).
2. **`MLWR/ParityInvisibility.lean` (~250 LOC):** Ideal pushforward (`Lemma 1.4–1.5`) + **Generalized Coordinatewise Reflection-Symmetric Parity-Invisibility Lemma** (handles both floor and nearest rounding via `ZMod q` shift `+ K/2` [Carbon Fix L4], and serves both Path B1 and Path A at zero extra cost!).
3. **`MLWR/SearchReduction.lean` (~450 LOC):** **Theorem B1** for integer `α ≥ 2` and symmetric `χ` with explicit positivity hypothesis `2 * B ≤ K` (Neon bug fix!), unnormalized restricted-sum pure-`ℚ` discrete Jensen (`ConvexOn.map_sum_le` on `convexOn_pow α`, Carbon Fixes L1–L2 — zero `P(G) = 0` division, zero `ℝ`), `P_bad = Pr[s ∈ (2R_q)^ℓ] = 2^{-nℓ}`, `CBD_1` greedy cap-fill optimality, and `norm_num` certification (`ρ_4(CBD_1, K=8) = 145/108`, Kopis-768 PK `279.5`b, and rank-7 cl. / rank-8 qu. $K=8$ certifications).
4. **`MLWR/Barriers.lean` (~200 LOC):** Companion negative theorems — **Neon Theorem 3** (loophole-free single-ring lower bound) and **Carbon Theorem A.1** (Kronecker tensorization floor), formally bounding the entire per-ring search space.

**Optional P1 Extension (~250 LOC, strictly modular after P0 builds green):**
- **`MLWR/MultiRingFilter.lean`:** Plug the `avoid {2,5}` coordinatewise reflection-invariant filter directly into `MLWR/ParityInvisibility.lean` to certify the non-pointwise multi-ring SOTA bound (`255.3`b at $K = 8, m = 3, c = 2^{-10}$, lowering $K = 8$ non-vacuity to $\ell = 6$ classical / $\ell = 7$ quantum).
