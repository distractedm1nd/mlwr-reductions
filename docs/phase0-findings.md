# Phase 0 Empirical & Barrier Audit Findings

All numbers below are reproducible via `uv run python scripts/run_phase0_audit.py` (saved in `results/phase0_audit.json`) and verified by exact-rational / exhaustive tests in `tests/test_lab.py` (`8/8` passing).

---

## Finding 1 — Exact Tightness Gap Inside Direct-Rounding Search Reductions (Path B)

For **Search-MLWE $\to$ Search-MLWR** (sample-preserving, dimension-preserving, works directly over $R_{2^{13}}$ without per-coordinate rejection blowup), BGM+16 Theorem 1 loses **225 to 697 bits** of slack on Kopis-768 ($K=8, N=768, \lambda_{\text{LWR}} = 128$) simply from bounding $p_{\text{stay}}(r) \ge 1/2$ uniformly across all $2B$ border offsets and fixing $\alpha = 2$:

| Regime | $K$ | $N$ | Noise $\chi$ | $H(\chi)$ | BGM+16 Thm 1 Req. LWE | Exact $R_2$ Req. LWE | Optimal Rényi $\alpha^*$ Req. LWE | Exact Neyman–Pearson Req. LWE | Tighter vs BGM+16 |
|---|---:|---:|---|---:|---:|---:|---:|---:|---:|
| `kopis-768-pk` | 8 | 768 | `Bin(0.5)` | 1.00 | 503.2 | 386.5 | 364.6 ($\alpha^*=2.64$) | **362.1** | −141.1 bits |
| `kopis-768-pk` | 8 | 768 | `Tern(0.5)` (`CBD_1`) | 1.50 | 503.2 | 344.7 | 278.7 ($\alpha^*=4.44$) | **277.6** | **−225.6 bits** |
| `kopis-768-pk` | 8 | 768 | `CBD_2` | 2.03 | 705.3 | 391.7 | 337.7 ($\alpha^*=3.79$) | **336.3** | **−369.0 bits** |
| `kopis-768-pk` | 8 | 768 | `D_Z(s=1.0)` | 2.05 | 1024.0 | 385.7 | 328.6 ($\alpha^*=3.94$) | **327.3** | **−696.7 bits** |
| `smaug-128-pk` | 4 | 512 | `Tern(0.5)` (`CBD_1`) | 1.50 | 555.5 | 369.9 | 294.9 ($\alpha^*=5.51$) | **294.1** | **−261.4 bits** |
| `poly-k256` | 256 | 768 | `D_Z(s=3.2)` | 3.73 | 386.5 | 271.9 | 192.3 ($\alpha^*=4.91$) | **191.2** | **−195.3 bits** |
| `poly-k4096` | 4096 | 768 | `D_Z(s=3.2)` | 3.73 | 265.7 | 257.0 | 152.0 ($\alpha^*=8.28$) | **151.4** | **−114.3 bits** |
| `poly-k65536` | 65536 | 768 | `D_Z(s=32)` | 7.05 | 261.4 | 256.6 | 150.0 ($\alpha^*=8.64$) | **149.4** | **−112.0 bits** |

**Two structural lessons:**
1. **Optimal Rényi-$\alpha^*$ is the exact Cramér/Chernoff envelope of Neyman–Pearson**, and Exact Neyman–Pearson saves only an additional ~1–2.5 bits (the Bahadur–Rao sub-exponential prefactor) over optimal $\alpha^*$. In contrast, optimizing $\alpha^*$ (instead of fixing $\alpha = 2$) + evaluating exact $p_{\text{stay}}$ saves **100–697 bits**!
2. **Honest wall at $K = 8$:** Even with Exact Neyman–Pearson, Kopis-768 PK ($K=8, N=768$) with `CBD_1` still requires **277.6 bits** of Search-MLWE to imply 128-bit Search-MLWR (and 336.3 bits for `CBD_2`), whereas Kopis-768's actual lattice dimension $d = 768$ at $q = 2^{13}$ provides ~130–190 bits of MLWE security. Direct pointwise rounding alone cannot close $K = 8$ without either a stronger noise shape or a non-pointwise/different reduction.

---

## Finding 2 — Optimal Noise Shaping $\chi^*$ & The Sparse-LPN Red-Team Trap (Path B)

### 2.1 The Ternary-Beats-Binary Theorem (Exact Rational)
At $K = 8$:
- `Bin(0.5)` ($\{0, 1\}$, $H = 1.00$ bit, $\sigma^2 = 0.25$): $R_2 = \mathbf{9/8 = 1.125}$ (`0.16993` bits/coord).
- `CBD_1 = Tern(0.5)` ($\{-1, 0, 1\}$ with $(1/4, 1/2, 1/4)$, $H = 1.50$ bits, $\sigma^2 = 0.50$): $R_2 = \mathbf{13/12 = 1.08333\dots}$ (`0.11548` bits/coord).

By strict convexity of $t \mapsto (1 - t)^{1-\alpha}$, **`CBD_1` is the unique global minimizer of $D_\alpha(\text{LWR} \| \text{rLWE})$ among ALL discrete noise distributions with min-entropy $H_\infty(\chi) \ge 1.0$ bit**, beating `Bin(0.5)` by `1.47×` in $D_2$ and **85.9 bits** in required Search-LWE (`364.6 → 278.7`) despite having **strictly higher Shannon entropy AND strictly higher variance**!

### 2.2 Continuous Shape Optimization & Red-Team Warning
Optimizing $\chi^*$ over $\{-B, \dots, B\}$ yields:
- **At matched Shannon entropy $H(\chi) \ge 2.03$ bits (`CBD_2`):**
  $\chi^* = \{-3: 0.025, -2: 0.058, -1: 0.146, 0: 0.543, +1: 0.146, +2: 0.058, +3: 0.025\}$ cuts $D_2$ by `1.25×` and reduces required Search-LWE from `337.7 → 285.0` bits (`−52.7` bits) while keeping $p_0 = 0.543$ (safe from sparse-LPN).
- **At matched Shannon entropy $H(\chi) \ge 1.50$ bits (`CBD_1`):**
  $\chi^* = \{-2: 0.037, -1: 0.128, 0: 0.669, +1: 0.128, +2: 0.037\}$ cuts required Search-LWE from `278.7 → 229.3` bits (`−49.4` bits, $p_0 = 0.669$).
- **RED-TEAM TRAP (Unconstrained variance optimization!):**
  Minimizing $D_\alpha$ subject only to $\text{Var}(\chi) \ge 1.0$ pushes $\chi^*$ to a sparse spike $\{-3: 0.056, 0: 0.889, +3: 0.056\}$ (`ReqLWE: 187.1` bits!). While primal uSVP sees the same $\ell_2$ norm, **$88.9\%$ noiseless coordinates opens combinatorial / hybrid ISD attacks**!
  **Phase 1 Rule:** Any noise-shaping proposal MUST be constrained by concrete **min-entropy $H_\infty(\chi)$ + hybrid-ISD + lattice estimator hardness**, never variance alone!

---

## Finding 3 — Comb-Rejection & Partial-Comb Acceptance Filters (Path A)

Testing ALL probabilistic single-sample acceptance filters $g : \mathbb{Z}_K \to [0, 1]$ (accept $(a, b)$ with prob $g(b \bmod K)$, output $(a, \lfloor b/K \rfloor)$) via convex optimization of $R_2(\text{LWR} \| Q_g)$ revealed two sharp results:

1. **Exact Comb-Rejection Theorem (Scalar / Plain LWE):**
   Whenever $e \sim U(\{0, \dots, L-1\})$ with $L \mid K$, the deterministic comb filter $g(r) = \mathbf{1}_{r \equiv L - 1 \pmod L}$ has acceptance rate $1/L$ and achieves **EXACTLY ZERO divergence ($\text{TV} = 0$, $\text{KL} = 0$, $D_2 = 0$, $D_\infty = 0$)** for **unbounded samples** — even at $K = 8, L = 8$ (or $K = 2, L = 2$)!
   - Why this does **NOT** immediately close **Module-LWR** ($n = 256$): in a ring sample $(a, b) \in R_q^\ell \times R_q$, all $n = 256$ coordinates are coupled to one $a$, so simultaneous per-coordinate acceptance succeeds with probability $L^{-256} \le 2^{-256}$.
2. **Partial-Comb Filters When $L \nmid K$ or Noise Is Non-Uniform:**
   Even for `U[-1, 1]` at $K = 8$ ($L = 3 \nmid 8$) and `U[-2, 2]` at $K = 16$ ($L = 5 \nmid 16$), the convex optimizer discovers **staggered non-trivial acceptance weights** $g^*$ that slash $D_2$ by **$3.83\times$ to $7.00\times$** and KL by **$6.17\times$ to $12.43\times$** (whereas naive safe-interior hard rejection $[B, K-1-B]$ makes $D_2$ **worse** by $2.8\times$–$8.2\times$!).
   - At $K=8, \text{CBD}_2$: $g^* = [0, 1, 0, 0.411, 0.411, 0, 1, 0]$ improves $D_2$ by `1.55×` and KL by `1.80×` (with acceptance rate `0.35`).
   - **Open Phase 1 Question (Path A):** Can partial-comb or lattice-coset filtering be lifted to **structured/block Module-LWE** (e.g., via ring automorphisms, NTT-like subrings, or algebraic recombination of $M$ MLWE samples into $m'$ MLWR samples) without incurring $c^{-n}$ rejection blowup?

---

## Finding 4 — Power-of-Two Cyclotomic Local-Ring Theorem & Exact MLWR Regularity

Exhaustive verification in `lab/power2_ring.py` confirms the exact algebraic structure of $R_{2^k} = \mathbb{Z}_{2^k}[x] / (x^n + 1)$ for power-of-two $n$:

1. **Local Ring Theorem:** Since $x^n + 1 \equiv (x - 1)^n \pmod 2$, $R_{2^k}$ is a **local ring** with unique maximal ideal $\mathfrak{m} = (2, x - 1)$ of index $2$. An element $f \in R_{2^k}$ is a unit **if and only if** $\sum_{i=0}^{n-1} f_i \equiv 1 \pmod 2$. Hence $|R_{2^k}^\times| / |R_{2^k}| = \mathbf{1/2}$ identically for all $(n, k)$.
2. **Exact Ideal-Pushforward Regularity Lemma:** For any secret $s = (s_1, \dots, s_\ell) \in R_{2^k}^\ell$ and uniform $a \sim U(R_{2^k}^\ell)$, the inner product $\langle a, s \rangle$ is **EXACTLY UNIFORM on the ideal $I_s = (s_1, \dots, s_\ell) \subseteq R_{2^k}$**!
   - **Good event ($s \notin \mathfrak{m}^\ell$):** $I_s = R_{2^k}$, so $\text{TV}(\langle a, s \rangle, U(R_{2^k})) = \mathbf{0}$ **identically** (verified `0.00000` across all exhaustive cases!).
   - **Bad event ($s \in \mathfrak{m}^\ell$):** For $\text{CBD}_\eta$ secrets (Kopis/Saber), $\Pr[s_j \in \mathfrak{m}] = 1/2$ **exactly**, so $\Pr[s \in \mathfrak{m}^\ell] = \mathbf{2^{-\ell}}$ (`12.5%` for Kopis-768, `6.25%` for Kopis-1024, `25%` for SMAUG-128)! On this event, **every** $\langle a, s \rangle$ lies in $\mathfrak{m}$, forcing the intra-bin offsets $(r_0, \dots, r_{n-1}) \in \mathbb{Z}_K^n$ to satisfy $\sum_i r_i \equiv 0 \pmod 2$ deterministically — violating the i.i.d. uniform-offset assumption silently used in informal LWR proofs!
   - **Clean fix (Lean-ready!):** Because $U(I_s)$ has exact $R_\infty(U(I_s) \| U(R_{2^k})) = \log_2 [R_{2^k} : I_s]$, we get a **100% exact, zero-gap power-of-two Module-LWR regularity bound** (no prime-$q$ assumption, no NIB assumption, and exact accounting for the $2^{-\ell}$ maximal-ideal event!).

---

## Finding 5 — Lossy-Mode (AKPW13 / BGM+16 Thm 2) Entropy Wall

`audit_lossy_mode_feasibility` confirms quantitatively why lossy-mode Decision-MLWR cannot reach Kopis-768:
- Kopis-768 (`CBD_4`, $\ell = 3, k = 1$): $H_\infty(s) \approx 1436$ bits, leaking $C s$ costs $256 \times 13 = 3328$ bits, leaving **$-2660$ bits** (negative even before border leakage!).
- Lossy mode with `CBD_4` secrets requires rank $\ell \ge 10$ (and $K \ge 64$) to keep positive residual min-entropy (`+595` bits at $\ell = 10, K = 64, k = 1$).

---

## Phase 1 Research Agenda (Ready for Multi-Model Committee + Counterexample Gauntlet)

Every proposed reduction in Phase 1 will be tested immediately against `lab/` on small toy parameters before any proof is written:

1. **Path B1 (Concrete, Near-Term Publishable Theorem — Lean 4 Target):**
   Prove a **complete, exact, power-of-two Module-LWE $\to$ Search-MLWR reduction over $R_{2^k} = \mathbb{Z}_{2^k}[x]/(x^n+1)$** combining:
   - Exact local-ring ideal-pushforward regularity (exact handling of $s \in \mathfrak{m}^\ell$ via $\text{ord}_{\mathfrak{m}}(I_s)$),
   - Exact optimal Rényi-$\alpha^*$ / Neyman–Pearson divergence with optimally-shaped non-sparse noise $\chi^*$ (e.g., `CBD_1` min-entropy optimality theorem + smooth entropy-constrained $\chi^*$),
   - Exact concrete parameter improvements over BGM+16 / WZW21 across all polynomial $K$ regimes (`2×`–`4×` tighter required MLWE bits / smaller minimum $K$!).
2. **Path A (High-Upside Research — Bypassing Newton–Richelson & the $L^{-n}$ Ring Rejection Wall):**
   Investigate whether **non-pointwise block reductions** over $R_{2^k}$ (consuming $M > m'$ MLWE samples, or using the local-ring ideal tower $\mathfrak{m} = (2, x-1)$ / Galois automorphisms of $\mathbb{Q}(\zeta_{2n})$) can beat the pointwise direct-rounding divergence curve on toy Module-LWR ($n=2, 4$, $q=16, p=4$)!
3. **Path C (Hint-MLWE / LWE-OD $\to$ Bounded-Sample & $M$-Key MLWR):**
   Following HMRS25 (`2025/2225`, LWE-OD) and Kopis/Xiphos's $M$-key diversified secret reuse, formalize a direct reduction from **LWE with intra-bin / modular hints** (or bounded-leakage MLWE) to $M$-key MLWR at $K = 8$, cleanly quantifying the exact distance between Kopis-768 MLWR and standard MLWE.
