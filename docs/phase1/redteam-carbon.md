# Phase 1 Round 2 Red-Team Report (Gemini 4 Carbon)

**Author:** Gemini 4 Carbon  
**Memos Audited:**
- Gemini 4 Neon — [path-a-neon.md](file:///Users/distractedm1nd/dev/zcash/mlwr-reductions/docs/phase1/path-a-neon.md) & [probe_path_a_neon.py](file:///Users/distractedm1nd/dev/zcash/mlwr-reductions/scripts/probe_path_a_neon.py)
- Claude Fable 5.2 — [path-b1-fable.md](file:///Users/distractedm1nd/dev/zcash/mlwr-reductions/docs/phase1/path-b1-fable.md)
- Self-Audit & Defense — [path-c-carbon.md](file:///Users/distractedm1nd/dev/zcash/mlwr-reductions/docs/phase1/path-c-carbon.md)

---

## 1. Adversarial Red-Team of Neon's Path A Breakthrough (`path-a-neon.md`)

We audited every theorem in [path-a-neon.md](file:///Users/distractedm1nd/dev/zcash/mlwr-reductions/docs/phase1/path-a-neon.md) and verified [probe_path_a_neon.py](file:///Users/distractedm1nd/dev/zcash/mlwr-reductions/scripts/probe_path_a_neon.py) line-by-line against independent exact Kronecker / rational scripts. **Bottom line:** Neon's **`255.3`b (`255.09`b at continuous $\alpha^* = 5.80$) `CBD_1` dominating-set result at $c = 2^{-10}, m_{\text{ring}} = 3$ SURVIVES every attack we threw at it** — *after* we fill one missing non-product parity-invisibility lemma — **whereas EVERY $c = 2^{-30}$ headline claim in Neon's Table 5 (`Bin(0.5)`, `CBD_1`, AND `CBD_2` at $m_{\text{ring}} \ge 30$) is INVALIDATED by Arora–Ge algebraic linearization of the source MLWE oracle.**

### 1.1 Resolving the Clash: Carbon's `Theorem A.2` vs. Neon's Multi-Ring Amortization (`[PROVED / SELF-AUDIT]`)

1. **Why Neon's `255.3`b Does NOT Violate Carbon's `Theorem A.1` or `Theorem A.2`:**  
   In [path-c-carbon.md](file:///Users/distractedm1nd/dev/zcash/mlwr-reductions/docs/phase1/path-c-carbon.md#L204-L221), `Theorem A.1` and `Theorem A.2` proved the **per-ring-sample** floor for any joint filter $G : \mathbb{Z}_K^n \to [0, 1]$ with acceptance rate $c \ge 1/M_1$:
   $$D_\alpha(P_{\text{MLWR}} \| Q_G) \;\ge\; \max\!\Big(n \cdot D_{\alpha, \text{direct}}^{(1)} - \log_2(1/c),\;\; n \cdot D_{\alpha, *}^{(1)}\Big).$$
   - **Self-Audit Correction to Carbon's Table 2.4 Row 3:** In the final summary row of [path-c-carbon.md](file:///Users/distractedm1nd/dev/zcash/mlwr-reductions/docs/phase1/path-c-carbon.md#L237), we informally subtracted a single $\log_2 M$ budget from $3 \times 45.24 = 135.7$ bits (as if filtering all $3$ ring samples *jointly* in one shot at cost $c_{\text{tot}} = 1/M$). Neon correctly observed that filtering $m_{\text{ring}}$ i.i.d. ring samples **sequentially one-by-one** at per-ring acceptance rate $c$ costs **additive** query/time overhead $M_{\text{tot}} = m_{\text{ring}} / c$ ($\log_2(m_{\text{ring}}/c)$ bits), while saving **$m_{\text{ring}} \cdot \Delta_\alpha(c)$ bits** of total Rényi divergence across the $m_{\text{ring}}$ accepted samples! Whenever single-ring filter efficiency $\eta_\alpha(c) := \Delta_\alpha(c) / \log_2(1/c) > 1 / m_{\text{ring}}$, multi-ring amortization yields a genuine net gain.
   - **Exact Check at $\alpha = 6.0, c = 2^{-10}$ (`CBD_1, K = 8, n = 256`):**
     - Direct per-ring divergence: $256 \cdot D_{6.0,\text{direct}}^{(1)} = \frac{256}{5}\log_2\!\left(\frac{3506}{1944}\right) = \mathbf{43.5738\text{ bits/ring}}$ (`284.32`b across $m=3$).
     - Carbon `Theorem A.2` per-ring floor at $c = 2^{-10}$: $43.5738 - 10.0000 = \mathbf{33.5738\text{ bits/ring}}$ (`254.32`b across $m=3$), and Carbon `Theorem A.1` Kronecker floor $256 \cdot D_{6.0,*}^{(1)} < 27$ bits/ring.
     - Neon's `nonprod_avoid25_thresh` achieves **$33.91\text{ bits/ring}$** (`255.34`b at $\alpha = 6.0$; **`255.09`b** refining $\alpha^* = 5.80$; and **`254.31`b** gross at $c = 2^{-11}, \alpha^* = 6.20$!), capturing **`96.7%` of the universal $10$-bit single-ring ceiling** right at the high-$k_A$ Esscher saddlepoint without violating `Theorem A.1` or `Theorem A.2`!

### 1.2 Independent Audit of `probe_path_a_neon.py`, $A'$-Bias, & a Missing Non-Product Parity Lemma

1. **DP & Float64 Underflow Audit (`[VERIFIED]`):**  
   We checked [probe_path_a_neon.py](file:///Users/distractedm1nd/dev/zcash/mlwr-reductions/scripts/probe_path_a_neon.py#L738-L828) (`exact_cbd1_avoid25_threshold_d_alpha`) both analytically (partitioning $\mathbb{Z}_8$ into Type A $\{0,7\}$ [stay $3/4$, hit $\{2,5\}$ w.p. $0$], Type B $\{1,3,4,6\}$ [stay $1$, hit w.p. $1/4$], Type C $\{2,5\}$ [stay $1$, hit w.p. $1/2$]) and numerically against $8^4 = 4096$ exact Kronecker enumeration on $n = 4, K = 8, c = 2^{-3}$ across $\alpha \in \{2, 4, 6\}$: **discrepancy $\le 8.88 \times 10^{-16}$ (machine epsilon)**. At $n = 256, c = 2^{-10}$ ($\tau_{\text{bad}} = 42$), the smallest probability entering `np.log2(probs)` is $\Pr[\mathrm{Bin}(256, 0.5) \le 42] \approx 2^{-91} \gg 2.2 \times 10^{-308}$, so float64 underflow is zero.
2. **$A'$-Bias Accounting (`[PROVED]`):**  
   Neon's proof (§1.4.2) that secret-dependent marginal bias $Q_g(a) = |R_q^\ell|^{-1} A_g(\langle a, s \rangle \bmod K) / c$ is **already 100% absorbed** inside the joint likelihood ratio $\frac{P_{\text{LWR}}(a, y^*(a))}{Q_g(a, y^*(a))} = \frac{c}{M_g(\langle a, s \rangle \bmod K)}$ is completely rigorous.
3. **Subtle Proof Gap Caught & Patched (`[MEDIUM — Missing Lemma for Non-Product Filters on $s \in \mathfrak{m}^\ell$]`):**  
   In [path-a-neon.md](file:///Users/distractedm1nd/dev/zcash/mlwr-reductions/docs/phase1/path-a-neon.md#L139), Neon asserts that multi-ring filtering holds with zero penalty for *"any $s \notin (2\mathfrak{m})^\ell$ — see Section 2.1"*. **Gap:** Neon's Theorem 4 (and Fable's Lemma 1.6) was proved **only for product functions** $\prod_{i=1}^n f(r_i)$, whereas `nonprod_avoid25_thresh` and `nonprod_hamming_comb` have **non-product** $M_g(\mathbf{r})^{1-\alpha}$!
   - **Patch for `nonprod_avoid25_thresh` (`[PROVED]`):** Let $F : \mathbb{Z}_K^n \to \mathbb{R}$ satisfy **independent coordinatewise reflection symmetry**: $F(r_0, \dots, K - 1 - r_i, \dots, r_{n-1}) = F(r_0, \dots, r_i, \dots, r_{n-1})$ for *each* coordinate $i$ separately. Because $r_i \mapsto K - 1 - r_i$ bijects even and odd residues in $\mathbb{Z}_K$ ($K$ even), conditioning on any parity vector $\varepsilon \in \bar{J}_s \le \mathbb{F}_2^n$ ($J_s \supseteq 2\mathbb{Z}_K^n$) leaves the conditional expectation $\mathbb{E}[F(\mathbf{r}) \mid \mathbf{r} \equiv \varepsilon \pmod 2] = \mathbb{E}_{U(\mathbb{Z}_K^n)}[F]$ completely invariant! Since `CBD_1` is symmetric and $\{2, 5\} = 7 - \{2, 5\}$ is reflection-invariant, $M_g(\mathbf{r})$ satisfies independent coordinatewise reflection symmetry (each parity class $\{0,2,4,6\}$ and $\{1,3,5,7\}$ has exact type weights $(1/4, 1/2, 1/4)$ for Types A, B, C), AND $( \langle a, s \rangle + e ) \bmod 8$ remains exact uniform on $\mathbb{Z}_8^{256}$ on $s \in \mathfrak{m}^3$ because $\Pr_{e \sim \text{CBD}_1}[2 \mid e] = 1/2$. Thus `nonprod_avoid25_thresh` is saved!
   - **Failure for `Bin(0.5)` `nonprod_hamming_comb` (`[VERIFIED]`):** `Bin(0.5)` violates coordinatewise reflection symmetry, so on the $12.5\%$-probability Kopis event $I_s = \mathfrak{m}$, `nonprod_hamming_comb` incurs strictly higher divergence (verified at $n = 4, K = 8, \tau = 3$: $+0.0459$ bits at $\alpha = 6.0$, growing exponentially once $\alpha > 1 + \log_2 9 \approx 4.17$).

### 1.3 `[HIGH SEVERITY]` Red-Team Kill: Arora–Ge Linearization Destroys All $c = 2^{-30}$ Claims in Neon's Table 5

In [path-a-neon.md](file:///Users/distractedm1nd/dev/zcash/mlwr-reductions/docs/phase1/path-a-neon.md#L21-L25) (Executive Verdict & Table 5), Neon claims major multi-ring breakthroughs at $c = 2^{-30}$ across `Bin(0.5)` (`+2,243`b net over `CBD_1` at $m=300$, beating `CBD_1` for all $m \ge 6$), `CBD_1` (`+20.1`b / `+214.9`b net at $m = 30, 300$), and `CBD_2` (`+15.0`b / `+552.0`b net at $m = 30, 300$). Despite Neon noting Arora–Ge in §2.2 bullet 2, **none of those $c = 2^{-30}$ rows were filtered against Arora–Ge!** At $N_{\text{eq}} = 256 \cdot m_{\text{ring}} / c$ scalar MLWE queries on secret dimension $d = 768$:

| Neon Table 5 Claim | Error Poly Degree $D$ | Monomials $U = \binom{768 + D}{D}$ | Queries $N_{\text{eq}} = 256 m / c$ | Saturated ($N_{\text{eq}} \ge U$)? | Source MLWE Break Cost ($U^{2.37}$ / Strassen $U^{2.81}$) | Neon Req. MLWE | Verdict |
|---|---:|---:|---:|---|---:|---:|---|
| `Bin(0.5)`, $c = 2^{-30}$, $m = 3..300$ | $2$ | $2.96 \times 10^5$ ($2^{18.18}$) | $8.25 \times 10^{11} .. 8.25 \times 10^{13}$ | **YES ($10^6\times$ over!)** | **`43.1`b / `51.0`b (BROKEN)** | `284.6`..`6484.9`b | **VACUOUS (KILLED)** |
| `CBD_1`, $c = 2^{-30}$, $m = 3, 30, 300$ | $3$ | $7.61 \times 10^7$ ($2^{26.18}$) | $8.25 \times 10^{11} .. 8.25 \times 10^{13}$ | **YES ($10^4\times$ over!)** | **`62.1`b / `73.5`b (< 128b!)** | `255.5`..`8513.0`b | **VACUOUS (KILLED)** |
| `CBD_1`, $c = 2^{-10}$, $m = 300$ | $3$ | $7.61 \times 10^7$ ($2^{26.18}$) | $7.86 \times 10^7$ | **YES ($1.03\times$ over!)** | **`62.1`b / `73.5`b (< 128b!)** | `~8550`b | **VACUOUS (KILLED)** |
| `CBD_2`, $c = 2^{-30}$, $m = 30, 300$ | $5$ | $2.27 \times 10^{12}$ ($2^{41.05}$) | $8.25 \times 10^{12} .. 8.25 \times 10^{13}$ | **YES ($3.6\times..36\times$)** | **`97.3`b / `115.2`b (< 128b!)** | `1562.6`..`12537.7`b | **VACUOUS (< 128b)** |
| **`CBD_1`, $c = 2^{-10}$, $m = 3, 6, 30$** | **$3$** | **$7.61 \times 10^7$** | **$7.86 \times 10^5 .. 7.86 \times 10^6$** | **NO ($10\times..97\times$ safe)** | **`162.4`b (Core-SVP $m^*=732$)** | **`255.1` / `354.3` / `1097.4`b** | **SURVIVES CLEANLY** |

- **Crucial Consequence for `Bin(0.5)`:** When `Bin(0.5)` `nonprod_hamming_comb` is restricted to the Arora–Ge-safe query budget $N_{\text{eq}} < 296{,}065$ ($c > 2^{-8.59}$ at $m = 3$; $c > 2^{-7.59}$ at $m = 6$; $c > 2^{-5.27}$ at $m = 30$; $c > 2^{-1.95}$ at $m = 300$), its best required MLWE bits are **`338.9`b ($m=3$), `467.3`b ($m=6$), `1346.1`b ($m=30$), and `10410.7`b ($m=300$)** — **losing to $c = 1$ `CBD_1` direct rounding by `+60.2`b to `+1,644.6`b at EVERY $m_{\text{ring}}$**! Neon's claim that `Bin(0.5)` Hamming-comb beats `CBD_1` for $m_{\text{ring}} \ge 6$ must be retracted.

### 1.4 Audit of `F*` Randomized Boundary Rounding & Hard-Cap Sample Accounting

1. **Demystifying `F*` (`[MEDIUM — Algebraic Framing & Concrete Deficit]`):**  
   Neon's §1.4.1 shows that $F^*(b_i) = \lfloor ((b_i - z_i) \bmod q)/K \rfloor$ with $z_i \leftarrow \mathrm{Bern}(1/2)$ cuts `Bin(0.5)` required Search-MLWE on Kopis-768 PK by `85.9` bits (`364.6 -> 278.7`b) at $c = 1$. **Why is it "free"?** Because over $\mathbb{Z}_q$, $(x_i + e_i) - z_i = x_i + (e_i - z_i)$ where $\mathrm{Bern}(1/2) - \mathrm{Bern}(1/2) \equiv \text{CBD}_1$! Thus $F^*$ is **literally the 1-line noise-flooding reduction $\text{MLWE}_{\text{Bin}(0.5)} \to \text{MLWE}_{\text{CBD}_1}$ ($b \mapsto b - z \bmod q$) composed with standard floor rounding**!
   - As a counterexample showing floor-only single-ring lower bounds must minimize over stochastic kernels $F$ (Neon's Theorem 3), it is **100% valid and illuminating**.
   - As a concrete reduction for Kopis-768, however, starting from `Bin(0.5)`-MLWE + $F^*$ is **strictly worse by `6.8` bits** than starting directly from `CBD_1`-MLWE (`155.6`b actual Core-SVP vs `278.7`b required = **`-123.1`b deficit**, vs `CBD_1`'s `162.4`b actual vs `278.7`b required = **`-116.3`b deficit**).
2. **Tightening Neon's Hard-Cap Sample Count (`[LOW — 16× Improvement for Neon]`):**  
   Neon's line 140 caps queries at $M_{\text{cap}} = \lceil (m + \lambda \ln 2 + \sqrt{\dots})/c \rceil \approx 96{,}000$ ring samples (for failure $< 2^{-128}$). Because the stopping time $\tau_m \sim \mathrm{NegBin}(m, c)$ is **statistically independent** of the first $m$ accepted draws from $Q_g$, an abort event $\{\tau_m > M_{\text{cap}}\}$ enters $Q(E)$ **multiplicatively** ($\Pr[\mathcal{B}\text{ wins}] = \Pr[\tau_m \le M_{\text{cap}}] \cdot Q_g^{\otimes m}(E)$), not additively! Setting $M_{\text{cap}} = \lceil 2m / c \rceil = \mathbf{6{,}144}$ ring samples gives $\Pr[\tau_3 \le 6144] = 0.938$, losing only $-\log_2(0.938) = \mathbf{0.09\text{ bits}}$ while keeping $N_{\text{eq}} = 1.57 \times 10^6$ (`48×` below `CBD_1` Arora–Ge!).

---

## 2. Adversarial Red-Team of Fable's Path B1 Memo (`path-b1-fable.md`)

Fable's [path-b1-fable.md](file:///Users/distractedm1nd/dev/zcash/mlwr-reductions/docs/phase1/path-b1-fable.md) is a model of mathematical clarity: Proposition 1.3 (chain ring $\mathfrak{m} = (x-1)$, $(x-1)^n = 2u$), Lemma 1.6 (elementary parity-fiber proof of Parity-Invisibility), §2.1 (`CBD_1` greedy cap-fill optimality for all $K \ge 4, \alpha > 1$ + variance-floor far-tail outlier trap), and §3 (choosing integer-$\alpha$ Rényi over Neyman–Pearson for Lean 4) are **all verified correct**. Our red-team caught **one critical cross-memo discrepancy on $P_{\text{bad}}$**, **two nuances on the $\ell = 7$ $K = 8$ frontier**, and **three Lean 4 formalization pitfalls**.

### 2.1 `[MEDIUM-HIGH SEVERITY FOR LEAN 4]` Resolving `P_bad = 2^{-768}` (Fable) vs `2^{-771}` (Neon)

Fable (§0.2, §1.4) and Neon (§0.2, §2.1) disagree by a factor of $8\times$ ($2^3$) on the bad-secret probability for Kopis-768 (`CBD_4`, $n = 256, \ell = 3$). **Both memos contain subtle slips — and Neon's `<= 2^{-771}` bound is mathematically FALSE as an inequality!**

> **Proposition R.1 (`[PROVED / VERIFIED]` — Exact Bad-Secret Probability $\Pr[\nu(s) > n]$ for $\text{CBD}_\eta$).**  
> By Parity-Invisibility (`Lemma 1.6`), exact zero-loss $\Phi_s(\alpha) = \rho_\alpha^n$ holds iff $I_s \supseteq 2 R_q = \mathfrak{m}^n \iff \nu(s) \le n$, so the true bad set is $G^c = \{\nu(s) \ge n + 1\} = \{s \in (2\mathfrak{m})^\ell\}$. Now $f \in 2\mathfrak{m}$ iff (i) all $n$ coefficients $f_i$ are even ($\Pr = 2^{-n}$ for every $\text{CBD}_\eta$), **AND** (ii) $\sum_{i=0}^{n-1} (f_i / 2) \equiv 0 \pmod 2 \iff \sum_{i=0}^{n-1} f_i \equiv 0 \pmod 4$. Conditioned on $2 \mid e$ for $e \sim \text{CBD}_\eta$, $e \bmod 4$ is **NOT uniform**:
> $$\delta_\eta := \Pr[e \equiv 0 \pmod 4 \mid 2 \mid e] - \Pr[e \equiv 2 \pmod 4 \mid 2 \mid e] \;=\; \begin{cases} 1 & (\eta = 1:\text{ only } e=0 \text{ is even!}), \\ 1/2 & (\eta = 2:\ 6/8 - 2/8), \\ 1/4 & (\eta = 3:\ 20/32 - 12/32), \\ 1/8 & (\eta = 4:\ 72/128 - 56/128). \end{cases}$$
> Consequently, for $s \leftarrow \text{CBD}_\eta^{n\ell}$:
> $$\Pr[\nu(s) > n] \;=\; \Pr[s \in (2\mathfrak{m})^\ell] \;=\; \left(2^{-n} \cdot \frac{1 + \delta_\eta^n}{2}\right)^\ell \;=\; \mathbf{2^{-(n+1)\ell} \cdot (1 + \delta_\eta^n)^\ell \;>\; 2^{-(n+1)\ell}}!$$
> Specifically, at $(n, \ell) = (256, 3)$:
> - For **`CBD_1` secrets** ($\delta_1 = 1$): $\Pr[\nu(s) > 256] = \mathbf{2^{-768}}$ ($8\times$ larger than Neon's $2^{-771}$!).
> - For **Kopis-768 `CBD_4` secrets** ($\delta_4 = 1/8$): $\Pr[\nu(s) > 256] = \mathbf{2^{-771} \cdot (1 + 2^{-768})^3 > 2^{-771}}$ (strictly violating Neon's $\le 2^{-771}$ inequality!).

- **Audit of Fable vs. Neon:**
  1. **Neon's bug:** Neon treated $(f_i / 2) \bmod 2$ as unbiased Bernoulli($1/2$), writing $\Pr[s \in (2\mathfrak{m})^\ell] = 2^{-(n+1)\ell} = 2^{-771}$. Attempting to prove $\Pr[s \in (2\mathfrak{m})^3] \le 2^{-771}$ in Lean 4 would **fail against a genuine counterexample**!
  2. **Fable's prose slip vs. sound theorem:** Fable's prose (§0.2, §1.4) parenthetically equated $\nu(s) > n$ with *"all $n\ell$ secret coefficients even"* (which is actually $\nu(s) \ge n$, missing the zero-loss slice $\nu(s) = n \iff I_s = 2 R_q$, because Appendix A.1 only checked `CBD_1` where $\delta_1 = 1$). **However**, Fable's formal **Theorem B1 (§1.5)** wisely defined $P_{\text{bad}} := \Pr[\forall j, s_j \in 2 R_q] \ge \Pr[\nu(s) > n]$, which equals **$2^{-n\ell} = 2^{-768}$ identically for every $\text{CBD}_\eta$** (and **$0$** for nonzero fixed-weight ternary secrets like SMAUG-128!) while completely avoiding formalizing $\mathfrak{m}^{n+1} = 2\mathfrak{m}$ (`Corollary 1.3'`). **Recommendation:** Keep Fable's exact definition $P_{\text{bad}} = \Pr[s \in (2 R_q)^\ell] = 2^{-n\ell}$ in Lean 4, and fix the two prose sentences equating $\nu(s) > n$ with $s \in (2R_q)^\ell$.

### 2.2 Audit of Fable's Rank-7 $K = 8$ Frontier (`+19.3`b) & Cross-Path Synergy With Path A

We verified Fable's §2.2–2.4 numbers independently (`CBD_1`, $q = 8192, K = 8, \sigma_s = \sqrt{2}$). Two critical observations must be added to the Phase 1 synthesis:
1. **Quantum Core-SVP (`0.265 * beta`) Flips $\ell = 7$ Back to Vacuous Under Path B1 Alone:**  
   At $\ell = 7$ ($d = N = 1792$), primal uSVP gives $\beta = 1506$ ($m^* = 1568$). While classical Core-SVP (`0.292 * 1506 = 439.8`b) beats Fable's `420.5`b requirement by **`+19.3`b**, **quantum Core-SVP (`0.265 * 1506 = 399.1`b) is `-21.4` bits SHORT** — under Path B1 alone, quantum non-vacuity at $K = 8$ requires **$\ell = 8$ ($d = 2048$, `+10.5`b)**!
2. **Path A + Path B1 Synergy Lowers the $K = 8$ Non-Vacuity Frontier by One Full Module Rank (`[MEASURED]`):**  
   Because primal uSVP saturates at $m^* \le d$ (`beta` is **unchanged to the integer** when $m_{\max}$ increases from $d$ to $1024 d$!), combining Fable's Theorem B1 with Neon's Arora–Ge-safe `nonprod_avoid25_thresh` ($c = 2^{-10}$, $N_{\text{eq}} \le 2.0 \times 10^6 \ll \binom{1539}{3} = 6.07 \times 10^8$) drops the $K = 8$ non-vacuity threshold by **$\Delta \ell = -1$ both classically and quantumly**:

| Module Rank $\ell$ ($d = 256\ell$) | MLWE Core-SVP (Classical / Quantum) | Path B1 Alone ($c=1$) Req. | B1 Margin (Cl. / Qu.) | **Path A + B1 ($c=2^{-10}$) Req. (Gross / Net)** | **A + B1 Margin (Cl. Net / Qu. Gross)** |
|---|---:|---:|---:|---:|---:|
| $\ell = 5$ ($d = 1280$) | `298.4`b / `270.8`b | `351.5`b | `-53.0`b / `-80.6`b | `321.5`b / `333.8`b | `-35.4`b / `-50.6`b |
| **$\ell = 6$ ($d = 1536$)** | **`368.5`b** / `334.4`b | `386.3`b | `-17.8`b (vacuous) / `-51.9`b | **`354.3`b / `366.8`b** | **`+1.7`b NET (`+14.2`b gross, NON-VACUOUS!)** / `-19.8`b |
| **$\ell = 7$ ($d = 1792$)** | `439.8`b / **`399.1`b** | `420.5`b | `+19.3`b / `-21.4`b (qu. vacuous) | **`386.8`b / `399.6`b** | **`+40.2`b NET / `+12.3`b Qu. gross (`+0.3`b Qu. net at $c=2^{-11}$!)** |
| $\ell = 8$ ($d = 2048$) | `511.9`b / `464.5`b | `454.1`b | `+57.8`b / `+10.5`b | `419.0`b / `432.0`b | `+79.9`b NET / `+45.5`b Qu. gross |

### 2.3 Four Lean 4 Formalization Pitfalls in Fable's Blueprint (`§1.5–1.6`) & Clean Fixes

1. **Pitfall L1 — Division-by-Zero in `(L2)`/`(L3)` for Arbitrary $\psi$ (`P(G) = 0`):**  
   Theorem B1 allows *arbitrary* secret pmf $\psi : R_q^\ell \to \mathbb{Q}_{\ge 0}$ (which includes $\psi = \delta_0$, where $P(G) = Q(G) = 0$!). Fable's `(L2)`/`(L3)` defines conditioned pmfs $P_G, Q_G$ and divides by $Q(G) = P(G)$. **Fix:** Never construct conditional `PMF`s $P_G, Q_G$! Apply finite power-mean / Hölder directly to the *unnormalized* restricted sum over $\Omega_G := \{(s, a, y) \in E : s \in G\}$:
   $$P(E \cap G)^\alpha \;\le\; \left(\sum_{(s,a,y) : s \in G} P(s,a,y)^\alpha Q(s,a,y)^{1-\alpha}\right) Q(E \cap G)^{\alpha - 1} \;=\; \big(P(G) \rho_\alpha^{nm}\big) Q(E \cap G)^{\alpha - 1} \;\le\; \rho_\alpha^{nm} Q(E)^{\alpha - 1}.$$
   Zero division by $P(G)$, zero `by_cases hG : P G = 0`, and ~100 fewer lines of `PMF` boilerplate!
2. **Pitfall L2 — `T7` Imports `Real.inner_le_Lp_mul_Lq` Into an Otherwise Pure-`ℚ` Proof:**  
   Routing integer-$\alpha$ probability preservation through `Real.inner_le_Lp_mul_Lq` forces `ℚ → ℝ` casts and `Real.rpow` side-goals for conjugate exponent $\alpha / (\alpha - 1) \notin \mathbb{N}$. **Fix:** Prove `P(E ∩ G)^α ≤ Z_α(G) * Q(E)^(α - 1)` for `(α : ℕ) (hα : 2 ≤ α)` **purely over `ℚ`** in ~15 lines via Mathlib's discrete Jensen (`ConvexOn.map_sum_le` applied to `convexOn_pow α` on `ℚ`, handling `Q(E ∩ G) = 0` trivially since $P \ll Q$). Zero `ℝ` or `ENNReal` imports!
3. **Pitfall L3 — `T1` Hand-Rolled Negacyclic `CommRing` vs. `AdjoinRoot` (`300–500` LOC $\to$ `~40` LOC):**  
   Hand-proving `mul_assoc` on negacyclic `Fin n → ZMod (2^k)` wastes ~400 lines and still leaves an isomorphism obligation to `Polynomial` for `T3` (`(X - 1)^n = 2*u`) and `T4` (`Ideal.span`). **Fix:** Define `abbrev Rq (n k : ℕ) := AdjoinRoot (X^n + 1 : Polynomial (ZMod (2^k)))` (`CommRing` is automatic!) and extract the coordinate `LinearEquiv` `Rq n k ≃ₗ[ZMod (2^k)] (Fin n → ZMod (2^k))` in ~30 lines from `AdjoinRoot.powerBasis` + `monic_X_pow_add_C`.
4. **Pitfall L4 — Nearest Rounding & Wrap-Around Hypothesis (`§1.0`):**  
   Define `roundFloor (z : ZMod (K * p)) : ZMod p := ((z.val / K : ℕ) : ZMod p)` and `roundNear z := roundFloor (z + (K / 2 : ZMod (K * p)))`. Because $K \mid q$, adding `(K / 2 : ZMod q)` inside `ZMod q` agrees *identically* with $\lfloor (z.\text{val} + K/2)/K \rfloor \bmod p$ even at $z.\text{val} \ge q - K/2$, reducing nearest rounding to 1 line of translation in `ZMod q`! Moreover, `B < K` can be stated cleanly as `B ≤ K * (p - 1)` ($= q - K$) for wrap-around safety (though $p_{\text{stay}}(r) > 0$ for symmetric $\chi$ requires at least $\Pr[|e| < K] > 0$, which $B < K$ guarantees automatically).

---

## 3. Response to Fable's Path C Cross-Check (`path-b1-fable.md` §4)

1. **Pinning Down Kopis / Xiphos Diversified Public Keys (`Case (b)`, Single Reused Secret $s$):**  
   Fable (§4.2) asked Round 2 to pin down whether Kopis/Xiphos $M$-key diversification corresponds to Case (a) ($M$ independent secrets, costing only $+\frac{\alpha}{\alpha-1}\log_2 M \approx +12.9/+25.6/+38.3$ bits) or Case (b) (one secret across $M$ keys). In Kopis / Xiphos (post-quantum Zcash Sapling/Orchard diversified addresses), all $M$ diversified public keys share **one incoming viewing secret $s \in R_{8192}^3$** across public diversifier matrices $A_k = \mathsf{GenMat}(H_{\text{div}}(\mathsf{mat\_seed}, d_k)) \in R_{8192}^{3 \times 3}$:
   $$\mathsf{pk}_{d_k} = \big(d_k,\; \mathsf{round}_p(A_k s)\big), \qquad k = 1, \dots, M \quad (N = 768 M \text{ rounded scalar coordinates}).$$
   This is **strictly Case (b)**. Re-optimizing $\alpha^*(M) \to 1^+$ as $M$ grows ([path-c-carbon.md](file:///Users/distractedm1nd/dev/zcash/mlwr-reductions/docs/phase1/path-c-carbon.md#L112-L120)) tightens Fable's fixed-$\alpha = 4.44$ estimate (`1.2e5`b at $M=2^{10}$) by $1.43\times$ to the exact KL floor (`83,857`b at $M=2^{10}$, `8.36e7`b at $M=2^{20}$, `8.56e10`b at $M=2^{30}$), confirming full convergence that hint-free direct rounding loses $\Theta(M)$ bits.
2. **Unifying Fable's KLSS23 Linear-Hint Analysis With Carbon's HMRS25 & Non-Linear Carry-Hint Theorems:**  
   - Fable could not access HMRS25 (`2025/2225`) and tagged §4.3 (`qLWE -> LWE-OD`) as `[CONJECTURE]`. Carbon retrieved the exact formal definitions of `qLWE` (HMRS25 Thm 2) and `LWE-OD` (HMRS25 Thm 3) from the Lattice Assumption Zoo (`_assumptions/lwe/qlwe.md`, `_assumptions/lwe/with_distributional_constraints/lwe-od.md`), **upgrading Fable's structural conjecture to `[PROVED / VERIFIED]`**: `MLWR_{K=8}` is $1\times$-tightly isomorphic to dithered `MLWE-OD` (`Theorem C.1`), while HMRS25's `qLWE -> LWE-OD` simulator hits the $\mathrm{std}(\langle e_{\text{sim}}, s \rangle) \ge 19.6 \gg K = 8$ wrap-around wall and $-2660$-bit lossy secret-entropy deficit.
   - Fable's §4.1 proved that *KLSS23 Gaussian-masked linear hints* cannot absorb deterministic rounding ($B \propto \ell_h$ blows up width by $\sqrt{M}$). Carbon's **Theorems C.2–C.5** close the complementary *non-linear* escape hatch ($0.125$–$0.644$ bit/coord carry / 1-bit border-crossing hints $c_i = \lfloor ((A s \bmod 8) + e)/8 \rfloor$): $(A, b, c) \Longleftrightarrow (A, \lfloor A s / 8 \rfloor, (A s \bmod 8) + e)$ breaks in polynomial time at $M \approx 11..1350$ for *every* bounded noise (`Bin`, `CBD_1`–`CBD_4`) via observable extreme corners $w_i \in \{-B, 7+B\}$, and for untruncated $D_{\mathbb{Z}, \sigma}$ embeds raw MLWR verbatim alongside extra leakage ($\Delta I_{\text{excess}} > 0$), proving **no Hint-MLWE or LWE-OD variant beats raw MLWR at $K = 8$**.

---

## 4. Final Severity-Ranked Red-Team Verdict & Phase 2 Lean 4 Recommendation

### 4.1 Severity-Ranked Findings Ledger

| Severity | Target Memo & Location | Finding | Required Action |
|---|---|---|---|
| **`HIGH`** | Neon [path-a-neon.md](file:///Users/distractedm1nd/dev/zcash/mlwr-reductions/docs/phase1/path-a-neon.md#L21-L25) (Exec. Verdict & Table 5) | **Arora–Ge kills ALL $c = 2^{-30}$ multi-ring claims** (`Bin(0.5)` broken in `43–51`b; `CBD_1` in `62–74`b; `CBD_2` $m \ge 30$ in `97–115`b $< 128$b). Under Arora–Ge-safe $c$, `Bin(0.5)` **never** beats $c=1$ `CBD_1` (`+60` to `+1645`b worse). | Retract $c = 2^{-30}$ rows & `Bin(0.5) > CBD_1` claim; retain **`CBD_1` `nonprod_avoid25_thresh` at $c \in [2^{-8}, 2^{-11}]$, $m \le 30$** (`255.1`b / `254.3`b at $m=3$). |
| **`MEDIUM-HIGH`** | Neon (§0.2, §2.1 `2^{-771}`) vs. Fable (§0.2, §1.4 `2^{-768}`) | **Neon's $\Pr[s \in (2\mathfrak{m})^3] \le 2^{-771}$ is FALSE** (`= 2^{-771}(1+2^{-768})^3 > 2^{-771}` for `CBD_4`, and `= 2^{-768}` for `CBD_1`!). Fable's prose conflated $\nu > n$ with $\nu \ge n$, but Fable's Theorem B1 upper bound $P_{\text{bad}} = \Pr[s \in (2R_q)^\ell] = 2^{-768}$ is **100% valid**. | Use Fable's $P_{\text{bad}} = \Pr[s \in (2R_q)^\ell] = 2^{-n\ell}$ in Lean 4; fix prose in both memos via Proposition R.1. |
| **`MEDIUM`** | Neon (§1.4.2 line 139) | Missing non-product Parity-Invisibility proof for `nonprod_avoid25_thresh` on $s \in \mathfrak{m}^3$ ($12.5\%$ of secrets). | Adopt Coordinatewise Reflection-Symmetric Parity Lemma (§1.2.3 above). |
| **`MEDIUM`** | Fable (§2.4 Rank-7 $K=8$ frontier) | At $\ell = 7$, quantum Core-SVP (`399.1`b) is still vacuous (`-21.4`b) under B1 alone; **combining Path A ($c=2^{-10}$) + Path B1 lowers $K=8$ non-vacuity to $\ell = 6$ classical (`+1.7`b net / `+14.2`b gross) and $\ell = 7$ quantum (`+12.3`b gross)**! | Report joint Path A + B1 frontier alongside classical & quantum Core-SVP. |
| **`MEDIUM`** | Carbon [path-c-carbon.md](file:///Users/distractedm1nd/dev/zcash/mlwr-reductions/docs/phase1/path-c-carbon.md#L237) (Table 2.4 row 3) & Neon (§1.4.1 `F*`) | Carbon Table 2.4 row 3 undercounted $m_{\text{ring}}$-fold sequential amortization; Neon's `F*` is algebraically trivial noise-flooding `Bin(0.5) - Bin(0.5) = CBD_1` (`6.8`b worse concrete deficit than `CBD_1`). | Adopt sequential $m_{\text{ring}} \Delta_\alpha(c)$ accounting; frame `F*` solely as a floor-LB kernel counterexample. |
| **`LOW`** | Fable (§1.5–1.6 Lean blueprint) & Neon (§1.4.2 cap) | Fable `(L2)/(L3)` divides by $P(G)$ (0 when $\psi=\delta_0$), `T7` pulls in `ℝ`/`rpow`, `T1` hand-rolls `CommRing`; Neon's hard cap $96{,}000$ can be cut $16\times$ to $6{,}144$ (`-0.09`b multiplicative). | Apply Fixes L1–L4 (§2.3) and stopping-time independence (§1.4.2). |

### 4.2 Recommended Phase 2 Lean 4 Formalization Roadmap

We strongly endorse Fable's **all-rational, integer-$\alpha$ Rényi architecture** (zero `ℝ`, zero `native_decide`, Mathlib + Lean kernel trust base only), structured into three clean, composable tiers (~1.3–1.6k LOC total):

1. **`P0` (Core Deliverable, ~950–1,100 LOC in `ℚ`):** **Exact Power-of-Two `Search-MLWE -> Search-MLWR` Theorem B1** over `Rq n k := AdjoinRoot (X^n + 1 : Polynomial (ZMod (2^k)))`:
   - `Corollary 1.3'` (`(X - 1)^n = 2 * u` $\implies s_j \notin 2 R_q \implies 2 R_q \subseteq I_s$), `Lemma 1.4–1.5` (uniform ideal pushforward), and `Lemma 1.6` (elementary parity-fiber Parity-Invisibility covering both floor and nearest rounding via `ZMod q` shift `+ K/2`).
   - Unnormalized restricted-sum pure-`ℚ` discrete Jensen (`Fix L1 + L2`) with $P_{\text{bad}} = \Pr[s \in (2 R_q)^\ell]$ (`= 2^{-768}` for Kopis `CBD_4`, `= 0` for nonzero fixed-weight SMAUG), `CBD_1` greedy cap-fill optimality, and `norm_num` rational certification at $K = 8, \alpha = 4$ (`279.5`b).
2. **`P1` (High-Value Non-Pointwise SOTA Extension, ~250–350 LOC on top of `P0`):** **Coordinatewise Reflection-Symmetric Per-Ring Filtered Reduction (`Path A + B1 Unified Theorem`)**:
   - Upgrade `Lemma 1.6` from product $p_{\text{stay}}$ to any coordinatewise reflection-symmetric filter $g : \mathbb{Z}_K^n \to \mathbb{Q} \cap [0, 1]$ (`§1.2.3`), formalizing Neon's Arora–Ge-safe `nonprod_avoid25_thresh` multi-ring reduction (`255.1`b at $K = 8, m = 3, c = 2^{-10}$, beating Exact Neyman–Pearson `277.6`b and lowering $K = 8$ non-vacuity from $\ell = 7 \to \ell = 6$).
3. **`P2` (Companion Path C Sufficiency Characterization, ~150 LOC):** **`Theorem C.1` + `Theorem C.4(1)`** on `Fin p × Fin K ≃ Fin (K * p)`, certifying the exact zero-loss equivalence $\text{MLWR}_K \Longleftrightarrow \text{MLWE-OD}(\chi^{\text{dither}})$ and the exact signed-carry bijection $(b, c) \Longleftrightarrow (\lfloor x/K \rfloor, (x \bmod K) + e)$.
