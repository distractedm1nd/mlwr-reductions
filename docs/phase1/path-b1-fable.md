# Path B1 — Exact Power-of-Two Search-MLWE $\to$ Search-MLWR over $R_{2^k}$ (Round 1, Fable)

**Author:** Claude Fable 5.2 (committee member; LEAD on Path B1, independent cross-check on Path C)
**Inputs:** `docs/phase0-findings.md`, `docs/sota-baseline.md`, `lab/{divergences,power2_ring,optimize_noise,rounding}.py`, `results/phase0_audit.json`.
**New computations:** scratch scripts reproduced verbatim in Appendix A (they only *import* `lab/`; nothing in `lab/` or `tests/` was modified).

Every claim below is tagged **[PROVED]** (complete proof in this memo, exhaustively machine-checked on $n\in\{2,4\}$ where applicable), **[MEASURED]** (numerical output of the scripts in Appendix A, reproducible), or **[CONJECTURE / BARRIER]** (my judgement, not proved).

---

## 0. Executive summary

1. **[PROVED] $R_q=\mathbb{Z}_{2^k}[x]/(x^n+1)$ is a finite *chain ring*: its maximal ideal is *principal*, $\mathfrak m=(x-1)$, with $2\in(x-1)^n$ and $(x-1)^n = 2u$ for a unit $u$.** Every ideal is $(x-1)^v$, $0\le v\le nk$, of index $2^v$. Phase 0's description $\mathfrak m=(2,x-1)$ is correct but hides this: $2$ is redundant as a generator. Consequently the secret-dependent ideal is $I_s=(x-1)^{\nu(s)}$ with $\nu(s)=\min_j \nu(s_j)$. Exhaustively verified for $(n,q)\in\{(2,16),(2,32),(2,64),(4,16)\}$.

2. **[PROVED] Parity-Invisibility Lemma.** For *any* reflection-symmetric noise ($\chi(e)=\chi(-e)$), even $K$, and *any* fixed secret with $\nu(s)\le n$ (equivalently: some $s_j$ has an odd coefficient), the exact per-sample Rényi factor over $u\sim U(I_s)$ equals the i.i.d.-uniform-offset value **exactly**:
$$\mathbb{E}_{u\sim U(I_s)}\prod_{j<n} p_{\text{stay}}(u_j \bmod K)^{1-\alpha} \;=\; \Big(\tfrac1K\textstyle\sum_{r} p_{\text{stay}}(r)^{1-\alpha}\Big)^{n}.$$
So the $2^{-\ell}$ "bad" event $s\in\mathfrak m^\ell$ of Phase 0 costs **zero bits** — not $\log_2 8 = 3$ bits, not a $2^{t\cdot m_{\text{ring}}}$ blow-up. The only event that must be conditioned away is $\nu(s)>n$ (all $n\ell$ secret coefficients even), of probability exactly $2^{-n\ell}=2^{-768}$ for CBD secrets. Verified exactly (rational arithmetic) for $v=0,\dots,n$ and shown to *fail* for $v>n$ and for asymmetric noise (`Bin(0.5)`) already at $v=1$.

3. **[PROVED] Theorem B1 (Lean-ready, §1.5):** for every (even unbounded) adversary $\mathcal A$ and every integer $\alpha\ge2$,
$$\big(\max(0,\ \Pr[\mathcal A \text{ wins Search-MLWR}] - P_{\text{bad}})\big)^{\alpha} \;\le\; \rho_\alpha^{\,n m}\cdot \Pr[\mathcal B \text{ wins Search-MLWE}]^{\alpha-1},$$
with $\mathcal B$ = "round and run $\mathcal A$", $\rho_\alpha = \frac1K\sum_r p_{\text{stay}}(r)^{1-\alpha}\in\mathbb{Q}$ and $P_{\text{bad}}=\Pr_\psi[\forall j\,:\, s_j\in 2R]\le 2^{-n\ell}$. All quantities are rationals with integer exponents; no real analysis beyond finite Hölder. **[MEASURED]** Kopis-768 PK ($K=8$, `CBD_1`, $N=768$): $278.73$ bits required (identical to Phase 0's optimal-$\alpha^*$ number to two decimals — the $2^{-768}$ term is invisible); integer $\alpha=4$: $279.5$ bits.

4. **[MEASURED] The conditioning is not optional.** The *unconditioned* Rényi divergence is genuinely dominated by the $2^{-768}$-probability secrets $s\equiv 0 \pmod K$ for PK+CT ($N=1536$) at every useful $\alpha$, and for PK at $\alpha\gtrsim 5$. Any proof that averages $R_\alpha$ over all $s$ without conditioning silently loses hundreds of bits.

5. **[MEASURED] Non-vacuity: at $(n,\ell)=(256,3)$ there is NO bin width $K\in\{8,\dots,4096\}$ at which Theorem B1 (or any pointwise direct-rounding Rényi/NP bound) is non-vacuous against a core-SVP primal estimate of Search-MLWE at $q=1024K$ with the same noise.** Best deficit is $-22.8$ bits ($K=32$) and it is attained by the sparse trap $D_\mathbb{Z}(0.5)$ ($p_0=0.78$); under the Phase 0 rule $H_\infty(\chi)\ge 1$ the best deficit is $-43.6$ bits ($K=128$–$256$, `CBD_1`) and the margin **plateaus for $K\ge64$** — beyond that point it is a *dimension* problem, not a modulus-ratio problem (§2.3). **Rank frontier (§2.4):** $K_{\min}=16$ at $\ell=5$, marginal ($+0.4$–$+3.6$ bits) at $\ell=4$ for $K\in\{64,128\}$, and the first **$K=8$** non-vacuous rank is $\ell=7$ ($+19.3$ bits; $d=1792$, certifying 128 bits from a $\approx440$-bit MLWE instance). Noise shaping cannot change this: under $H_\infty\ge1$ the optimizer is `CBD_1` for every $K$, and any variance floor is met by a far-tail spike (a second sparse-type trap) that only worsens the margin.

6. **[DECISION] Formalize optimal Rényi with integer $\alpha$, not Neyman–Pearson.** NP buys $1.1$–$2.3$ bits over real $\alpha^*$; restricting to integer $\alpha$ costs $0.8$–$2.6$ bits; total $\le 4$ bits for $\sim 10\times$ less proof surface (no likelihood-ratio-test optimality, no $2^{-128}$-scale tail integration in the kernel, everything in $\mathbb{Q}$).

7. **[Path C cross-check]** Hint-MLWE (exact theorem recovered from the CRYPTO'23 slides) and LWE-OD cannot by themselves reach deterministic $K=8$ rounding: Hint-MLWE requires *Gaussian-masked linear* hints and shrinks the base MLWE width as $1/\sigma^2 = 2(1/\sigma_1^2 + B/\sigma_2^2)$ with $B=\ell_{\text{hints}}\cdot\max\|\gamma\|_1^2$ growing linearly in the number of hints; a rounded value is not such a hint. $M$-key penalty: **independent keys** cost $(\alpha/(\alpha-1))\log_2 M \approx 12.9/25.6/38.3$ bits for $M=2^{10}/2^{20}/2^{30}$ (exact numbers §4.2); **related keys handled by direct rounding** cost $M\cdot N\cdot D_\alpha$ ($>10^5$ bits at $M=2^{10}$), i.e. are hopeless without a simulatable-key structure. The LWE-OD paper text could not be retrieved (ePrint 403 / Springer 503 / no arXiv copy) — my statements about it are structural, flagged, and must be checked against the PDF in Round 2.

---

## 1. Path B1 (LEAD): theorem and proof blueprint

### 1.0 Setting and notation

* $n=2^r\ge 2$, $q=2^k$, $K=2^\kappa$ with $1\le\kappa<k$, $p=q/K=2^{k-\kappa}\ge 2$.
* $R_q=\mathbb{Z}_q[x]/(x^n+1)$, identified with coefficient vectors $\mathbb{Z}_q^n$ via $f\mapsto(f_0,\dots,f_{n-1})$ (a group isomorphism; multiplication is negacyclic). $R_K := R_q/KR_q \cong \mathbb{Z}_K[x]/(x^n+1)$; $\pi_K:R_q\to R_K$ coefficientwise reduction (a ring hom).
* Floor rounding $\lfloor x\rfloor_p = \lfloor x/K\rfloor \in\mathbb{Z}_p$ for $x\in\{0,\dots,q-1\}$; intra-bin offset $r(x)=x \bmod K$. (Kopis/Saber use nearest rounding $\lfloor (x+K/2)/K\rfloor$; this is floor rounding of $x+K/2$, a translation — handled by the coset form of Lemma 1.4. Nothing else changes.)
* Noise $\chi$: a pmf on $\{-B,\dots,B\}$ with $B<K$. $p_{\text{stay}}(r)=\Pr_{e\sim\chi}[0\le r+e<K]$ for $r\in\mathbb{Z}_K$. Because $p\ge 2$ and $B<K$, a wrap-around modulo $q$ always changes the bin, so $\Pr_e[\lfloor x+e\rfloor_p=\lfloor x\rfloor_p]=p_{\text{stay}}(r(x))$ exactly.
* Secret $s=(s_1,\dots,s_\ell)\sim\psi$ on $R_q^\ell$ (Kopis: coefficientwise `CBD_4`); $m=m_{\text{ring}}$ ring samples, $N=nm$ scalar rounded coordinates.
* Search-MLWR view: $(a_i,\ \lfloor \langle a_i,s\rangle\rfloor_p)_{i<m}$, $a_i\sim U(R_q^\ell)$. Rounded-MLWE view: $(a_i,\ \lfloor \langle a_i,s\rangle+e_i\rfloor_p)_{i<m}$ with $e_i\sim\chi^n$. Write $P$ and $Q$ for the joint laws of $(a, y, s)$.
* For a finite set $X$, $U(X)$ is uniform. For $\alpha>1$: $Z_\alpha(P\|Q)=\sum_x P(x)^\alpha Q(x)^{1-\alpha}$ (so $R_\alpha = Z_\alpha^{1/(\alpha-1)}$ and $D_\alpha=\log_2 R_\alpha$).

### 1.1 The algebra of $R_q$: a finite chain ring **[PROVED, exhaustively verified]**

**Lemma 1.1 (coefficient-sum character).** $\epsilon: R_q\to\mathbb{F}_2$, $\epsilon(f)=\sum_i f_i \bmod 2$, is a well-defined surjective ring homomorphism. *Proof.* $\epsilon$ is the composite $R_q\to\mathbb{F}_2[x]/(x^n+1)\xrightarrow{x\mapsto1}\mathbb{F}_2$; the second map is well defined because $1^n+1=0$ in $\mathbb{F}_2$. $\square$
(Phase 0's unit theorem is: $f\in R_q^\times\iff\epsilon(f)=1$.)

**Lemma 1.2 ($2\in(x-1)$ and $(x-1)^n=2u$).** In $R_q$: (a) $2=-(x-1)\,h(x)$ with $h=\sum_{i<n}x^i$, hence $2\in(x-1)$ and $\mathfrak m:=\ker\epsilon=(x-1)$ is *principal*. (b) $(x-1)^n = 2\,u$ where $u=\tfrac12\big((x-1)^n-x^n-1\big)\in\mathbb{Z}[x]$ reduced mod $(x^n+1)$, and $u$ is a unit because $u(1)=\tfrac12(0-2)=-1$ is odd. (c) $\epsilon(h)=n\bmod2=0$, so $h\in\mathfrak m$ and $2\in\mathfrak m^2$: $\dim_{\mathbb{F}_2}\mathfrak m/\mathfrak m^2=1$.
*Proof.* (a) $x^n-1=(x-1)h$ and $x^n\equiv-1$, so $-2=(x-1)h$. (b) All interior binomials $\binom{n}{i}$, $0<i<n$, are even for $n=2^r$, so $(x-1)^n-x^n-(-1)^n$ has even coefficients; reduce mod $x^n+1$. (c) immediate. $\square$

**Proposition 1.3 (chain ring).** $R_q$ is a local Artinian ring whose maximal ideal $\mathfrak m=(x-1)$ is principal and nilpotent with $\mathfrak m^{nk}=0$, $\mathfrak m^{nk-1}\neq0$. Hence every ideal of $R_q$ is $\mathfrak m^v=((x-1)^v)$ for a unique $0\le v\le nk$, $[R_q:\mathfrak m^v]=2^v$, and every $f\neq0$ factors as $f=(x-1)^{\nu(f)}w$ with $w$ a unit, where $\nu(f)=\max\{v: f\in\mathfrak m^v\}$. For $s\in R_q^\ell$: $I_s := (s_1,\dots,s_\ell)=\mathfrak m^{\nu(s)}$, $\nu(s):=\min_j\nu(s_j)$ ($\nu(0)=nk$).
*Proof.* Local with residue field $\mathbb{F}_2$ by Lemma 1.1 (non-units $=\ker\epsilon$, an ideal). By Lemma 1.2(b), $\mathfrak m^{n}=(2)$, so $\mathfrak m^{nk}=(2^k)=0$. Standard: in a local ring with principal nilpotent maximal ideal $(\pi)$, for $f\ne0$ let $v$ be maximal with $f\in(\pi^v)$ (exists since $\pi^{nk}=0$); write $f=\pi^v w$; if $w\in\mathfrak m$ then $f\in(\pi^{v+1})$, contradiction; so $w$ is a unit and $(f)=(\pi^v)$. Any ideal is the sum of its principal ideals, i.e. $(\pi^{\min v})$. Index: $(\pi^v)/(\pi^{v+1})\cong R_q/\mathfrak m=\mathbb{F}_2$ via $g\mapsto \pi^v g$ (surjective, kernel $\mathfrak m$) for $v<nk$, giving $|\mathfrak m^v|=2^{nk-v}$. $\square$

**Corollary 1.3′ (what the theorem actually needs).** If some $s_j\notin 2R_q$ (i.e. some coefficient of some $s_j$ is odd) then $I_s\supseteq 2R_q$. *Proof.* $2R_q=\mathfrak m^n$ and $\mathfrak m^{n+1}=2(x-1)R_q\subseteq 2R_q$. $s_j\notin 2R_q\Rightarrow s_j\notin\mathfrak m^{n+1}\Rightarrow \nu(s_j)\le n\Rightarrow I_s\supseteq (s_j)=\mathfrak m^{\nu(s_j)}\supseteq\mathfrak m^n$. $\square$

**Machine check [MEASURED, Appendix A.1].** For $(n,q)\in\{(2,2^4),(2,2^5),(2,2^6),(4,2^4)\}$: the sets $(x-1)^vR_q$ have sizes exactly $q^n/2^v$ for $v=0..nk$; $2\in(x-1)^n\setminus(x-1)^{n+1}$; $\{f:\epsilon(f)=0\}=(x-1)R_q$; and $(f)=(x-1)^{\nu(f)}R_q$ for all $f$ (all $f$ when $q^n\le1024$, 1500 random $f$ otherwise). Observed $\nu$-distribution of a single `CBD_1` coordinate-polynomial ($n=4$): $\Pr[\nu=v]=2^{-(v+1)}$ for $v<n$ and $\Pr[\nu=nk]=2^{-n}$ — for ternary secrets $\nu(s_j)>n\iff s_j=0$.

### 1.2 Regularity and the law of the intra-bin offsets **[PROVED]**

**Lemma 1.4 (ideal pushforward; Phase 0 Finding 4, restated).** Fix $s$. The map $\phi_s: R_q^\ell\to R_q$, $a\mapsto\langle a,s\rangle$, is a group homomorphism with image $I_s$; hence $\phi_s(U(R_q^\ell))=U(I_s)$, and for independent $a_1,\dots,a_m$ the values $\langle a_i,s\rangle$ are i.i.d. $U(I_s)$. $\square$

**Lemma 1.5 (offsets).** Let $J_s:=\pi_K(I_s)\subseteq R_K\cong\mathbb{Z}_K^n$ (an ideal of $R_K$, in particular a subgroup of $\mathbb{Z}_K^n$). Then $u\mapsto u\bmod K$ pushes $U(I_s)$ to $U(J_s)$, and with nearest rounding the offset vector is uniform on the coset $J_s+(K/2,\dots,K/2)$. Moreover $\nu(s)\le n\iff I_s\supseteq 2R_q\Rightarrow J_s\supseteq 2\mathbb{Z}_K^n$.
*Proof.* $\pi_K|_{I_s}$ is a surjective group hom onto $J_s$ with equal-size fibres. $\pi_K(2R_q)=2R_K=2\mathbb{Z}_K^n$. $\square$

### 1.3 The Parity-Invisibility Lemma **[PROVED, exhaustively verified]**

**Lemma 1.6 (parity invisibility).** Let $K$ be even, $J\le\mathbb{Z}_K^n$ a subgroup with $2\mathbb{Z}_K^n\subseteq J$, $c\in\mathbb{Z}_K^n$ arbitrary, and $f:\mathbb{Z}_K\to\mathbb{R}$ any function with the reflection symmetry $f(r)=f(K-1-r)$. Then
$$\mathbb{E}_{\,r\sim U(c+J)}\ \prod_{j<n} f(r_j)\;=\;\Big(\tfrac1K\sum_{t\in\mathbb{Z}_K}f(t)\Big)^{n}.$$
*Proof (elementary, Lean-friendly).* Because $J\supseteq 2\mathbb{Z}_K^n$, $J$ is the full preimage of $\bar J:=J\bmod 2\le\mathbb{F}_2^n$, and $c+J$ is the preimage of the coset $\bar c+\bar J$. Sampling $r\sim U(c+J)$ is therefore the same as: sample the parity pattern $\varepsilon\sim U(\bar c+\bar J)$, then independently for each $j$ sample $r_j$ uniformly among the $K/2$ residues of parity $\varepsilon_j$. Hence
$\mathbb{E}\prod_j f(r_j)=\mathbb{E}_\varepsilon\prod_j g(\varepsilon_j)$ with $g(\varepsilon):=\frac{2}{K}\sum_{t\equiv\varepsilon\ (2)}f(t)$.
The involution $t\mapsto K-1-t$ swaps the two parity classes ($K$ even) and preserves $f$, so $g(0)=g(1)=\frac1K\sum_t f(t)$. The product is then constant in $\varepsilon$. $\square$

*Fourier view (not needed for Lean, useful intuition):* $\mathbb{E}_{U(J)}F=\sum_{\xi\in J^\perp}\hat F(\xi)$; $J\supseteq2\mathbb{Z}_K^n$ forces $J^\perp\subseteq\{0,K/2\}^n$, and $\hat f(K/2)=\frac1K\sum_t(-1)^tf(t)=0$ by the reflection symmetry. Every non-trivial character of $J$ is killed.

**Application.** With $f=p_{\text{stay}}^{1-\alpha}$: $p_{\text{stay}}(K-1-r)=\Pr[-(K-1-r)\le e\le r]=\Pr[-r\le -e\le K-1-r]=p_{\text{stay}}(r)$ for symmetric $\chi$. So for every $s$ with $\nu(s)\le n$,
$$\Phi_s(\alpha):=\mathbb{E}_{u\sim U(I_s)}\prod_{j<n}p_{\text{stay}}(u_j\bmod K)^{1-\alpha}\;=\;\rho_\alpha^{\,n},\qquad \rho_\alpha:=\tfrac1K\sum_{r}p_{\text{stay}}(r)^{1-\alpha}.$$

**Machine check [MEASURED, Appendix A.1].** Exact rational evaluation of $\Phi(v)/\rho_\alpha^n$ for $u\sim U((x-1)^vR_q)$, $\alpha=3$:

| $(n,q,K)$ | noise | $v=0..n$ | $v=n+1$ | $v=n+2$ | $v\ge n\kappa$ (offsets $\equiv0$) |
|---|---|---|---|---|---|
| $(2,32,8)$ | `CBD_1` | **exactly 1** | 1.0265 | 1.3521 | 2.2153 |
| $(2,32,8)$ | `CBD_2` | **exactly 1** | 1.0347 | 1.4070 | 2.5950 |
| $(2,32,8)$ | `Bin(0.5)` (asymmetric) | $v=0$: 1; **$v=1$: 1.0744**; $v=2$: 0.5289 | 0.5289 | 0.5289 | 0.5289 |
| $(4,16,4)$ | `CBD_1` | **exactly 1** ($v=0,\dots,4$) | 1.0062 | 1.1630 | 2.6844 |
| $(4,16,4)$ | `CBD_2` | **exactly 1** ($v=0,\dots,4$) | 1.0082 | 1.1889 | 2.8612 |
| $(4,16,4)$ | `Bin(0.5)` | $v=1$: 1.0337, $v=2$: 1.4011, $v=3$: 2.1358, $v=4$: 0.1066 | 0.1066 | … | 0.1066 |

Three facts the table establishes: (i) the lemma's hypothesis $\nu\le n$ is exactly the boundary (equality holds for all $v\le n$ including $v=n$, fails at $v=n+1$); (ii) for asymmetric noise the $\mathfrak m$-adic parity constraint is *harmful* ($>1$) already at $v=1$ — the Phase 0 red flag was real for `Bin` noise and vanishes for symmetric noise; (iii) at $v\ge n\kappa$ (all offsets $0$) the per-coordinate factor is the worst case $p_{\text{stay}}(0)^{1-\alpha}/\rho_\alpha$.

### 1.4 CRITICAL CONDITIONING CHECK: Approach (i) vs Approach (ii) **[PROVED + MEASURED]**

Write $\lambda$ for the target ($128$). For fixed $s$ the $m$ samples are i.i.d. (Lemma 1.4), so
$$Z_\alpha(P\|Q)=\mathbb{E}_{s\sim\psi}\big[\Phi_s(\alpha)^{m}\big]\qquad(\text{exact identity}),$$
because $P(y\mid a,s)=\mathbf 1[y=y^*]$ and $Q(y^*\mid a,s)=\prod_{i,j}p_{\text{stay}}(r_{ij})$.

**Approach (i), naive version (condition on $s\notin\mathfrak m^\ell$):** gives $\Pr_P[E]\le 2^{-\ell}+(\dots)$. With $\ell=3$ the additive $1/8$ is fatal: no security statement below 3 bits survives. **Rejected.**

**Approach (ii), exact ideal tower:** by Proposition 1.3 the index is $2^t$ with $t=\nu(s)$, and the question "does $Z_\alpha$ over $U(I_s)$ blow up by $2^{t m}$?" has a sharp answer:
* $t\le n$: **no blow-up at all** — $\Phi_s=\rho_\alpha^n$ exactly (Lemma 1.6). The ideal does *not* remove any offset value; it only constrains the *parity pattern* of the offset vector, and $p_{\text{stay}}$ takes equal values on the two parity classes ($p_{\text{stay}}(0)=p_{\text{stay}}(K-1)$, interior values pair up likewise). The crude bound $U(I_s)\le 2^t\,U$ would give a $2^{tm}$ loss and is simply not tight.
* $t>n$: the offsets are constrained modulo $4$ or higher ($I_s\subseteq 2R_q$), which *is* visible: in the extreme $s\equiv0\pmod K$ every offset is $0$ and $\Phi_s=p_{\text{stay}}(0)^{(1-\alpha)n}$. Here nothing better than the per-coordinate $D_\infty$ bound $\Phi_s\le p_{\min}^{(1-\alpha)n}$, $p_{\min}=\min_r p_{\text{stay}}(r)$, is available *uniformly* in $s$ — and it is attained.

**Why the two regimes must be split (measured, Appendix A.2).** Taking logs of the two contributions to $Z_\alpha$ for `CBD_1`, $K=8$:

| $N$ | $\alpha$ | $\log_2(\rho_\alpha^{N})$ (good secrets) | $\log_2\big(2^{-n\ell}\,p_{\min}^{(1-\alpha)N}\big)$ (worst secrets) |
|---|---|---|---|
| 768 | 3.0 | 196.9 | $-130.5$ |
| 768 | 4.44 ($\alpha^*$) | 390.5 | 328.5 |
| 768 | 6.0 | 653.4 | **825.7 (dominates)** |
| 1536 | 3.0 | 393.7 | **507.0 (dominates)** |
| 1536 | 4.44 | 781.0 | **1425.0 (dominates)** |

For Kopis PK+CT the *unconditioned* $R_\alpha(P\|Q)$ is dominated at every $\alpha$ by secrets of probability $2^{-768}$ (and these secrets really have that divergence — it is a lower bound, not slack). So the correct structure is the **hybrid**: condition on
$$G:=\{\nu(s)\le n\}\supseteq\{\exists j: s_j\notin 2R_q\},\qquad \Pr[G^c]\le P_{\text{bad}}:=\Pr_\psi[\forall j:\ s_j\in 2R_q],$$
which for i.i.d. coefficient distributions with $\Pr[\text{even}]=\pi_e$ equals $\pi_e^{\,n\ell}$: **exactly $2^{-768}$** for Kopis `CBD_4` (the parity of $B(8,\tfrac12)$ is uniform), $2^{-768}$ for `CBD_1`, and **$0$** for fixed-Hamming-weight ternary secrets (SMAUG) since "all even" forces $s=0$. On $G$ the divergence is *exact* and *secret-independent*; off $G$ we pay only the additive $P_{\text{bad}}$. The $2^{-\ell}$ event is absorbed into $G$ at zero cost.

### 1.5 Main theorem (Lean-ready) and proof blueprint **[PROVED]**

**Theorem B1 (exact power-of-two Search-MLWE $\to$ Search-MLWR).**
*Data.* $r,k,\kappa,\ell,m\in\mathbb{N}$ with $r\ge1$, $1\le\kappa<k$; $n=2^r$, $q=2^k$, $K=2^\kappa$, $p=2^{k-\kappa}$. A noise pmf $\chi:\{-B..B\}\to\mathbb{Q}_{\ge0}$ with $B<K$, $\sum\chi=1$, **symmetric** $\chi(-e)=\chi(e)$. A secret pmf $\psi:R_q^\ell\to\mathbb{Q}_{\ge0}$. An integer $\alpha\ge2$. A (deterministic, w.l.o.g.) adversary $\mathcal A:\big(R_q^\ell\times\mathbb{Z}_p^n\big)^m\to R_q^\ell$.
*Definitions.* $p_{\text{stay}}(r)=\sum_e\chi(e)\mathbf 1[0\le r+e<K]$ (all values $>0$: $p_{\text{stay}}(r)\ge\min(\Pr[e\ge0],\Pr[e\le0])=\tfrac12(1+\chi(0))>0$). $\rho_\alpha=\frac1K\sum_{r\in\mathbb{Z}_K}p_{\text{stay}}(r)^{-(\alpha-1)}\in\mathbb{Q}$. $P_{\text{bad}}=\sum_{s:\ \forall j,i\ 2\mid (s_j)_i}\psi(s)$.
$$\mathrm{Adv}_{\text{MLWR}}(\mathcal A)=\Pr_{s\sim\psi,\ a\sim U(R_q^{\ell})^m}\big[\mathcal A\big((a_i,\lfloor\langle a_i,s\rangle\rfloor_p)_i\big)=s\big],\quad
\mathrm{Adv}_{\text{MLWE}}(\mathcal B)=\Pr_{s,a,\ e\sim\chi^{mn}}\big[\mathcal A\big((a_i,\lfloor\langle a_i,s\rangle+e_i\rfloor_p)_i\big)=s\big],$$
where $\mathcal B(a,b):=\mathcal A(a,\lfloor b\rfloor_p)$ is the (sample- and dimension-preserving, noise-free) reduction.
*Statement.*
$$\boxed{\ \big(\max\{0,\ \mathrm{Adv}_{\text{MLWR}}(\mathcal A)-P_{\text{bad}}\}\big)^{\alpha}\ \le\ \rho_\alpha^{\,nm}\cdot\mathrm{Adv}_{\text{MLWE}}(\mathcal B)^{\alpha-1}\ }$$
*Bit form.* If $\mathrm{Adv}_{\text{MLWR}}(\mathcal A)\ge 2^{-\lambda}+P_{\text{bad}}$ then $-\log_2\mathrm{Adv}_{\text{MLWE}}(\mathcal B)\le\frac{\alpha}{\alpha-1}\lambda+N\,D_\alpha$ with $N=nm$, $D_\alpha=\frac{\log_2\rho_\alpha}{\alpha-1}$ — i.e. exactly Phase 0's optimal-Rényi formula, now with (a) the ring regularity handled exactly, (b) an explicit $P_{\text{bad}}$, (c) $\alpha$ free.

**Proof blueprint (each step is a Lean lemma).**

* **(L1) Hölder / probability preservation.** For pmfs $P\ll Q$ on a finite type and any event $E$: $P(E)=\sum_{x\in E}P(x)Q(x)^{-(\alpha-1)/\alpha}\cdot Q(x)^{(\alpha-1)/\alpha}\le Z_\alpha(P\|Q)^{1/\alpha}Q(E)^{(\alpha-1)/\alpha}$, i.e. $P(E)^\alpha\le Z_\alpha(P\|Q)\,Q(E)^{\alpha-1}$. (Mathlib: `Real.inner_le_Lp_mul_Lq` with conjugate exponents $\alpha,\alpha/(\alpha-1)$, or Jensen for integer $\alpha$.)
* **(L2) Conditional divergence is exact.** Let $P_G,Q_G$ be $P,Q$ conditioned on $G=\{\nu(s)\le n\}$ (an event of $s$ only, so $P(G)=Q(G)$). Then $Z_\alpha(P_G\|Q_G)=\mathbb{E}_{s\mid G}\,\mathbb{E}_a\prod_{i,j}p_{\text{stay}}(r_{ij})^{1-\alpha}=\mathbb{E}_{s\mid G}\Phi_s^m=\rho_\alpha^{nm}$ by Lemma 1.4 (i.i.d. samples), Lemma 1.5 (offsets uniform on a coset of $J_s\supseteq2\mathbb{Z}_K^n$) and Lemma 1.6.
* **(L3) Conditioning algebra.** $P(E)\le P(G^c)+P(E\cap G)=P(G^c)+P(G)P_G(E)$, and $Q_G(E)=Q(E\cap G)/Q(G)\le Q(E)/P(G)$. Combining with (L1): $P(E\cap G)\le P(G)^{1/\alpha}\rho_\alpha^{nm/\alpha}Q(E)^{(\alpha-1)/\alpha}\le\rho_\alpha^{nm/\alpha}Q(E)^{(\alpha-1)/\alpha}$. Raise to the $\alpha$: $(P(E)-P(G^c))^\alpha\le\rho_\alpha^{nm}Q(E)^{\alpha-1}$ when $P(E)\ge P(G^c)$; finally $P(G^c)\le P_{\text{bad}}$ by Corollary 1.3′.
* **(L4) $E$ is the same event under $P$ and $Q$:** $E=\{\mathcal A(\text{view})=s\}$ is a function of $(a,y,s)$; $Q(E)=\mathrm{Adv}_{\text{MLWE}}(\mathcal B)$ by definition of $\mathcal B$.
* **Randomized $\mathcal A$:** average over its coins $\omega$; both sides are affine in the indicator of $E_\omega$ only on the left, but $x\mapsto x^\alpha$ is convex, so apply the deterministic statement per $\omega$ and Jensen (or simply add $\omega$ to the sample space — (L1) holds for any finite product space). $\square$

**Reduction algorithm (explicit).** $\mathcal B$ receives $(a_i,b_i)_{i<m}$ with $b_i=\langle a_i,s\rangle+e_i$, computes $y_i=\lfloor b_i\rfloor_p$ coefficientwise, returns $\mathcal A((a_i,y_i)_i)$. Running time $=T_{\mathcal A}+O(nm\log q)$; sample-, dimension-, and secret-distribution-preserving; **no rejection**, hence no $L^{-n}$ ring wall (Phase 0 Finding 3).

**Concrete numbers [MEASURED, Appendix A.2].** Kopis-768, $K=8$, $\lambda=128$, $P_{\text{bad}}=2^{-768}$:

| $m_{\text{ring}}$ ($N$) | $\chi$ | $\alpha^*$ | Thm B1 req. (real $\alpha^*$) | Phase 0 opt-Rényi | Exact NP | $\alpha=3$ | $\alpha=4$ | $\alpha=5$ |
|---|---|---|---|---|---|---|---|---|
| 3 (768) | `Bin(0.5)`† | 2.64 | 364.64 | 364.64 | 362.13 | 368.4 | 402.8 | 452.5 |
| 3 (768) | `CBD_1` | 4.45 | **278.73** | 278.73 | 277.62 | 290.4 | **279.5** | 279.6 |
| 3 (768) | `CBD_2` | 3.79 | 337.66 | 337.66 | 336.33 | 343.0 | 337.9 | 343.9 |
| 3 (768) | $D_\mathbb{Z}(1.0)$ | 3.93 | 328.60 | 328.60 | 327.28 | 335.4 | 328.6 | 333.0 |
| 6 (1536) | `CBD_1` | 3.48 | **386.30** | 386.30 | 384.71 | 388.9 | **388.3** | 399.2 |
| 6 (1536) | `CBD_2` | 3.01 | 494.03 | 494.03 | 491.77 | 494.0 | 505.2 | 527.9 |

† `Bin(0.5)` is *not* symmetric, so Theorem B1 does not apply to it (Lemma 1.6 fails, table §1.3); its row is the scalar i.i.d. formula only, listed for comparison. All symmetric rows: the $2^{-768}$ term changes nothing at the displayed precision, and the ring-exact theorem reproduces Phase 0's scalar numbers *verbatim* — which is the point: Phase 0's numbers were computed under an "i.i.d. uniform offsets" assumption that is *false* for $12.5\%$ of Kopis secrets, and Lemma 1.6 is what makes them correct anyway.

**What the theorem does not give (honest scope).** (a) It is a *Search* reduction; Decision-MLWR would additionally need a search-to-decision step (BTV26 / WZW21) with its own loss. (b) It is pointwise in NR22's sense; it does not contradict NR22 because the sample count $m$ is fixed and the loss $N D_\alpha$ grows linearly in $N$. (c) It says nothing about the *concrete* hardness of MLWE$_{q,\chi}$ with the small reduction noise $\chi$ — §2 shows that this is where the whole approach currently fails at $(256,3)$.

### 1.6 Lean 4 formalization plan (Phase 2 target)

| # | Object / lemma | Suggested Lean form | Mathlib support | Est. size |
|---|---|---|---|---|
| T1 | $R_q$ | `Fin n → ZMod (2^k)` with explicit negacyclic `mul`, prove `CommRing` (or `AdjoinRoot (X^n+1)` + coefficient iso) | `ZMod`, `AdjoinRoot`, `Polynomial.coeff` | 300–500 lines |
| T2 | $\epsilon$ ring hom, unit criterion (Lemma 1.1, Phase 0 unit thm) | `RingHom R_q (ZMod 2)`; `IsUnit f ↔ ε f = 1` | `ZMod 2`, `IsUnit` | 150 |
| T3 | Lemma 1.2 (a),(b) | explicit identities in $\mathbb{Z}[x]$ then cast | `Polynomial`, `Nat.Prime.dvd_choose_self`-style binomial parity (`Nat.Prime.dvd_choose_pow`) | 150 |
| T4 | Corollary 1.3′ only (no need for the full chain-ring classification) | `s_j ∉ 2R → Ideal.span {s_j} ≥ Ideal.span {2}` via $(x-1)^n=2u$ and valuation argument | `Ideal.span`, `IsLocalRing` | 200 |
| T5 | Lemma 1.4 (pushforward of uniform along a surjective group hom) | `PMF.map` of `PMF.uniformOfFintype` along `AddMonoidHom` has uniform image on range | `PMF.map`, `AddSubgroup.index` | 100 |
| T6 | Lemma 1.6 (coset version) | pure finite combinatorics over `Fin n → ZMod K`; parity split via `ZMod K →+ ZMod 2` | `Finset.prod_univ`, `Fintype.sum` | 150 |
| T7 | (L1) Hölder | `Real.inner_le_Lp_mul_Lq` | yes | 60 |
| T8 | (L2),(L3),(L4) assembly; $P_{\text{bad}}$ for product secret pmfs | `PMF`/`Finset.sum` manipulations | — | 250 |
| T9 | Concrete evaluation: $\rho_4(\text{CBD}_1,K=8)=\tfrac{145}{108}$, $\rho_\alpha^{768}\le 2^{b}$ | `norm_num` on rationals; `Nat` kernel arithmetic is GMP-backed, so $\approx 5000$-bit numerals are fine, **no `native_decide`** | — | 30 |

Total $\approx 1.4$–$1.6$k lines; nothing beyond finite sums, rationals, and one Hölder application. Trust base: Lean kernel + Mathlib only. The statement should be proved for arbitrary symmetric $\chi$ and arbitrary $\psi$ and only *instantiated* numerically (T9) — so the same theorem serves every $K$, $\chi^*$ of §2 and every $\alpha$.

**Pitfalls for the formalizer.** (1) Nearest vs floor rounding: state the theorem for floor rounding of $x+c$ with a constant $c\in\mathbb{Z}_K$ (covers both). (2) $p_{\text{stay}}$ must be defined with the *same* convention as the rounding; the symmetry $p_{\text{stay}}(r)=p_{\text{stay}}(K-1-r)$ is proved from $\chi(-e)=\chi(e)$ *only* (do not assume $B<K/2$). (3) `Bin` noise must be excluded by hypothesis, not forgotten.

---

## 2. Optimal non-sparse noise $\chi^*$ under $H_\infty$ and lattice floors

### 2.1 Structure of the optimizer **[PROVED (convex program) + MEASURED]**

For fixed $(K,\alpha)$ the per-coordinate objective $\rho_\alpha(\chi)=\frac1K\sum_r p_{\text{stay}}(r)^{1-\alpha}$ is a *convex* function of the pmf $\chi$ (the map $\chi\mapsto p_{\text{stay}}$ is linear and $t\mapsto t^{1-\alpha}$ is convex on $t>0$), and the constraints are *linear*: $\chi(e)\le 2^{-h_0}$ ($H_\infty\ge h_0$), $\sum_e e^2\chi(e)\ge\sigma_0^2$ (variance floor, for symmetric $\chi$), $\sum\chi=1$, $\chi\ge0$. So $\chi^*$ is the unique (when $\chi\mapsto p_{\text{stay}}$ is injective, true for symmetric support $B<K/2$) solution of a convex program, characterized by KKT:
$$\frac{\alpha-1}{K}\,S_e(\chi^*)\;=\;\lambda^\dagger-\mu_e+\tau e^2,\qquad S_e(\chi):=\sum_{r:\ 0\le r+e<K}p_{\text{stay}}(r)^{-\alpha},$$
with $\mu_e\ge0$ active only where $\chi^*(e)=2^{-h_0}$, $\tau\ge0$ active only when the variance floor binds.

*Consequences (proved from this structure):*
* **No variance floor ($\tau=0$).** $S_e$ is strictly decreasing in $|e|$ (it is a sum of strictly positive terms over the $K-|e|$ "stay" offsets, and the index set shrinks). Moving mass from $\pm e'$ to $\pm e$ with $|e|<|e'|$ strictly decreases $\rho_\alpha$ along the whole segment, so the minimizer is the **greedy cap-fill**: $\chi^*(0)=\min(1,2^{-h_0})$, then $\pm1$ up to the cap, etc. For $h_0=1$ this is exactly `CBD_1` — re-deriving Phase 0's "ternary beats binary" uniqueness theorem for every $K\ge4$ and every $\alpha$, not just $(K,\alpha)=(8,2)$. For $h_0=1.5$: $\chi^*=(0.323,0.354,0.323)$ on $\{-1,0,1\}$.
* **Binding variance floor ($\tau>0$).** Water-filling: on the free part of the support $S_e(\chi^*)-\frac{K\tau}{\alpha-1}e^2$ is constant. The optimizer spreads mass to larger $|e|$ only as much as the floor forces and otherwise keeps $\chi^*(0)$ pinned at the cap. (Numerical shapes in §2.4.)

### 2.2 Required Search-MLWE bits vs. BGM+16 vs. actual lattice security **[MEASURED, Appendix A.3]**

*Estimator.* Primal uSVP (Bai–Galbraith embedding with secret rescaling $\zeta=\sigma_e/\sigma_s$, GSA, $\delta(\beta)=((\pi\beta)^{1/\beta}\beta/2\pi e)^{1/(2(\beta-1))}$, success iff $\sigma_e\sqrt\beta\le\delta^{2\beta-d-1}\mathrm{Vol}^{1/d}$), classical core-SVP cost $0.292\beta$, optimized over $m\le N$ samples, secret `CBD_4` ($\sigma_s=\sqrt2$). **Calibration:** Saber/Kopis-768 as MLWE with rounding noise $\sigma=\sqrt{63/12}$: $\beta=649\Rightarrow190$ bits (Saber spec: 189); Kyber-768: $\beta=624\Rightarrow182$ (spec: 181–182). Caveats: no dual/hybrid/BKW variants, no quantum ($0.265\beta$) — those only make the "actual" column *smaller*, i.e. strengthen the negative conclusion.

Required bits are Theorem B1 with real $\alpha^*$ ($N=768$, $\lambda=128$, $P_{\text{bad}}=2^{-768}$). "Actual" is Search-MLWE at $(n,\ell,q)=(256,3,1024K)$ with **the same $\chi$** (that is the assumption Theorem B1 consumes). BGM+16 is $2\lambda+N\log_2(1+2B/K)$.

| $K$ | $\chi$ | $\sigma$ | $H_\infty$ | BGM+16 req. | **Thm B1 req.** | $\alpha^*$ | $\beta$ | **actual** | **margin** |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 8 | `CBD_1` | 0.71 | 1.00 | 503.2 | 278.7 | 4.44 | 556 | 162.4 | $-116.4$ |
| 8 | `CBD_2` | 1.00 | 1.42 | 705.3 | 337.7 | 3.80 | 582 | 169.9 | $-167.7$ |
| 8 | `CBD_4` (Kopis' own) | 1.41 | 1.87 | 1024.0 | 405.9 | 3.52 | 608 | 177.5 | $-228.4$ |
| 8 | $D_\mathbb{Z}(0.5)$ ⚠ $p_0=0.78$ | 0.46 | 0.35 | 1024.0 | 187.2 | 9.81 | 528 | 154.2 | $-33.0$ |
| 16 | `CBD_1` | 0.71 | 1.00 | 386.5 | 226.2 | 4.95 | 511 | 149.2 | $-77.0$ |
| 16 | $D_\mathbb{Z}(1.0)$ | 1.00 | 1.33 | 1024.0 | 257.7 | 4.26 | 533 | 155.6 | $-102.1$ |
| 16 | $D_\mathbb{Z}(0.5)$ ⚠ | 0.46 | 0.35 | 705.3 | 166.6 | 11.05 | 486 | 141.9 | $-24.6$ |
| 32 | `CBD_1` | 0.71 | 1.00 | 323.2 | 194.1 | 5.76 | 471 | 137.5 | $-56.5$ |
| 32 | $D_\mathbb{Z}(1.0)$ | 1.00 | 1.33 | 705.3 | 214.3 | 4.84 | 490 | 143.1 | $-71.2$ |
| 32 | $D_\mathbb{Z}(0.5)$ ⚠ | 0.46 | 0.35 | 503.2 | 153.9 | 13.11 | 449 | 131.1 | **$-22.8$** (best overall) |
| 64 | `CBD_1` | 0.71 | 1.00 | 290.1 | 174.2 | 6.78 | 436 | 127.3 | $-46.9$ |
| 64 | $D_\mathbb{Z}(1.0)$ | 1.00 | 1.33 | 503.2 | 187.6 | 5.66 | 453 | 132.3 | $-55.4$ |
| 64 | $D_\mathbb{Z}(4.0)$ | 4.00 | 3.33 | 1024.0 | 280.9 | 3.57 | 533 | 155.6 | $-125.2$ |
| 256 | `CBD_1` | 0.71 | 1.00 | 264.6 | 153.4 | 9.34 | 376 | 109.8 | **$-43.6$** (best with $H_\infty\ge1$) |
| 256 | $D_\mathbb{Z}(1.0)$ | 1.00 | 1.33 | 323.2 | 160.1 | 7.68 | 389 | 113.6 | $-46.6$ |
| 256 | $D_\mathbb{Z}(16)$ | 16.0 | 5.33 | 1024.0 | 282.3 | 3.54 | 533 | 155.6 | $-126.7$ |
| 4096 | `CBD_1` | 0.71 | 1.00 | 256.5 | 139.1 | 16.0 | 288 | 84.1 | $-55.1$ |
| 4096 | $D_\mathbb{Z}(8)$ | 8.0 | 4.33 | 290.1 | 160.0 | 6.90 | 363 | 106.0 | $-54.0$ |
| 4096 | $D_\mathbb{Z}(64)$ | 64.0 | 7.33 | 503.2 | 200.8 | 4.61 | 453 | 132.3 | $-68.5$ |
| 4096 | $D_\mathbb{Z}(300)$ | 300 | 9.55 | $\infty$ | 298.0 | 3.45 | 544 | 158.8 | $-139.1$ |

(Full grid of 76 rows: Appendix A.3 output.) Relative to BGM+16 Thm 1 the exact theorem is $1.8\times$–$2.5\times$ tighter in required bits at every $K$ and never needs $K\ge2B$; **but no row is non-vacuous.**

### 2.3 Why there is no $K_{\min}$ at $(n,\ell)=(256,3)$: the $K$-invariance argument **[CONJECTURE, supported by the table]**

Two competing scalings in $K$:
* *Required bits* depend on $\chi$ only through $p_{\text{stay}}$, i.e. through $\sigma/K$ (border-crossing rate $\approx\mathbb{E}|e|/K$): $\text{req}\approx\frac{\alpha}{\alpha-1}\lambda+N\cdot D_\alpha(\sigma/K)$.
* *Actual* MLWE security at fixed dimension $d=n\ell$ depends essentially on $\log(q/\sigma)=\log(1024K/\sigma)=10+\log(K/\sigma)$ — again a function of $\sigma/K$ only.

So for fixed $d$ the margin is (to first order) a function of the single ratio $\sigma/K$; sweeping $K$ cannot create a crossing *once the optimal $\sigma/K$ is reachable*, only sweeping $d$ can. The optimal ratio is $\sigma/K\approx1/64$–$1/128$ (margin $-43.6$ at $K=128,256$ with `CBD_1`); for $K<64$ the admissible floor $\sigma\ge0.71$ ($H_\infty\ge1$) forces a larger ratio and the margin is worse ($-116$ at $K=8$); for $K\ge1024$ it slowly worsens again because `CBD_1` cannot get narrower and any wider $\chi$ costs more in $ND_\alpha$ than it buys in $q/\sigma$. To be concretely $\gtrsim150$-bit secure at $d=768$ one needs $q/\sigma\lesssim2^{14}$, i.e. $\sigma/K\gtrsim1/16$, at which point $N\cdot D_\alpha\approx150$ bits of loss are unavoidable. **Conclusion: at $\ell=3$ the gap is structural; $K_{\min}$ does not exist.** Non-vacuity needs a larger lattice dimension so that MLWE at a *huge* $q/\sigma$ still has $\ge 135$–$140$ bits — i.e. a larger module rank or ring degree, at the price of $N=n\ell$ growing too (the PK has $\ell$ ring samples). Whether the dimension gain beats the $N$-growth is exactly what §2.4 measures (it does, at $\approx0.1$ bit per extra coordinate).

### 2.4 Non-vacuity frontier over the module rank, and constrained $\chi^*$ shapes **[MEASURED, Appendix A.4]**

**(a) Non-vacuity frontier over the module rank.** Best margin (actual $-$ required, bits) over all noises with $H_\infty\ge1$ (`CBD_1..4`, $D_\mathbb{Z}(\sigma)$ on a $\sqrt2$-geometric grid), PK setting ($m_{\text{ring}}=\ell$, so $N=d=256\ell$), $\lambda=128$, secret `CBD_4`, $q=1024K$. The best noise is `CBD_1` in every cell unless noted.

| $\ell$ | $d=N$ | $K=8$ | $16$ | $32$ | $64$ | $128$ | $256$ | $1024$ | $4096$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | 768 | $-116.4$ | $-77.0$ | $-56.5$ | $-46.9$ | $-43.6$ | $-43.6$ | $-48.5$ | $-54.0$ ($D_\mathbb{Z}(8.5)$) |
| 4 | 1024 | $-86.2$ | $-35.5$ | $-10.4$ | **$+0.4$** | **$+3.6$** | $+2.4$ | $-5.9$ | $-8.9$ ($D_\mathbb{Z}(12)$) |
| 5 | 1280 | $-53.1$ | **$+8.4$** | $+38.2$ | $+50.5$ | $+52.9$ | $+50.3$ | $+39.6$ ($D_\mathbb{Z}(3)$) | $+38.9$ ($D_\mathbb{Z}(17)$) |
| 6 | 1536 | $-17.8$ | $+54.8$ | $+88.8$ | $+102.2$ | $+104.0$ | $+100.0$ | $+89.0$ ($D_\mathbb{Z}(4.2)$) | $+88.8$ ($D_\mathbb{Z}(17)$) |
| 7 | 1792 | **$+19.3$** | $+102.6$ | — | — | — | — | — | — |
| 8 | 2048 | $+57.8$ | $+151.6$ | $+194.3$ | $+209.6$ | $+209.9$ | $+202.9$ | $+192.7$ ($D_\mathbb{Z}(6)$) | $+192.7$ ($D_\mathbb{Z}(24)$) |
| 12 | 3072 | $+221.7$ | $+357.7$ | $+416.7$ | $+435.1$ | $+432.3$ | $+421.5$ ($D_\mathbb{Z}(1.06)$) | $+412.6$ ($D_\mathbb{Z}(6)$) | $+412.2$ ($D_\mathbb{Z}(24)$) |

($\ell=7$ computed only at $K=8,16$; `CBD_1` rows: $\ell=7,K=8$: req. $420.5$ at $\alpha^*=3.31$, actual $439.8$ ($\beta=1506$); $\ell=6,K=8$: req. $386.3$, actual $368.5$ ($\beta=1262$).)

**Reading the frontier.**
* **$K_{\min}$ by rank (PK, 128-bit, core-SVP primal, $\pm2$ bits estimator noise):** $\ell=3$: *none*; $\ell=4$: $K_{\min}\in\{64,128\}$ (margins $+0.4/+3.6$ are inside the estimator's error — call it "marginal"); $\ell=5$: $K_{\min}=16$; $\ell=6$: $K_{\min}=16$ ($K=8$ misses by $17.8$); **$\ell\ge7$: $K_{\min}=8$**. So the first *Kopis-shaped* parameter set ($K=8$, $q=2^{13}$, $p=2^{10}$, `CBD_4` secrets) with a non-vacuous Search-MLWE $\to$ Search-MLWR proof is **rank 7** ($d=1792$), certifying 128 bits from an MLWE instance whose own core-SVP estimate is $\approx440$ bits — i.e. the proof buys $\approx 0.3$ bits of certified security per bit of underlying hardness. That is the honest price of a pointwise rounding proof at $K=8$.
* The $K$-profile confirms §2.3 once $K\ge64$: at fixed rank the margin is flat to within $\approx10$ bits from $K=64$ to $K=256$ and then *declines* (at $K\ge1024$ the optimal $\sigma/K$ would need $\sigma<0.71$, which $H_\infty\ge1$ forbids, and growing $\sigma$ costs more in $ND_\alpha$ than it buys in $q/\sigma$). For $K<64$ the margin improves steeply with $K$ because the $H_\infty\ge1$ floor ($\sigma\ge0.71$) pins $\sigma/K$ too high.
* Growing the rank helps because $d$ enters the lattice cost *linearly* ($\beta\propto d$ at fixed $q/\sigma$) while the required bits grow as $\frac{\alpha}{\alpha-1}\lambda+ND_\alpha$ with $N=d$ — the same linear rate but with slope $D_\alpha\approx0.13$–$0.15$ bits/coordinate versus $0.292\,\Delta\beta/\Delta d\approx0.22$–$0.25$ bits/coordinate for the attack: the attack cost wins by $\approx0.1$ bit per coordinate, and $\approx1000$ extra coordinates are needed to pay off the $\frac{\alpha}{\alpha-1}\lambda\approx180$-bit fixed cost. This is the quantitative content of "it is a dimension problem".

**(b) Constrained $\chi^*$ at $N=768$ ($\ell=3$), symmetric support $\{-B..B\}$ with $B=K/2-1$ ($B=3,6,10,20$), objective $=$ required bits optimized jointly over $\alpha$ (SLSQP, 6 restarts; cells marked ✗ are feasible but SLSQP failed from all starts and were not hand-tuned):**

| $K$ | $h_0$ | $\sigma_0$ | req. bits | $\sigma(\chi^*)$ | actual | margin | $\chi^*(e)$, $e\ge0$ (symmetric) |
|---:|---:|---:|---:|---:|---:|---:|---|
| 8 | 1.0 | 0 | 278.9 | 0.71 | 162.4 | $-116.6$ | $\{0{:}\,0.5,\ 1{:}\,0.25\}$ = **`CBD_1`** |
| 8 | 1.0 | 1.0 | 291.3 | 1.00 | 169.9 | $-121.4$ | $\{0{:}\,0.5,\ 1{:}\,0.219,\ 3{:}\,0.031\}$ |
| 8 | 1.0 | 1.5 | 327.7 | 1.50 | 179.0 | $-148.7$ | $\{0{:}\,0.5,\ 1{:}\,0.141,\ 3{:}\,0.109\}$ |
| 8 | 1.5 | 0 | 333.1 | 0.80 | 165.3 | $-167.8$ | $\{0{:}\,0.354,\ 1{:}\,0.323\}$ (cap-fill) |
| 8 | 1.5 | 2.0 | 437.4 | 2.00 | 186.0 | $-251.4$ | $\{0{:}\,0.354,\ 1{:}\,0.114,\ 3{:}\,0.210\}$ |
| 16 | 1.0 | 0 | 226.4 | 0.71 | 149.2 | $-77.2$ | `CBD_1` |
| 16 | 1.0 | 1.0 | 230.4 | 1.00 | 155.6 | $-74.8$ | $\{0{:}\,0.5,\ 1{:}\,0.243,\ 6{:}\,0.007\}$ |
| 16 | 1.0 | 2.0 | 255.3 | 2.00 | 169.9 | $-85.3$ | $\{0{:}\,0.5,\ 1{:}\,0.200,\ 6{:}\,0.050\}$ |
| 16 | 1.0 | 3.0 | 304.0 | 3.00 | 179.0 | $-125.0$ | $\{0{:}\,0.5,\ 1{:}\,0.129,\ 6{:}\,0.121\}$ |
| 32 | 1.0 | 1.0 | 195.4 | 1.00 | 143.1 | $-52.3$ | $\{0{:}\,0.5,\ 1{:}\,0.247,\ 10{:}\,0.003\}$ |
| 32 | 1.0 | 2.0 | 203.7 | 2.00 | 155.6 | $-48.1$ | $\{0{:}\,0.5,\ 1{:}\,0.232,\ 10{:}\,0.018\}$ |
| 32 | 1.5 | 3.0 | 241.1 | 3.00 | 163.8 | $-77.3$ | $\{0{:}\,0.354,\ 1{:}\,0.281,\ 10{:}\,0.042\}$ |
| 64 | 1.0 | 1.0 | 174.6 | 1.00 | 132.3 | $-42.3$ | $\{0{:}\,0.5,\ 1{:}\,0.249\}$ ($\approx$`CBD_1`) |
| 64 | 1.5 | 3.0 | 197.2 | 3.00 | 150.4 | $-46.8$ | $\{0{:}\,0.354,\ 1{:}\,0.313,\ 20{:}\,0.010\}$ |

**Reading the $\chi^*$ table.**
* Without a variance floor the optimizer returns exactly the greedy cap-fill of §2.1 (`CBD_1` at $h_0=1$; $(0.323,0.354,0.323)$ at $h_0=1.5$) at every $K$ — numerical confirmation of the proof.
* **With a variance floor the optimizer meets it with a tiny spike at the *largest* allowed $|e|$** ($\pm3$ at $K=8$, $\pm6$ at $K=16$, $\pm10$, $\pm20$): the KKT ratio (stay-cost $\propto|e|$ per unit mass vs variance $e^2$) favours far outliers. This is the **sparse-LPN trap in a new disguise** — not low $p_0$ but *heavy, rare tails*: $5$–$12\%$ of coordinates carry an outlier whose position an attacker can guess/drop in a hybrid attack, and whose effect on core-SVP is invisible because core-SVP sees only $\sigma$. **Phase 1 rule (sharpened):** neither $\text{Var}$ nor $H_\infty$ alone is an admissible lattice floor; the admissible constraint is a *shape class* (`CBD`$_\eta$ or $D_\mathbb{Z}(\sigma)$ with a kurtosis/tail bound) or an explicit hybrid-attack cost.
* Within any admissible class the margin **monotonically worsens** as $\sigma_0$ grows (e.g. $K=8$: $-116.6\to-121.4\to-148.7$): the extra lattice security from larger $\sigma$ ($+7$ to $+17$ bits) is always outrun by the extra divergence ($+12$ to $+49$ bits). Hence **noise shaping cannot rescue $\ell=3$**; `CBD_1` is already optimal and $>40$ bits short at the best $K$.

### 2.5 What to carry into Round 2 on noise shaping

* The optimal shape under $H_\infty\ge1$ is `CBD_1` at every $K$ and $\alpha$ (§2.1); shape optimization beyond that is worth $<10$ bits here and does not change the vacuity verdict. The $\sigma$-floor only makes things worse for the reduction (it is a *lattice* constraint, not a divergence constraint).
* The honest lever is **the concrete MLWE estimate with small noise and large $q/\sigma$**, i.e. the hybrid/ISD/dual landscape for $\chi=$`CBD_1`, $q=2^{13}$: if the committee believes Search-MLWE$_{8192,\text{CBD}_1}$ at $d=768$ is only $\approx160$ bits (my estimate), Theorem B1's $279$-bit requirement is $\approx120$ bits out of reach for Kopis PK and the path is closed for $(256,3)$ regardless of further Rényi/NP refinements. This should be stated plainly in the Phase 1 report.

---

## 3. Optimal Rényi-$\alpha^*$ vs exact Neyman–Pearson / Hockey-Stick: formalization decision

| Criterion | Rényi, integer $\alpha\in\{3,4,5\}$ | Rényi, real $\alpha^*$ | Exact NP / $E_\gamma$ |
|---|---|---|---|
| Bits lost vs NP (Kopis PK, `CBD_1`) | $1.9$ ($\alpha=4$) | $1.1$ | $0$ |
| Bits lost vs NP (PK+CT) | $3.6$ ($\alpha=4$) | $1.6$ | $0$ |
| Statement lives in | $\mathbb{Q}$ with integer exponents | $\mathbb{R}$ (`rpow`) | $\mathbb{R}$ + an optimization over $\gamma$ |
| Core analytic lemma | finite Hölder (Mathlib) | finite Hölder (Mathlib) | NP lemma (likelihood-ratio tests are optimal) — **not in Mathlib** |
| Concrete evaluation in Lean | `norm_num` on one rational power (T9) | `rpow` bounds, interval arithmetic | exact binomial tail of $S=\sum-\log_2p_{\text{stay}}(r_i)$ at mass $2^{-128}$: $769$ log-weighted terms, needs verified high-precision real arithmetic or `native_decide` | 
| Robustness to changing $K,\chi,N$ | re-run `norm_num` | re-run | re-derive the tilted-FFT/binomial machinery per instance |

**Decision: formalize Theorem B1 as stated (integer $\alpha$ as a free parameter), instantiate with $\alpha=4$ for $K=8$.** Justification: NP's advantage over optimal $\alpha^*$ is the Bahadur–Rao prefactor, $1$–$2.5$ bits (Phase 0), and integer-$\alpha$ costs at most another $\approx2$ bits; the cumulative $\le4$ bits are irrelevant next to the $\ge100$-bit vacuity gap of §2, while the NP route roughly triples the formalization surface and would force either `native_decide` or a verified floating-point layer into the trust base. If and when a *non-vacuous* parameter set appears (larger rank, §2.4), the real-$\alpha^*$ refinement is a $\le1$-bit, mechanical upgrade (state the theorem for real $\alpha>1$ with `rpow`; (L1) is identical).

---

## 4. Path C — independent cross-check: LWE-OD / Hint-MLWE $\to$ $M$-key Kopis MLWR at $K=8$

*Disclosure.* I could not retrieve the text of HMRS25 (ePrint 2025/2225 returns 403 to automated clients; the Springer chapter returned 503; no arXiv copy exists). The Hint-MLWE statements below are transcribed from the authors' CRYPTO 2023 slides (fetched successfully) and should be checked against ePrint 2023/623 in Round 2. Everything about LWE-OD below is therefore **structural** and tagged accordingly.

### 4.1 Hint-MLWE **[statement transcribed; analysis PROVED/CONJECTURE as marked]**

**Definition (KLSS23, slides).** $\text{Hint-MLWE}^{\ell_h,\sigma_2,\mathcal C}_{R,d,m,q,\sigma_1}$: distinguish $(A,[I\,|\,A]r,\ \gamma_1r+y_1,\dots,\gamma_{\ell_h}r+y_{\ell_h})$ from $(A,b,\ \gamma_1r+y_1,\dots)$ with $A\leftarrow R_q^{m\times d}$, $b\leftarrow R_q^m$, $r\leftarrow D_{\sigma_1}^{m+d}$, $y_i\leftarrow D_{\sigma_2}^{m+d}$ (discrete Gaussians), $\gamma_i\leftarrow\mathcal C$.
**Theorem (KLSS23).** Let $\frac1{\sigma^2}=2\big(\frac1{\sigma_1^2}+\frac{B}{\sigma_2^2}\big)$ with $B:=\ell_h\cdot\max_{\gamma\in\mathcal C}\|\gamma\|_1^2$. If $\sigma\ge\eta_\epsilon(\mathbb{Z}^n)$ there is a poly-time reduction from $\text{MLWE}_{R,d,m,q,\sigma}$ to the Hint-MLWE problem above with advantage loss $\le(d+m)\cdot2\epsilon$. (Implication quoted on the slide: Hint-MLWE with $\sigma_1=2\sigma$, $\sigma_2=2\sqrt B\sigma$ is at least as hard as MLWE with width $\sigma$.)

**Can it reach deterministic $K=8$ rounding non-tautologically? No, for three independent reasons.**
1. **[PROVED from the proof structure]** The reduction works by analysing the Gaussian *conditional* distribution of $r$ given the hints and re-randomizing the MLWE sample accordingly; it needs the hint masks $y_i$ to be independent Gaussians of width $\sigma_2\gtrsim2\sqrt B\sigma$. A rounded value $\lfloor\langle a,s\rangle\rfloor_p$ is the hint $\langle a,s\rangle+y$ with $y=-(\langle a,s\rangle\bmod K)$, a *deterministic* function of $s$ with no independent randomness; the conditional distribution of $s$ given such hints is not Gaussian and the theorem's hypothesis fails. Renaming "rounded sample" as "hint" and assuming the resulting Hint-MLWE hard is **exactly** assuming MLWR hard — tautology.
2. **[MEASURED consequence of the formula]** Even for legitimate Gaussian hints, $B$ grows linearly in the number of hints $\ell_h$. If $M$ derived keys are modelled as $M$ hints $\gamma_ir+y_i$ on a master secret $r$, the theorem needs $\sigma_2\ge2\sqrt{M}\,\max\|\gamma\|_1\,\sigma$: for $M=2^{10},2^{20},2^{30}$ the derived-key width must exceed the base MLWE width by $2^{6},2^{11},2^{16}$ times $\max\|\gamma\|_1$. Kopis keys are `CBD_4` ($\sigma=\sqrt2$); no such parameter regime exists for it.
3. **[PROVED]** Hint-MLWE gives the adversary the hints *in the clear*; MLWR gives *rounded products* of the derived keys. Rounding is still required somewhere, and the only tool for it is Theorem B1 (or a variant), with its $N D_\alpha$ loss. Hint-MLWE can at best *organize* key reuse; it cannot *remove* the rounding cost.

### 4.2 Exact quantitative penalty of $M$-key reuse **[PROVED (reduction) + MEASURED (numbers)]**

Two cases (the Kopis/Xiphos "diversified secret reuse" construction is not in this repo — Round 2 must pin down which one, or which hybrid, it is):

**(a) $M$ independent keys** ($s^{(1)},\dots,s^{(M)}\sim\psi$ i.i.d.; adversary wins by outputting any $(i,s^{(i)})$). Reduction: choose $i^*\leftarrow U([M])$, embed the (rounded) MLWE challenge as key $i^*$, generate the other $M-1$ keys honestly (the reduction knows their secrets, so those MLWR samples are *exact*, no divergence). Then $\Pr[\mathcal A\text{ outputs }(i^*,\cdot)\text{ correctly}]\ge\varepsilon/M$ and the Rényi analysis involves only the $N$ coordinates of key $i^*$. Required bits $=\min_\alpha\frac{\alpha}{\alpha-1}(\lambda+\log_2M)+ND_\alpha$:

| $M$ | PK ($N=768$) req. bits | penalty | PK+CT ($N=1536$) req. bits | penalty |
|---|---|---|---|---|
| $1$ | 278.73 ($\alpha^*=4.44$) | — | 386.30 ($\alpha^*=3.48$) | — |
| $2^{10}$ | 291.59 ($4.57$) | $+12.85$ | 400.26 | $+13.95$ |
| $2^{20}$ | 304.34 ($4.69$) | $+25.61$ | 414.08 | $+27.78$ |
| $2^{30}$ | 317.01 ($4.80$) | $+38.28$ | 427.78 | $+41.48$ |

i.e. slightly more than the naive $\log_2M$ because the exponent $\alpha/(\alpha-1)>1$ multiplies it (and $\alpha^*$ drifts up).

**(b) $M$ related keys from one master secret** (e.g. $s^{(i)}=\gamma_is+y_i$ or $s+t_i$), simulated by direct rounding of $M$ MLWE sample-sets: the win event depends on *all* $MN$ rounded coordinates, so the divergence term is $M\cdot N\cdot D_\alpha$: at `CBD_1`, $K=8$, $\alpha=4.44$ this is $1.2\times10^5$ bits for $M=2^{10}$ and $1.2\times10^8$ for $M=2^{20}$. **Hopeless** unless the construction lets the reduction *simulate* $M-1$ keys exactly (as in (a)), which requires the derived keys to be computable from public data plus secrets the reduction chooses itself — i.e. a structure in which the "master" secret is not what the other keys are derived from. Chaining single-key Rényi bounds through $M$ hybrids is no better: each step exponentiates by $(\alpha-1)/\alpha$, giving $\varepsilon^{((\alpha-1)/\alpha)^M}$.

### 4.3 LWE-OD (HMRS25) **[CONJECTURE / to be verified against the PDF]**

Structural points that hold *whatever* the paper proves:
* LWR is the LWE-OD instance with output-dependent error $e(\langle a,s\rangle)=-(\langle a,s\rangle\bmod K)$ and **zero fresh randomness**. Any theorem of the form "LWE $\Rightarrow$ LWE-OD" that covers this instance with unbounded samples and polynomial $K$ would contradict NR22 unless the reduction is non-pointwise; with bounded samples it must pay at least the information-theoretically exact NP loss computed in Phase 0 (it cannot beat $277.6$ bits for Kopis PK with `CBD_1`-shaped simulation noise, because that bound is tight for *any* simulator that produces rounded-LWE views). So LWE-OD can repackage, but not improve, Theorem B1 at $K=8$.
* The search-result summaries describe an intermediate "$q$LWE" problem with simulator-based reductions; if (as I expect) the intermediate requires the output-dependent error to retain fresh noise or the modulus to be large, then "LWE-OD with the rounding dependency is hard" is **MLWR under a new name** — the tautology to red-team.
* Where LWE-OD may genuinely help Path C is *not* $K=8$ MLWR but the **physical/noisy rounding** setting (LWPR), where fresh noise exists.

### 4.4 Top-3 pitfalls / tautologies I will red-team in Round 2

1. **"Hint = rounded sample."** Any memo that feeds $\lfloor a s\rfloor_p$ (or any deterministic function of $s$) into Hint-MLWE/Hint-LWE as a hint is assuming the conclusion. Test: does the hint have an independent Gaussian mask of width $\ge2\sqrt B\sigma$? If not, reject.
2. **"Divergence per key" in $M$-key arguments.** Any argument that applies a single-key Rényi/TV bound and multiplies by $M$ (or ignores the other $M-1$ keys) must exhibit how the other keys' views are produced *exactly*. If they are produced by rounding MLWE samples of a related secret, the divergence is $MND_\alpha$, not $ND_\alpha$. Test: ask for the simulator of key $j\ne i^*$ and check it never rounds a noisy sample.
3. **"Rényi over all secrets."** Any power-of-two ring argument that computes $R_\alpha$ as an average over $s$ without conditioning on $\nu(s)\le n$ (or that handles $s\in\mathfrak m^\ell$ by an additive $2^{-\ell}$) is either wrong by hundreds of bits (§1.4 table) or vacuous at $\ell=3$. Test: ask what happens for $s\equiv0\pmod K$, and whether the noise is symmetric (Lemma 1.6 fails for `Bin`).

---

## 5. Status table

| Claim | Status |
|---|---|
| $R_{2^k}$ is a chain ring, $\mathfrak m=(x-1)$ principal, $(x-1)^n=2u$, $I_s=(x-1)^{\nu(s)}$ | **PROVED** (§1.1) + exhaustively verified $n\in\{2,4\}$ |
| Offsets for fixed $s$ are uniform on a coset of $J_s$; $J_s\supseteq2\mathbb{Z}_K^n\iff\nu(s)\le n$ | **PROVED** (§1.2) |
| Parity-Invisibility Lemma (symmetric $\chi$, even $K$) | **PROVED** (§1.3) + exact rational verification; sharpness at $v=n+1$ and failure for `Bin` verified |
| Theorem B1 with explicit $P_{\text{bad}}\le2^{-n\ell}$, integer $\alpha$, all-rational statement | **PROVED** (§1.5), Lean plan §1.6 |
| Unconditioned $R_\alpha$ is dominated by $2^{-768}$-probability secrets (PK+CT, all $\alpha$) | **MEASURED** (§1.4) |
| Kopis PK: 278.7 bits ($\alpha^*$), 279.5 ($\alpha=4$); PK+CT: 386.3 / 388.3 | **MEASURED** |
| `CBD_1` is the $H_\infty\ge1$ optimizer for all $K\ge4$, all $\alpha$ (greedy cap-fill) | **PROVED** (§2.1, from convexity + monotone $S_e$) |
| No $K\in[8,4096]$ is non-vacuous at $(256,3)$ under core-SVP primal; best $-22.8$ (sparse trap) / $-43.6$ ($H_\infty\ge1$) | **MEASURED** (§2.2), estimator calibrated to Saber/Kyber ±1 bit |
| Margin plateaus for $K\ge64$ (scaling in $\sigma/K$); non-vacuity is a dimension problem | **CONJECTURE** (scaling argument §2.3) supported by **MEASURED** §2.2/§2.4 |
| Rank frontier: $K_{\min}(\ell{=}4)\in\{64,128\}$ marginal, $K_{\min}(\ell{=}5)=16$, $K_{\min}(\ell{\ge}7)=8$ | **MEASURED** (§2.4), core-SVP primal only |
| Variance-floor optimum is a far-tail spike (second sparse-type trap); shaping never improves the margin | **MEASURED** (§2.4b) + KKT explanation (§2.1) |
| Integer-$\alpha$ Rényi loses $\le4$ bits vs exact NP; formalize Rényi | **MEASURED** + decision |
| Hint-MLWE theorem (transcribed), cannot absorb deterministic rounding; $B\propto\ell_h$ | **transcribed from slides** / **PROVED** consequences |
| $M$-key penalties: $+12.9/+25.6/+38.3$ bits (independent), $MND_\alpha$ (related, rounded) | **PROVED** reduction + **MEASURED** |
| LWE-OD statements | **CONJECTURE** — paper not retrievable; verify in Round 2 |

---

## Appendix A — reproduction

All scripts were run from the repo root with `uv run python -I <script>` and only import `lab/`. They live outside the repo (`/tmp/fable_b1/`) so as not to touch `lab/` or `tests/`; the coordinator may move them under `scripts/phase1/`.

### A.1 `verify_chain_parity.py` — exhaustive chain-ring + parity-invisibility check (4.6 s)

```python
"""Exhaustive verification (n = 2, 4; q^n <= 2^16) of:
 (C1) CHAIN RING: R_q = Z_{2^k}[x]/(x^n+1) has PRINCIPAL maximal ideal (x-1); ideals are (x-1)^v,
      [R_q:(x-1)^v] = 2^v; every principal ideal (f) equals (x-1)^{nu(f)}.
 (C2) PARITY INVISIBILITY: for even K and f(r) = f(K-1-r),
      E_{u~U(I)} prod_j f(u_j mod K) == (mean f)^n EXACTLY for every ideal I ⊇ 2R (nu <= n),
      failing for nu > n and for asymmetric Bin(0.5) already at nu = 1.
 Also exact Pr[nu(s) > n] for CBD_1 secrets vs 2^{-n*ell}."""
import itertools, math, sys
from fractions import Fraction
import numpy as np
sys.path.insert(0, ".")
from lab.power2_ring import poly_mul_negacyclic, is_unit_pow2_cyclotomic
from lab.rounding import cbd_noise, binary_noise, p_stay_exact_fraction

def negacyclic_matrix(s, q):
    n = len(s); M = np.zeros((n, n), dtype=np.int64)
    for i in range(n):
        for j in range(n):
            k = i + j
            if k < n: M[i, k] = (M[i, k] + s[j]) % q
            else:      M[i, k - n] = (M[i, k - n] - s[j]) % q
    return M

def principal_ideal_idx(s, all_elems, powers, q):
    return np.unique(((all_elems @ negacyclic_matrix(s, q)) % q) @ powers)

def main():
    for n, log2_q, log2_p in [(2, 4, 2), (2, 5, 2), (2, 6, 3), (4, 4, 2)]:
        q, p = 1 << log2_q, 1 << log2_p; K = q // p
        all_elems = np.array(list(itertools.product(range(q), repeat=n)), dtype=np.int64)
        powers = np.array([q ** (n - 1 - i) for i in range(n)], dtype=np.int64)
        xm1 = np.zeros(n, dtype=np.int64); xm1[0] = (-1) % q; xm1[1] = 1
        pw = np.zeros(n, dtype=np.int64); pw[0] = 1
        ideals = []
        for v in range(n * log2_q + 1):
            I = principal_ideal_idx(pw, all_elems, powers, q)
            assert len(I) == q ** n >> v
            ideals.append(I); pw = poly_mul_negacyclic(pw, xm1, q)
        two_idx = (2 % q) * powers[0]
        assert two_idx in ideals[n] and two_idx not in ideals[n + 1]
        nonunit_idx = np.array([i for i, f in enumerate(all_elems) if not is_unit_pow2_cyclotomic(f)])
        assert np.array_equal(np.sort(nonunit_idx), ideals[1])
        sets = [set(I.tolist()) for I in ideals]
        nu = np.array([max(v for v in range(len(sets)) if idx in sets[v]) for idx in range(q ** n)])
        rng = np.random.default_rng(1)
        test_idx = range(q ** n) if q ** n <= 1024 else rng.choice(q ** n, 1500, replace=False)
        for idx in test_idx:
            assert np.array_equal(principal_ideal_idx(all_elems[idx], all_elems, powers, q), ideals[nu[idx]])
        print(f"n={n} q=2^{log2_q} K={K}: (C1) chain ring VERIFIED")
        alpha = 3
        for noise in [cbd_noise(1), cbd_noise(2), binary_noise(0.5)]:
            ps = p_stay_exact_fraction(K, noise)
            if any(x == 0 for x in ps): continue
            f = [x ** (1 - alpha) for x in ps]; mean_f = sum(f, Fraction(0)) / K
            for v, I in enumerate(ideals):
                keys, counts = np.unique(all_elems[I] % K, axis=0, return_counts=True)
                tot = Fraction(0)
                for row, c in zip(keys, counts):
                    val = Fraction(int(c), len(I))
                    for rj in row: val *= f[int(rj)]
                    tot += val
                ratio = tot / mean_f ** n
                print(f"  {noise.name:<8} v={v:>2} Phi/mean^n =", "EXACT 1" if ratio == 1 else f"{float(ratio):.5f}")
        vals, probs = (-1, 0, 1), (Fraction(1, 4), Fraction(1, 2), Fraction(1, 4))
        single = {}
        for coeffs in itertools.product(range(3), repeat=n):
            idx = int(sum(((vals[c] % q) * powers[i]) for i, c in enumerate(coeffs)))
            single[idx] = single.get(idx, Fraction(0)) + math.prod(probs[c] for c in coeffs)
        pr_bad1 = sum(pr for idx, pr in single.items() if nu[idx] > n)
        for ell in (2, 3):
            print(f"  CBD_1 ell={ell}: Pr[nu(s)>n]={pr_bad1**ell} <= 2^-(n ell)={Fraction(1, 2**(n*ell))}: {pr_bad1**ell <= Fraction(1, 2**(n*ell))}")

if __name__ == "__main__":
    main()
```

### A.2 `required_bits.py` — Theorem B1 numbers with the $2^{-n\ell}$ term, integer $\alpha$, and the unconditioned-divergence check

```python
import sys, math
import numpy as np
sys.path.insert(0, ".")
from lab.rounding import cbd_noise, binary_noise, discrete_gaussian_noise, p_stay_vector
from lab.divergences import renyi_bits_single, optimal_renyi_search_loss, exact_neyman_pearson_q_lower

def theorem_b1_required(K, N, n, ell, noise, lam=128.0, alpha=None):
    ps = p_stay_vector(K, noise)
    eps_eff = 2.0 ** (-lam) - 2.0 ** (-n * ell)
    req = lambda a: (a / (a - 1.0)) * (-math.log2(eps_eff)) + N * renyi_bits_single(ps, a)
    if alpha is None:
        grid = 1.0 + np.logspace(-2, 2, 2000); vals = [req(a) for a in grid]
        i = int(np.argmin(vals)); return vals[i], float(grid[i])
    return req(alpha), alpha

n, ell, K = 256, 3, 8
for m_ring in (3, 6):
    N = n * m_ring
    for nz in [binary_noise(0.5), cbd_noise(1), cbd_noise(2), discrete_gaussian_noise(1.0, 4)]:
        ps = p_stay_vector(K, nz)
        r, a = theorem_b1_required(K, N, n, ell, nz)
        print(N, nz.name, f"alpha*={a:.2f} B1={r:.2f} NP={exact_neyman_pearson_q_lower(ps, N, 128.0):.2f}",
              [round(theorem_b1_required(K, N, n, ell, nz, alpha=float(ai))[0], 1) for ai in (2, 3, 4, 5, 6)])
    ps = p_stay_vector(K, cbd_noise(1))
    for a in (3.0, 4.44, 6.0):
        good = (a - 1) * N * renyi_bits_single(ps, a)
        worst = -n * ell + (a - 1) * N * renyi_bits_single(ps, float("inf"))
        print(f"  N={N} alpha={a}: log2 good={good:.1f} log2 worst-secret={worst:.1f}", "DOMINATES" if worst > good else "")
```

### A.3 `kmin_estimator.py` — required vs. actual across $K$ (core-SVP primal, calibrated)

```python
import sys, math
import numpy as np
sys.path.insert(0, ".")
from lab.rounding import cbd_noise, discrete_gaussian_noise, p_stay_vector
from lab.divergences import renyi_bits_single, bgm16_r2_upper_bound_bits

def delta(beta):
    return ((math.pi * beta) ** (1.0 / beta) * beta / (2 * math.pi * math.e)) ** (1.0 / (2 * (beta - 1)))

def primal_usvp_beta(n_s, q, sigma_e, sigma_s, m_max):
    zeta = sigma_e / sigma_s; best = None
    for m in list(range(max(50, n_s // 4), m_max + 1, 16)) + [m_max]:
        d = n_s + m + 1; logvol = (m * math.log(q) + n_s * math.log(zeta)) / d
        ok = lambda b: math.log(sigma_e) + 0.5 * math.log(b) <= (2 * b - d - 1) * math.log(delta(b)) + logvol
        lo, hi = 50, d - 1
        if not ok(hi): continue
        while lo < hi:
            mid = (lo + hi) // 2
            if ok(mid): hi = mid
            else: lo = mid + 1
        if best is None or lo < best[0]: best = (lo, m, d)
    return best

def required_bits(K, N, n, ell, noise, lam=128.0):
    ps = p_stay_vector(K, noise)
    if np.any(ps <= 0): return float("inf"), float("nan")
    eps_eff = 2.0 ** (-lam) - 2.0 ** (-n * ell)
    grid = 1.0 + np.logspace(-2, 2.5, 1500)
    vals = [(a / (a - 1)) * (-math.log2(eps_eff)) + N * renyi_bits_single(ps, a) for a in grid]
    i = int(np.argmin(vals)); return vals[i], float(grid[i])

if __name__ == "__main__":
    n, ell, N = 256, 3, 768
    print("Saber calib:", primal_usvp_beta(768, 8192, math.sqrt(63 / 12), math.sqrt(2), 768))  # (649, ...) -> 190 bits
    print("Kyber-768 calib:", primal_usvp_beta(768, 3329, 1.0, 1.0, 768))                      # (624, ...) -> 182 bits
    for K in (8, 16, 32, 64, 256, 4096):
        cands = [cbd_noise(e) for e in (1, 2, 3, 4)] + [discrete_gaussian_noise(s, max(2, int(math.ceil(8 * s))))
                 for s in (0.5, 0.75, 1, 1.5, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 100, 150, 200, 300) if s <= K]
        for nz in cands:
            if nz.max_abs >= K: continue
            req, a = required_bits(K, N, n, ell, nz)
            if not math.isfinite(req): continue
            b = primal_usvp_beta(n * ell, 1024 * K, nz.std, math.sqrt(2), N)
            print(K, nz.name, f"sigma={nz.std:.2f} Hinf={nz.min_entropy_bits:.2f} BGM={bgm16_r2_upper_bound_bits(K, nz.max_abs, N) + 256:.1f} "
                  f"B1={req:.1f} alpha*={a:.2f} beta={b[0]} actual={0.292 * b[0]:.1f} margin={0.292 * b[0] - req:+.1f}")
```

### A.4 `ell_scan_and_chistar.py` — rank frontier and constrained $\chi^*$

```python
import sys, math
import numpy as np
from scipy.optimize import minimize
sys.path.insert(0, ".")
from lab.rounding import cbd_noise, discrete_gaussian_noise, NoiseDist
from lab.divergences import renyi_bits_single
from kmin_estimator import primal_usvp_beta, required_bits   # A.3

def scan_ell():   # (ell = 7 at K = 8, 16 was run separately with the same code path)
    n = 256; Ks = [8, 16, 32, 64, 128, 256, 1024, 4096]
    for ell in (3, 4, 5, 6, 8, 12):
        N = d = n * ell; row = []
        for K in Ks:
            best = (-1e9, "")
            sigmas = [0.75 * 2 ** (i / 2) for i in range(0, 40) if 0.75 * 2 ** (i / 2) < K / 6]
            cands = [cbd_noise(e) for e in (1, 2, 3, 4) if e < K] + \
                    [discrete_gaussian_noise(s, min(K - 1, max(2, int(math.ceil(8 * s))))) for s in sigmas]
            for nz in cands:
                if nz.min_entropy_bits < 1.0 or nz.max_abs >= K: continue      # Phase 0 rule: H_inf >= 1
                req, a = required_bits(K, N, n, ell, nz)
                if not math.isfinite(req): continue
                b = primal_usvp_beta(d, 1024 * K, nz.std, math.sqrt(2), N)
                if b is None: continue
                mg = 0.292 * b[0] - req
                if mg > best[0]: best = (mg, nz.name, req, 0.292 * b[0])
            row.append(f"{best[0]:+7.1f} {best[1][:10]:<10}")
        print(ell, d, " | ".join(row))

def chi_star(K, B, h0, sigma0, N, n, ell, lam=128.0):
    support = np.arange(-B, B + 1)
    def unpack(x):
        p = np.zeros(2 * B + 1); p[B] = x[0]
        for j in range(1, B + 1): p[B - j] = p[B + j] = x[j]
        return p
    def pstay(p):
        out = np.zeros(K)
        for e, pr in zip(support, p):
            lo, hi = max(0, -e), min(K, K - e)
            if lo < hi: out[lo:hi] += pr
        return out
    eps_eff = 2.0 ** (-lam) - 2.0 ** (-n * ell); alphas = 1.0 + np.logspace(-1.5, 1.5, 60)
    def req(x):
        p = np.clip(unpack(x), 1e-15, 1); ps = pstay(p)
        if np.any(ps <= 0): return 1e6
        return min((a / (a - 1)) * (-math.log2(eps_eff)) + N * renyi_bits_single(ps, a) for a in alphas)
    cons = [{"type": "eq", "fun": lambda x: x[0] + 2 * np.sum(x[1:]) - 1},
            {"type": "ineq", "fun": lambda x: 2.0 ** (-h0) - np.max(x)},                               # H_inf >= h0
            {"type": "ineq", "fun": lambda x: 2 * np.sum((np.arange(1, B + 1) ** 2) * x[1:]) - sigma0 ** 2}]  # sigma >= sigma0
    best = None; rng = np.random.default_rng(7)
    for _ in range(6):
        x0 = rng.dirichlet(np.ones(B + 1)); x0 = x0 / (x0[0] + 2 * x0[1:].sum())
        r = minimize(req, x0, method="SLSQP", bounds=[(0, 1)] * (B + 1), constraints=cons, options={"ftol": 1e-10, "maxiter": 500})
        if r.success and (best is None or r.fun < best.fun): best = r
    if best is None: return None, float("nan")          # reported as ✗ in §2.4(b)
    p = np.clip(unpack(best.x), 0, 1); p /= p.sum()
    return p, best.fun
# driver: for K, B in ((8,3),(16,6),(32,10),(64,20)): for h0 in (1.0,1.5): for sigma0 in (0,1,1.5,2,3): chi_star(K,B,h0,sigma0,768,256,3)
```

### A.5 $M$-key penalty (inline one-liner used for §4.2)

```python
from lab.rounding import cbd_noise, p_stay_vector
from lab.divergences import optimal_renyi_search_loss
ps = p_stay_vector(8, cbd_noise(1))
for N in (768, 1536):
    for logM in (0, 10, 20, 30):
        print(N, logM, optimal_renyi_search_loss(ps, N, 128.0 + logM)[:2])
```
