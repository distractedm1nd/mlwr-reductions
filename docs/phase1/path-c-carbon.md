# Phase 1 Round 1 Memo (Gemini 4 Carbon): Path C (Lead) & Path A (Independent Cross-Check)

**Author:** Gemini 4 Carbon  
**Target Parameters:** $M$-key Kopis-768 / Saber-768 Module-LWR over $R_{2^{13}} = \mathbb{Z}_{8192}[x]/(x^{256}+1)$ ($n = 256$, $\ell = 3$, $d = n\ell = 768$, $q = 2^{13} = 8192$, $p = 2^{10} = 1024$, bin width $K = q/p = 8$, secret $s \leftarrow \text{CBD}_4^{3 \times 256}$, $N = 768 M$ rounded scalar coordinates across $M$ diversified public keys $(A_1, \mathsf{round}_p(A_1 s)), \dots, (A_M, \mathsf{round}_p(A_M s))$).  
**Grounding:** All numbers cross-checked against Phase 0 baselines (`docs/phase0-findings.md`, `docs/sota-baseline.md`) and `lab/` (`lab/schemes.py`, `lab/divergences.py`, `lab/power2_ring.py`, `lab/rounding.py`, `lab/barriers.py`, `lab/lattice_hardness.py`).

### Epistemic Status Legend
- **`[PROVED / VERIFIED]`**: Unconditional mathematical theorem or exact finite algebraic identity (Lean 4 formalizable; additionally verified by exact rational / exhaustive enumeration on small rings).
- **`[MEASURED]`**: Exact numerical divergence, entropy, or standard Core-SVP (`0.292 * beta` classical, `0.265 * beta` quantum) / hybrid-ISD cost computed via `lab/`.
- **`[CONJECTURE / BARRIER]`**: Cryptanalytic hardness assumption or structural impossibility barrier for a class of reductions.

---

## Section 1 (LEAD — Path C): Direct LWE-OD / Hint-MLWE $\to$ $M$-Key Kopis MLWR at $K = 8$

### 1.1 Exact Algebraic Identities & Zero-Loss Reductions at $K = 8$

We track both rounding conventions over $\mathbb{Z}_{8192} \to \mathbb{Z}_{1024}$ ($K = 8$):
$$\mathsf{round}_{\text{floor}}(x) = \left\lfloor \frac{x \bmod 8192}{8} \right\rfloor, \qquad \mathsf{round}_{\text{near}}(x) = \left\lfloor \frac{(x + 4) \bmod 8192}{8} \right\rfloor \bmod 1024.$$
Because $\mathsf{round}_{\text{near}}(x) = \mathsf{round}_{\text{floor}}((x + 4) \bmod 8192)$, shifting public outputs or LWE challenges by the public constant $+4$ gives a deterministic, measure-preserving bijection between the two conventions. Below we write formulas in floor coordinates $x = 8 y + r$ ($y = \lfloor x / 8 \rfloor \in \mathbb{Z}_{1024}$, $r = x \bmod 8 \in \{0, \dots, 7\}$); substituting $x \leftarrow (x + 4) \bmod 8192$ (so $r' = (x + 4) \bmod 8$ and centered rounding error $4 - r' \in \{-3, \dots, 4\}$) transfers every theorem verbatim to Kopis/Saber nearest rounding.

#### 1.1.1 Two-Way Sufficiency Isomorphism Between $M$-Key MLWR and Dithered MLWE-OD (`[PROVED / VERIFIED]`)

In Hoffmann–Méaux–Rossi–Standaert (**HMRS25**, ePrint `2025/2225`, PQCrypto 2026), **LWE with Output Dependencies (`LWE-OD`)** is parameterized by $q$ error distributions $(\chi_0, \dots, \chi_{q-1})$ over $\mathbb{Z}_q$, where a sample on vector $a$ with inner product $x = \langle a, s \rangle \bmod q$ receives error $e \leftarrow \chi_x$ and outputs $(a, (x + e) \bmod q)$.

Define the **uniform-dither LWE-OD error family** at bin width $K = 8$:
$$\chi^{\text{dither}}_x := U\big(\{-(x \bmod 8),\; 1 - (x \bmod 8),\; \dots,\; 7 - (x \bmod 8)\}\big) \qquad (x \in \mathbb{Z}_{8192}).$$

> **Theorem C.1 (`[PROVED / VERIFIED]` — Exact Two-Way Sufficiency Equivalence $\text{MLWR}_{K} \Longleftrightarrow \text{MLWE-OD}(\chi^{\text{dither}})$).**  
> For *any* ring $R_q$ with $p \mid q$ and $K = q/p$, *any* module rank $\ell$, *any* secret distribution $\chi_s$, and *any* key multiplicity $M \ge 1$ ($N = n \ell M$ scalar coordinates), consider the two randomized $O(N)$-time maps acting coordinate-wise on $y \in \mathbb{Z}_p^N$ and $b \in \mathbb{Z}_q^N$:
> $$\Phi_{\text{dither}}(A, y) := (A,\; K y + u \bmod q) \quad \text{with } u \leftarrow U(\{0, \dots, K-1\}^N), \qquad \Psi_{\text{floor}}(A, b) := (A,\; \lfloor b / K \rfloor).$$
> Then:
> 1. **Exact Real-Mode Equivalence:** For *every* fixed $(A, s) \in (R_q^{\ell \times \ell})^M \times R_q^\ell$ — including on the local-ring bad secret event $s \in \mathfrak{m}^\ell$ (`Finding 4`) — $\Phi_{\text{dither}}(A, \lfloor A s / K \rfloor)$ is distributed *identically* ($\text{TV} = 0$, $D_\infty = 0$) to $\text{MLWE-OD}(\chi^{\text{dither}})$, and $\Psi_{\text{floor}}(A, A s + e)$ with $e_i \leftarrow \chi^{\text{dither}}_{(A s)_i}$ equals $(A, \lfloor A s / K \rfloor)$ *deterministically with probability $1$*.
> 2. **Exact Null-Mode Equivalence:** $\Phi_{\text{dither}}(A, U(\mathbb{Z}_p^N)) \equiv (A, U(\mathbb{Z}_q^N))$ and $\Psi_{\text{floor}}(A, U(\mathbb{Z}_q^N)) \equiv (A, U(\mathbb{Z}_p^N))$ identically ($\text{TV} = 0$).
> 3. **Zero Multi-Key Loss:** For every adversary $\mathcal{A}$ (Search or Decision) and every $M \ge 1$,
>    $$\mathsf{Adv}^{\text{search/dec}}_{M\text{-MLWR}}(\mathcal{A}) \;=\; \mathsf{Adv}^{\text{search/dec}}_{M\text{-MLWE-OD}(\chi^{\text{dither}})}(\mathcal{A}')$$
>    with *zero* multiplicative or additive security loss ($1\times$ tightness, independent of $M$).

*Proof.* Write $x_i = (A s)_i \bmod q = K y_i + r_i$ with $y_i = \lfloor x_i / K \rfloor \in \{0, \dots, p-1\}$ and $r_i = x_i \bmod K \in \{0, \dots, K-1\}$. Under $\Phi_{\text{dither}}$, $K y_i + u_i = (x_i - r_i) + u_i = x_i + (u_i - r_i)$, and as $u_i \sim U(\{0, \dots, K-1\})$, $e_i := u_i - r_i$ is distributed identically to $\chi^{\text{dither}}_{x_i}$. Conversely, for every $e_i \in \mathrm{supp}(\chi^{\text{dither}}_{x_i}) = \{-r_i, \dots, K - 1 - r_i\}$, we have $0 \le r_i + e_i \le K - 1$, so $\lfloor (K y_i + r_i + e_i) / K \rfloor = y_i$ holds pointwise with probability $1$. Null uniformity follows immediately from the Euclidean division bijection $\mathbb{Z}_p \times \mathbb{Z}_K \xrightarrow{\sim} \mathbb{Z}_q$, $(y, u) \mapsto K y + u$. $\square$

*(Lean 4 note: Theorem C.1 requires only `Nat.div_add_mod` and bijection of `(y, u) ↦ K * y + u` on `Fin p × Fin K ≃ Fin (K * p)`, completely bypassing ring-LHL or prime-$q$ assumptions.)*

#### 1.1.2 Converse Direction: Transforming Standard MLWE + Hints into Exact $M$-Key MLWR at $K = 8$ (`[PROVED / VERIFIED]`)

Now start from a **standard (output-independent) $M$-key MLWE** instance $(A_k, b_k = A_k s + e_k \bmod 8192)_{k=1}^M$ with $e_k \leftarrow \chi^{768}$, augmented with a per-coordinate hint $h_i = h(x_i, e_i)$ where $x_i = (A_k s)_i \bmod 8192$:

1. **Full Intra-Bin Offset Hint $h^{\text{mod}}_i := x_i \bmod 8 \in \{0, \dots, 7\}$ ($3$ bits/coord):**  
   Subtracting $h^{\text{mod}}_i$ yields $b_i - h^{\text{mod}}_i \equiv 8 y_i + e_i \pmod{8192}$. Applying nearest-multiple-of-$8$ rounding $\tilde{y}_i := \lfloor ((b_i - h^{\text{mod}}_i + 4) \bmod 8192) / 8 \rfloor \bmod 1024$ recovers $y_i = \lfloor x_i / 8 \rfloor$ **deterministically** whenever $e_i \in \{-4, \dots, 3\}$, and with exact coordinate probability $p_{\text{win}}(\chi) := \Pr_{e \sim \chi}[(e + 4) \bmod 8192 \in \{0, \dots, 7\}]$ in general. (As proved in Theorem C.3 below, this hint **vacuously breaks** the source problem for *every* $\chi$.)

2. **Minimal Exact Deterministic Hint — The Signed Bin-Carry $c_i \in \mathbb{Z}$ (`[PROVED / VERIFIED]`):**  
   Write $x_i = 8 y_i + r_i$ ($r_i = x_i \bmod 8$). Euclidean division of $r_i + e_i \in \mathbb{Z}$ by $8$ gives:
   $$r_i + e_i = 8 c_i + z_i, \qquad c_i := \left\lfloor \frac{(x_i \bmod 8) + e_i}{8} \right\rfloor \in \mathbb{Z}, \qquad z_i := (r_i + e_i) \bmod 8 = b_i \bmod 8.$$
   Therefore $\lfloor b_i / 8 \rfloor \equiv y_i + c_i \pmod{1024}$, yielding the **exact deterministic MLWR reconstruction**:
   $$\mathcal{T}_{\text{carry}}(A, b, c) := \big(A,\; (\lfloor b / 8 \rfloor - c) \bmod 1024\big) \;=\; (A,\; \lfloor A s / 8 \rfloor) \quad \text{with probability } 1!$$

> **Theorem C.2 (`[PROVED / VERIFIED]` — Minimality of Signed Carry & Exact Equivalence of 1-Bit Border-Crossing for $B \le 4$).**  
> 1. **Minimality:** Any deterministic function $f(b_i, h_i)$ satisfying $f((x_i + e_i) \bmod 8192,\; h_i) = \lfloor x_i / 8 \rfloor$ must uniquely determine $c_i = (\lfloor b_i / 8 \rfloor - \lfloor x_i / 8 \rfloor) \bmod 1024$. Thus $H(h_i \mid b_i) \ge H(c_i \mid b_i \bmod 8)$, with equality iff $h_i$ is a conditional bijection of $c_i$ given $b_i \bmod 8$.
> 2. **1-Bit Unsigned Crossing Equivalence for $\max |e| \le 4$:** Let $h^{\text{cross}}_i := \mathbf{1}[c_i \ne 0] \in \{0, 1\}$ be the unsigned border-crossing bit. Whenever $\mathrm{supp}(\chi) \subseteq \{-4, \dots, +4\}$ (covering `Bin(0.5)`, `CBD_1`, `CBD_2`, `CBD_3`, and `CBD_4`!), upward crossings ($c_i = +1 \implies r_i + e_i \in \{8, 9, 10, 11\}$) produce $b_i \bmod 8 \in \{0, 1, 2, 3\}$, whereas downward crossings ($c_i = -1 \implies r_i + e_i \in \{-4, -3, -2, -1\}$) produce $b_i \bmod 8 \in \{4, 5, 6, 7\}$. Because $\{0, 1, 2, 3\} \cap \{4, 5, 6, 7\} = \emptyset$, $(b_i \bmod 8,\; h^{\text{cross}}_i)$ **deterministically recovers the signed carry**:
>    $$c_i \;=\; h^{\text{cross}}_i \cdot \big(\mathbf{1}[(b_i \bmod 8) < 4] - \mathbf{1}[(b_i \bmod 8) \ge 4]\big), \qquad H(c_i \mid b_i \bmod 8, h^{\text{cross}}_i) = 0.$$
>    For $|e_i| \ge 5$ (e.g. $D_{\mathbb{Z}, \sigma}$), upward and downward residues overlap mod $8$, so the signed integer carry $c_i \in \mathbb{Z}$ is strictly necessary.
> 3. **Null-Mode Simulability (Decision Reduction):** For $u \sim U(\mathbb{Z}_{8192})$, write $u = 8 u_{\text{hi}} + u_{\text{lo}}$ ($u_{\text{hi}} \sim U(\mathbb{Z}_{1024})$ independent of $u_{\text{lo}} \sim U(\mathbb{Z}_8)$). Sampling null hints $c^{\text{null}}_i \leftarrow P_{c \mid b \bmod 8}(\cdot \mid u_{\text{lo}, i})$ depends only on $u_{\text{lo}, i}$, so $(u_{\text{hi}, i} - c^{\text{null}}_i) \bmod 1024 \sim U(\mathbb{Z}_{1024})$ exactly ($\text{TV} = 0$).

---

### 1.2 Exact Hint-Entropy Budgets Across $N = 768 M$ (`[PROVED / MEASURED]`)

Because the adversary and reduction already observe $z_i = b_i \bmod 8$, the **true net hint rate** required to close MLWE $\to$ exact MLWR at $K = 8$ is the conditional entropy $H(c_i \mid b_i \bmod 8)$ (with unconditional $H(c_i)$ as the naive unconditioned compression rate).

- **Exact closed form for `Bin(0.5)` (`[PROVED / VERIFIED]`):** Here $e_i \in \{0, 1\}$, so $c_i = \mathbf{1}[r_i = 7 \land e_i = 1] \sim \mathrm{Bernoulli}(1/16)$. Unconditionally, $H(c_i) = h_2(1/16) \approx 0.33729$ bits and $H_\infty(c_i) = -\log_2(15/16) \approx 0.09311$ bits. Conditioned on $b_i \bmod 8$: whenever $b_i \bmod 8 \in \{1, \dots, 7\}$ (prob $7/8$), $c_i = 0$ deterministically ($0$ bits!); only when $b_i \bmod 8 = 0$ (prob $1/8$) is $c_i \sim \mathrm{Bernoulli}(1/2)$ ($1$ bit!). Thus:
  $$H(c_i \mid b_i \bmod 8) = \frac{1}{8} \cdot 1 + \frac{7}{8} \cdot 0 = \mathbf{0.12500\text{ bits/coord}}, \qquad \tilde{H}_\infty(c_i \mid b_i \bmod 8) = -\log_2\!\left(\frac{7}{8}\cdot 1 + \frac{1}{8}\cdot \frac{1}{2}\right) = -\log_2\!\left(\frac{15}{16}\right) \approx \mathbf{0.09311\text{ bits/coord}}.$$
- **Local-ring regularity check (`[PROVED / VERIFIED]`):** By Phase 0 Finding 4, on the good secret event $s \notin \mathfrak{m}^3$ (exact probability $1 - 2^{-3} = 7/8 = 87.5\%$ for Kopis-768 `CBD_4`), $\langle a, s \rangle \bmod 8$ is *identically* uniform on $\mathbb{Z}_8^{256}$ ($\text{TV} = 0$), so the per-ring-sample hint entropy equals $256 \times$ the single-coordinate figures below with zero approximation error. Even on $s \in \mathfrak{m}^3 \setminus 2\mathfrak{m}^3$, parity restriction to $\{\sum r_i \equiv 0 \pmod 2\}$ perturbs the $256$-coordinate block entropy by $\le 1$ bit total ($< 0.004$ bits/coord).

#### Table 1A — Per-Coordinate Hint Entropies at $K = 8$ (`[MEASURED]`)

| Source MLWE Noise $\chi$ | Hint Class | Uncond. Shannon $H(h)$ (bits/coord) | Net Cond. Shannon $H(h \mid b \bmod 8)$ (bits/coord) | Uncond. Min-Ent. $H_\infty(h)$ (bits/coord) | Avg. Cond. Min-Ent. $\tilde{H}_\infty(h \mid b \bmod 8)$ (bits/coord) | $1$-Bit $h^{\text{cross}}$ Suffices? |
|---|---|---:|---:|---:|---:|---|
| *Any* $\chi$ | Full $h = (A s) \bmod 8$ | `3.0000` | *($\le 3.0000$)* | `3.0000` | *($\le 3.0000$)* | N/A (3-bit) |
| `Bin(0.5)` | Carry $c = \lfloor(r+e)/8\rfloor$ | `0.3373` | **`0.1250`** | `0.0931` | **`0.0931`** | **Yes** (`exact`) |
| `CBD_1` (`Tern(0.5)`) | Carry $c = \lfloor(r+e)/8\rfloor$ | `0.3998` | **`0.2028`** | `0.0931` | **`0.0931`** | **Yes** (`exact`) |
| `CBD_2` | Carry $c = \lfloor(r+e)/8\rfloor$ | `0.5426` | **`0.3083`** | `0.1420` | **`0.1420`** | **Yes** (`exact`) |
| `CBD_4` | Carry $c = \lfloor(r+e)/8\rfloor$ | `0.7123` | **`0.4495`** | `0.2121` | **`0.2121`** | **Yes** (`exact`) |
| `D_Z(s=1.0)` | Carry $c = \lfloor(r+e)/8\rfloor$ | `0.5306` | **`0.3119`** | `0.1376` | **`0.1376`** | No ($|e|>4$ tail) |
| `D_Z(s=2.0)` | Carry $c = \lfloor(r+e)/8\rfloor$ | `0.9076` | **`0.6444`** | `0.3134` | **`0.3134`** | No |
| `D_Z(s=3.2)` | Carry $c = \lfloor(r+e)/8\rfloor$ | `1.2276` | **`1.0230`** | `0.5459` | **`0.5459`** | No |
| `D_Z(s=8.0)` | Carry $c = \lfloor(r+e)/8\rfloor$ | `2.1567` | **`2.1040`** | `1.4377` | **`1.4377`** | No |

#### Table 1B — Total Carry-Hint Entropy Across $N = 768 M$ Coordinates vs. Kopis-768 Secret Entropy (`[MEASURED]`)

*(Reference: Kopis-768 secret $s \leftarrow \text{CBD}_4^{768}$ has total Shannon entropy **$H(s) = 1953.94$ bits** and total min-entropy **$H_\infty(s) = 1436.71$ bits**.)*

| Noise $\chi$ | Metric | $M = 1$ ($N = 768$) | $M = 2^{10}$ ($N = 786{,}432$) | $M = 2^{20}$ ($N = 8.053 \times 10^8$) | $M = 2^{30}$ ($N = 8.246 \times 10^{11}$) |
|---|---|---:|---:|---:|---:|
| `Bin(0.5)` | Net $N \cdot H(c \mid b\bmod 8)$ | **96.0 bits** | 98,304 bits | $1.007 \times 10^8$ bits | $1.031 \times 10^{11}$ bits |
| | Uncond. $N \cdot H(c)$ | 259.0 bits | 265,256 bits | $2.716 \times 10^8$ bits | $2.781 \times 10^{11}$ bits |
| | Min-Ent. $N \cdot \tilde{H}_\infty(c \mid b\bmod 8)$ | **71.5 bits** | 73,224 bits | $7.498 \times 10^7$ bits | $7.678 \times 10^{10}$ bits |
| `CBD_1` | Net $N \cdot H(c \mid b\bmod 8)$ | **155.8 bits** | 159,504 bits | $1.633 \times 10^8$ bits | $1.673 \times 10^{11}$ bits |
| | Uncond. $N \cdot H(c)$ | 307.0 bits | 314,408 bits | $3.220 \times 10^8$ bits | $3.297 \times 10^{11}$ bits |
| | Min-Ent. $N \cdot \tilde{H}_\infty(c \mid b\bmod 8)$ | **71.5 bits** | 73,224 bits | $7.498 \times 10^7$ bits | $7.678 \times 10^{10}$ bits |
| `CBD_2` | Net $N \cdot H(c \mid b\bmod 8)$ | **236.8 bits** | 242,482 bits | $2.483 \times 10^8$ bits | $2.543 \times 10^{11}$ bits |
| | Min-Ent. $N \cdot \tilde{H}_\infty(c \mid b\bmod 8)$ | **109.1 bits** | 111,682 bits | $1.144 \times 10^8$ bits | $1.171 \times 10^{11}$ bits |
| `CBD_4` | Net $N \cdot H(c \mid b\bmod 8)$ | **345.2 bits** | 353,473 bits | $3.620 \times 10^8$ bits | $3.706 \times 10^{11}$ bits |
| | Min-Ent. $N \cdot \tilde{H}_\infty(c \mid b\bmod 8)$ | **162.9 bits** | 166,772 bits | $1.708 \times 10^8$ bits | $1.749 \times 10^{11}$ bits |
| `D_Z(s=2.0)` | Net $N \cdot H(c \mid b\bmod 8)$ | **494.9 bits** | 506,749 bits | $5.189 \times 10^8$ bits | $5.314 \times 10^{11}$ bits |
| | Min-Ent. $N \cdot \tilde{H}_\infty(c \mid b\bmod 8)$ | **240.7 bits** | 246,459 bits | $2.524 \times 10^8$ bits | $2.584 \times 10^{11}$ bits |
| `D_Z(s=3.2)` | Net $N \cdot H(c \mid b\bmod 8)$ | **785.7 bits** | 804,520 bits | $8.238 \times 10^8$ bits | $8.436 \times 10^{11}$ bits |
| | Min-Ent. $N \cdot \tilde{H}_\infty(c \mid b\bmod 8)$ | **419.3 bits** | 429,340 bits | $4.396 \times 10^8$ bits | $4.502 \times 10^{11}$ bits |

> [!IMPORTANT]
> **Why $10^{11}$ bits of carry-hint entropy at $M = 2^{30}$ does NOT automatically contradict $H(s) = 1953.9$ bits — and when it DOES kill security:**  
> Almost all of $N \cdot H(c \mid b \bmod 8)$ is entropy of the $N$ *fresh per-sample LWE errors* $e_1, \dots, e_N$, whereas the mutual information with $s$ is always capped by $I(s ; b, c \mid A) \le H(s) = 1953.94$ bits (indeed, even *hint-free* $1$-key Kopis-768 MLWR outputs $768 \times 10 = 7680 > 1953.94$ bits, so $s$ is already information-theoretically unique at $M = 1$!). Security for $M \ge 1$ is purely **computational** — and as shown in §1.3–1.4, $M$-key reuse computationally destroys *every* bounded-noise Carry-Hint MLWE instance once $M \ge 1/p_{\text{edge}}$, while leaving untruncated Gaussian Carry-Hint MLWE computationally hard only because raw $M$-key MLWR itself is hard.

---

### 1.3 How $M$-Key Reuse Interacts With Reductions, RSR, & HMRS25 (`2025/2225`)

#### 1.3.1 Exponential-in-$M$ Divergence Blowup vs. Single-Secret RSR Obstruction (`[PROVED / MEASURED]`)

It is vital not to confuse **$M$-user multi-instance LWR** ($M$ independent secrets $s_1, \dots, s_M$) with **Kopis/Xiphos $M$-key diversified public keys** (**one secret $s \in R_{8192}^3$** reused across $M$ matrices $A_1, \dots, A_M$, i.e., a single-secret MLWR instance with $3M$ ring samples and $N = 768 M$ rounded coordinates):

1. **Hint-Free Direct Rounding Loses $\Theta(M)$ *Bits* (Exponential $2^{\Theta(M)}$ Factor, NOT a Factor-$M$ Polynomial Loss!):**  
   An $M$-key Search-MLWR solver $\mathcal{A}$ receives all $M$ public keys $((A_1, y_1), \dots, (A_M, y_M))$ *simultaneously* before outputting $s$ (e.g., via cross-key BKW, dual-lattice combining, or algebraic elimination). Thus direct rounding must keep the joint $N = 768 M$-coordinate output distribution close in Rényi divergence. As $M$ grows, optimal $\alpha^*(M) \to 1^+$ approaches the KL floor $768 M \cdot D_{\text{KL}}(\text{LWR} \| \text{rLWE})$:
   - `CBD_1` ($D_{\text{KL},1} = 0.10376$ bits/coord): Required Search-MLWE hardness explodes from **`278.7` bits** ($M = 1, \alpha^* = 4.44$) $\to$ **`83,856.8` bits** ($M = 2^{10}, \alpha^* = 1.12$) $\to$ **`8.363 × 10^7` bits** ($M = 2^{20}$) $\to$ **`8.557 × 10^{10}` bits** ($M = 2^{30}$).
   - `CBD_2` ($D_{\text{KL},1} = 0.15842$ bits/coord): **`337.7` bits** ($M = 1$) $\to$ **`127,365.8` bits** ($M = 2^{10}$) $\to$ **`1.277 × 10^8` bits** ($M = 2^{20}$) $\to$ **`1.306 × 10^{11}` bits** ($M = 2^{30}$).
2. **Why Random Self-Reducibility (RSR) Cannot Avoid Losing $\Theta(M)$ Bits Here (`[PROVED / VERIFIED]`):**  
   Standard LWE RSR shifts the secret $s \mapsto s + \Delta s_k$ independently per batch, which turns a single-secret $M$-key query into $M$ *independent* secrets $s_1, \dots, s_M$ — invalidating any $M$-key solver $\mathcal{A}$ that relies on secret equality across keys. Conversely, left-multiplying rounded samples $(A_k, y_k)$ by short matrices $R_k$ to generate fresh keys from a single $1$-key MLWR sample multiplies the deterministic rounding error $e_{\text{round}} \in \{-4, \dots, 3\}^{768}$ by $R_k$, blowing up the error norm out of the width-$8$ bin.
3. **Why Exact LWE-OD (`Theorem C.1`) and Exact Carry-Hint MLWE (`Theorem C.2`) Have *Zero* Loss ($1\times$, Not Even Factor-$M$):**  
   Because $\Psi_{\text{floor}}$ and $\mathcal{T}_{\text{carry}}$ map all $M$ keys simultaneously with $\text{TV} = 0$ and $D_\infty = 0$ in both real and null modes, no hybrid over $k = 1 \dots M$ is needed. The entire burden shifts from reduction loss to **source-problem survival at $N = 768 M$ samples** — including **Arora–Ge algebraic attacks** on narrow-support LWE noise:

| Distribution ($d = 768$) | Error Polynomial Degree $D$ | Monomials $\binom{768 + D}{D}$ | $M$ Keys to Saturate Linearization | Survives $M = 2^{20}, 2^{30}$? |
|---|---:|---:|---:|---|
| `Bin(0.5)` MLWE ($e \in \{0,1\}$) | $2$ | $2.961 \times 10^5$ ($2^{18.18}$) | **$M \approx 386 < 2^{10}$** | **NO** (poly-time Arora–Ge break!) |
| `CBD_1` MLWE ($e \in \{-1,0,1\}$) | $3$ | $7.609 \times 10^7$ ($2^{26.18}$) | **$M \approx 9.91 \times 10^4 < 2^{17}$** | **NO** ($\sim 2^{63}$–$2^{78}$ linear algebra!) |
| `CBD_2` MLWE ($|e| \le 2$) | $5$ | $2.270 \times 10^{12}$ ($2^{41.05}$) | $M \approx 2.96 \times 10^9 > 2^{31}$ | Yes (underdetermined at $M \le 2^{30}$) |
| **Raw Kopis-768 MLWR ($K = 8$)** | **$8$** | **$3.145 \times 10^{18}$ ($2^{61.45}$)** | **$M \approx 4.10 \times 10^{15} \approx 2^{51.9}$** | **YES** (immune at $M = 2^{30}$; Core-SVP `189.5`b) |

#### 1.3.2 Exact Comparison With HMRS25 (`2025/2225`) $\text{LWE} \to q\text{LWE} \to \text{LWE-OD}$ (`[PROVED / VERIFIED]`)

HMRS25 decomposes $\text{LWE} \to \text{LWE-OD}$ into two steps via the intermediate multi-distribution problem **`qLWE`** (where $A \leftarrow \mathbb{Z}_q^{m q \times d}$ and $\vec{e} \leftarrow (\chi_0 \times \dots \times \chi_{q-1})^m$, so the error distribution index $j$ is **publicly fixed by the row slot**, *independent* of $\langle a_i, s \rangle$):
- **HMRS25 Theorem 2 ($\text{LWE} \to q\text{LWE}$):** Floods/convolves a base LWE noise $\chi_{\text{base}}$ with known slot-dependent offsets $\tilde{\chi}_j$ so $\chi_{\text{base}} * \tilde{\chi}_j \approx \chi_j$. For dithered LWR ($\chi_r = U(\{-r, \dots, 7 - r\})$, periodic mod $K = 8$), exact deconvolution $\chi_{\text{base}} * \tilde{\chi}_r = \chi^{\text{dither}}_r$ is possible iff $\chi_{\text{base}} = U(\{0, \dots, L-1\})$ with $L \mid 8$ (e.g. $L = 8$, where $\tilde{\chi}_r = \delta_{-r}$ is a deterministic shift). Thus **`8-LWE` is tightly implied by uniform-$[0,7]$ LWE**!
- **HMRS25 Theorem 3 ($q\text{LWE} \to \text{LWE-OD}$ Simulator) — Where $K = 8$ Hits the Exact Same Wall as AKPW13 / BGM+16:**  
  In `8-LWE`, the simulator receives a sample $(a, \langle a, s \rangle + e)$ whose error was drawn from $\chi_r$, **but $\langle a, s \rangle \bmod 8$ is uniform on $\{0, \dots, 7\}$, NOT equal to $r$**! To route slot $r$ onto a vector $a$ genuinely satisfying $\langle a, s \rangle \bmod 8 = r$ *without knowing $s$*, the HMRS25 simulator must replace uniform $A$ by a **lossy/simulated matrix** $A = B C + E_{\text{sim}}$ (guessing/programming $C s$ so $B(C s) \bmod 8$ targets $r$) and hope the unknown perturbation $E_{\text{sim}} s$ does not shift $\langle a, s \rangle \bmod 8$ away from $r$. At Kopis-768 ($K = 8, d = 768, \sigma_s = \sqrt{2}$), this fails twice over:
  1. **Inner-Product Wrap-Around Wall:** Even for the narrowest possible simulator noise ($\sigma_{e_{\text{sim}}} = 0.5$), $\mathrm{std}(\langle e_{\text{sim}}, s \rangle) = \sqrt{768 \cdot 0.25 \cdot 2} = \sqrt{384} \approx \mathbf{19.60 \gg K = 8}$, completely scrambling $\langle a, s \rangle \bmod 8$ across all $8$ residues!
  2. **Secret-Entropy / LHL Wall (`Phase 0 Finding 5`):** Conditioning on $C s \in R_{8192}^k$ even at rank $k = 1$ consumes $256 \times 13 = 3328$ bits against $H_\infty(s) = 1436.71$ bits, leaving **$-1891.3$ bits** before border leakage (**$-2660$ bits** total).  
  **Verdict:** HMRS25's `qLWE -> LWE-OD` step does **not** bypass BGM+16 at $K = 8$; specialized to LWR, it encounters the identical modulus-to-noise ratio and lossy secret-entropy walls.

---

### 1.4 Brutal Non-Tautologicality Audit (`[PROVED / VERIFIED]` + `[MEASURED]`)

We prove three sharp theorems auditing every candidate hint and output-dependency class at $K = 8$.

#### 1.4.1 Universal Vacuity of $h = (A s) \bmod 8$ Across All Noise Distributions (`[PROVED / VERIFIED]`)

> **Theorem C.3 (`[PROVED / VERIFIED]` — Universal Vacuity of the 3-Bit Modular Hint $h = (A s) \bmod 8$).**  
> Let $\chi$ be *any* error distribution on $\mathbb{Z}$, and consider source problem $\text{Hint-MLWE}(h = A s \bmod 8)$ on Kopis-768 ($d = 768, q = 8192, K = 8, N = 768 M$). Let $\tilde{y}_i := \lfloor ((b_i - h_i + 4) \bmod 8192)/8 \rfloor$ and $\tilde{x}_i := 8 \tilde{y}_i + h_i \in \mathbb{Z}_{8192}$. Then:
> 1. **Exact Event Identity:** On every coordinate $i \in \{1, \dots, N\}$,
>    $$\big\{\tilde{y}_i = \lfloor (A s)_i / 8 \rfloor\big\} \;=\; \big\{\tilde{x}_i \equiv (A s)_i \pmod{8192}\big\},$$
>    both occurring independently with probability $p_{\text{win}}(\chi) := \Pr_{e \sim \chi}[(e + 4) \bmod 8192 \in \{0, \dots, 7\}]$.
> 2. **Strict Security Deficit for All $\chi$ and All $M \ge 1$:** Because $p_{\text{stay}}(r) = p_{\text{win}}$ is constant across $r \in \mathbb{Z}_8$, even the **information-theoretically optimal Neyman–Pearson** reduction to $M$-key Search-MLWR ($\lambda_{\text{MLWR}} = 128$) requires source hardness
>    $$\lambda_{\text{req}}(M) \;=\; 128 + 768 M \cdot \big(-\log_2 p_{\text{win}}(\chi)\big)\text{ bits}.$$
>    Meanwhile, an attacker against $(A, b, h)$ receives $N = 768 M$ equations over $\mathbb{Z}_{8192}$ of which an i.i.d. fraction $p_{\text{win}}(\chi)$ are **100% noiseless** ($\tilde{x}_i \equiv (A s)_i \pmod{8192}$), so pure $768$-equation Information-Set Decoding / Gaussian elimination breaks the source problem in at most $\lambda_{\text{actual}}(M) \le 768 (-\log_2 p_{\text{win}}(\chi)) + O(\log d)$ bits (and strictly faster via hybrid lattice+ISD!). Hence $\lambda_{\text{req}}(M) > \lambda_{\text{actual}}(M)$ by **$\ge +127$ to $+2170$ bits** across *every* $\chi$:

| Source Noise $\chi$ | $p_{\text{win}}(\chi)$ | Required Source $\lambda_{\text{req}}(M=1)$ | Actual Source Hardness $\lambda_{\text{actual}}(M=1)$ | Vacuity Deficit ($M=1$) |
|---|---:|---:|---:|---:|
| `Bin(0.5)`, `CBD_1`..`CBD_3` | `1.00000` | `128.0` bits | **`0.0` bits** (instant Gaussian elim.!) | **`+128.0` bits (BROKEN)** |
| `D_Z(s=1.0)` | `0.99986` | `128.2` bits | **`0.7` bits** (hybrid-ISD) | **`+127.4` bits (BROKEN)** |
| `D_Z(s=2.0)` | `0.95002` | `184.8` bits | **`48.2` bits** (hybrid-ISD) | **`+136.6` bits (BROKEN)** |
| `D_Z(s=3.2)` | `0.78498` | `396.2` bits | **`198.6` bits** (Core-SVP / ISD) | **`+197.7` bits (VACUOUS)** |
| `D_Z(s=6.4)` | `0.46719` | `971.2` bits | **`216.4` bits** (hybrid-ISD) | **`+754.8` bits (VACUOUS)** |
| `D_Z(s=12.8)` | `0.24522` | `1685.4` bits | **`238.6` bits** (hybrid-ISD) | **`+1446.8` bits (VACUOUS)** |

#### 1.4.2 The Carry-Hint Bijection & Known-Location Corner Break for Bounded Noise (`[PROVED / VERIFIED]`)

What about the much tinier ($0.125$–$0.450$ bits/coord) carry hint $c_i = \lfloor ((x_i \bmod 8) + e_i) / 8 \rfloor$? We uncover an exact algebraic bijection that completely exposes its hidden structure:

> **Theorem C.4 (`[PROVED / VERIFIED]` — Carry-Hint Decomposition & Known-Location $M$-Key Corner Attack).**  
> 1. **Exact Bijection:** On every coordinate, the map $(b_i, c_i) \mapsto \big(y_i := (\lfloor b_i / 8 \rfloor - c_i) \bmod 1024,\;\; w_i := 8 c_i + (b_i \bmod 8)\big)$ is a **deterministic bijection** with inverse $(y_i, w_i) \mapsto \big((8 y_i + w_i) \bmod 8192,\; \lfloor w_i / 8 \rfloor\big)$, yielding
>    $$(A,\; b = A s + e \bmod 8192,\; c) \;\Longleftrightarrow\; \Big(A,\;\; \underbrace{\lfloor A s / 8 \rfloor}_{\text{exact MLWR!}},\;\; \underbrace{((A s) \bmod 8) + e}_{\text{unwrapped integer sum } w \in \mathbb{Z}^N}\Big).$$
> 2. **Known-Location Noiseless Equations for Bounded Noise:** Suppose $\chi$ has bounded support $\{-B_{\min}, \dots, B_{\max}\}$. Whenever an observed coordinate satisfies $w_i = -B_{\min}$ (forcing $r_i = 0, e_i = -B_{\min}$) or $w_i = 7 + B_{\max}$ (forcing $r_i = 7, e_i = B_{\max}$), **the attacker directly observes $w_i$ and obtains a 100% certified, known-location noiseless linear equation** $(A s)_i = 8 y_i + r_i \pmod{8192}$ with *zero subset-guessing cost*! This occurs at per-coordinate rate
>    $$p_{\text{edge}}(\chi) \;=\; \frac{\chi(-B_{\min}) + \chi(B_{\max})}{8}.$$
>    Across $M$ reused-secret Kopis-768 keys ($N = 768 M$ coordinates, $d = 768$ unknowns), once **$M \ge M_{\text{break}} \approx 1.3 / p_{\text{edge}}(\chi)$**, the attacker simply filters the $768 M \cdot p_{\text{edge}} \gtrsim 1000$ certified noiseless coordinates and recovers $s$ in **polynomial time via Gaussian elimination / HNF over $\mathbb{Z}_{8192}$**:
>    - `Bin(0.5)`: $p_{\text{edge}} = 1/8 = 12.5\% \implies$ **broken at $M \approx 11$ keys**!
>    - `CBD_1`: $p_{\text{edge}} = 1/16 = 6.25\% \implies$ **broken at $M \approx 21$ keys**!
>    - `CBD_2`: $p_{\text{edge}} = 1/64 = 1.56\% \implies$ **broken at $M \approx 84$ keys**!
>    - `CBD_4`: $p_{\text{edge}} = 1/1024 = 0.098\% \implies$ **broken at $M \approx 1350 \approx 2^{10.4}$ keys**!

#### 1.4.3 The Master Path C Sandwich / No-Free-Lunch Trichotomy (`[PROVED / VERIFIED]`)

What if we eliminate finite-support corners by choosing **untruncated discrete Gaussian** $e \leftarrow D_{\mathbb{Z}, \sigma}$ ($\sigma \in [2.0, 8.0]$, so $\Pr[|e| \ge 12\sigma] < 2^{-128}$ and zero corners occur even at $M = 2^{30}$)? Then Carry-Hint MLWE *is* genuinely $> 178$-bit Core-SVP hard across all $M \le 2^{30}$ **and** reduces with $0$ loss to $M$-key Kopis-768 MLWR! Does that give a non-tautological hardness foundation for Kopis-768 MLWR? **Brutally honestly: NO.**

> **Theorem C.5 (`[PROVED / VERIFIED]` — The Path C Sufficiency & Data-Processing Trichotomy at $K = 8$).**  
> Let $X$ be *any* candidate source problem with samples $\mathcal{I}_X \sim \mathcal{P}_{A, s}$ admitting an efficient $A$-preserving map $\mathcal{T}(\mathcal{I}_X) = (A, \lfloor A s / 8 \rfloor)$ (exact reduction $X \to M\text{-key MLWR}_{K=8}$). Decompose secret mutual information by the chain rule:
> $$I(s ; \mathcal{I}_X \mid A) \;=\; I\big(s ; \lfloor A s / 8 \rfloor \mid A\big) \;+\; \underbrace{I\big(s ; \mathcal{I}_X \mid A, \lfloor A s / 8 \rfloor\big)}_{\Delta I_{\text{excess}} \ge 0}.$$
> Then $X$ necessarily falls into one of three mutually exclusive regimes — **none of which beats raw MLWR as a cryptographic assumption**:
> 1. **Tautologically Equivalent to Raw MLWR ($\Delta I_{\text{excess}} = 0$ with samplable $\mathcal{I}_X \mid A, \lfloor A s/8\rfloor$):** Then MLWR reduces back to $X$ tightly ($\text{MLWR}_{K=8} \Longleftrightarrow X$). *Prototype:* Dithered LWE-OD (`Theorem C.1`). Positing $X$ is literally assuming raw MLWR in disguised notation.
> 2. **Computationally Broken ($\Delta I_{\text{excess}}$ exposes noiseless / low-degree structure):** *Prototypes:* $h = (A s) \bmod 8$ for all $\chi$ (`Theorem C.3`); bounded-noise Carry-Hint MLWE at $M \ge 1.3/p_{\text{edge}}$ (`Theorem C.4`).
> 3. **Genuinely Hard ($\ge 128$ bits), Yet Strictly Stronger / Less Conservative Than Raw MLWR ($\Delta I_{\text{excess}} > 0$):** By Data Processing, $\mathsf{Adv}^{\text{search}}_{\text{MLWR}}(t) \le \mathsf{Adv}^{\text{search}}_X(t + t_{\mathcal{T}})$. In particular, by Theorem C.4(1), untruncated-Gaussian Carry-Hint MLWE **embeds raw MLWR $(A, \lfloor A s / 8 \rfloor)$ verbatim** alongside the extra side-channel $w = ((A s) \bmod 8) + e$, strictly shrinking posterior error std below **both** raw MLWR (`2.291`) and raw MLWE ($\sigma_e$):
>    - `D_Z(s=2.0)`: $\mathrm{std}(r \mid w) = \mathbf{1.478} < \min(2.291, 2.000) \implies$ Carry-Hint Core-SVP = **`178.7` bits** vs. Raw MLWE **`186.0` bits** and Raw MLWR **`189.5` bits**.
>    - `D_Z(s=3.2)`: $\mathrm{std}(r \mid w) = \mathbf{1.855} < \min(2.291, 3.200) \implies$ Carry-Hint Core-SVP = **`184.3` bits** vs. Raw MLWE **`198.6` bits** and Raw MLWR **`189.5` bits**.
> 4. **No Factor-Through From Standard MLWE:** Finally, if *any* $A$-preserving reduction $\mathcal{R}_1 : \text{MLWE}_{\chi'} \to X$ existed, the composition $\mathcal{T} \circ \mathcal{R}_1 : \text{MLWE}_{\chi'} \to \text{MLWR}_{K=8}$ would be a direct $A$-preserving reduction from hint-free MLWE to $\text{MLWR}_{K=8}$, hence subject by Rényi/Hockey-Stick Data Processing to the exact Phase 0 Neyman–Pearson lower bound ($\ge 277.6$ bits at $M=1$, $\Theta(M)$ bits for $M \gg 1$) and Newton–Richelson (`NR23`) for pointwise unbounded-sample maps. *(Consistent with this, KLSS23/ENP24/LSW25 noisy linear hints $z = e + y_{\text{hint}}$ merely reduce $(A, b - z)$ to hint-free $\text{MLWE}_{\sigma'}$ and still cross width-$8$ bin boundaries!)*

**Honest Path C Verdict for Kopis-768:** **No non-trivial Hint-MLWE or LWE-OD problem gives a non-tautological security proof of Kopis-768 MLWR at $K = 8$ from a weaker assumption than MLWR itself.** What Path C *does* give is a clean, Lean-4-ready **Exact Information-Gap & Physical-Dither Equivalence Theorem** (Theorems C.1–C.5): $M$-key Kopis-768 MLWR is tightly isomorphic to dithered LWE-OD, and is separated from standard MLWE by *precisely* the $0.125$–$0.644$ bit/coord signed bin-carry $c = \lfloor ((A s \bmod 8) + e)/8 \rfloor$.

---

## Section 2 (INDEPENDENT CROSS-CHECK — Path A): Ring Automorphisms & Block Maps Over $R_{2^k}$

We independently analyze whether Galois automorphisms $\sigma_j \in \mathrm{Gal}(\mathbb{Q}(\zeta_{2n})/\mathbb{Q})$ or linear / adaptive block recombinations of $M$ samples over $R_q = \mathbb{Z}_{2^k}[x]/(x^n + 1)$ ($n = 2^t, q = 2^k, p = 2^{k - \log_2 K}$) can bypass the $L^{-n}$ simultaneous comb-rejection barrier. **Our theoretical conclusion is a sharp NO at $n = 256$**, backed by three unconditional obstruction theorems and an exact warning about a **toy-parameter mirage** at $n \in \{2, 4\}$.

### 2.1 Algebraic Obstructions to Galois Automorphisms $\sigma_j$ & Trace Maps Over $R_{2^k}$ (`[PROVED / VERIFIED]`)

1. **Conjugate-Secret Mismatch:** Every ring automorphism $\sigma_j : x \mapsto x^j$ ($j \in \mathbb{Z}_{2n}^\times$ odd) acts on an MLWE sample $(a, b = \langle a, s \rangle + e)$ as $\sigma_j(b) = \langle \sigma_j(a), \sigma_j(s) \rangle + \sigma_j(e)$, changing the secret from $s$ to $\sigma_j(s) \ne s$. Unless $s$ was restricted to a proper fixed subring $R_q^H$ (collapsing secret dimension $d \mapsto d / |H|$ and breaking security), $\sigma_j(b)$ cannot be recombined with samples under $s$.
2. **Characteristic-$2^k$ Trace Annihilation:** Even if one attempted a trace projection $\mathrm{Tr}_H(f) = \sum_{\sigma \in H} \sigma(f)$ onto the degree-$2^r$ subring $R_q^{(2^r)} = \mathbb{Z}_{2^k}[x^{n/2^r}]/(x^n+1)$ ($|H| = 2^{t - r} = n / 2^r$), over $q = 2^k$ we have $\sum_{\sigma \in H} \sigma(x^i) = 2^{t - r} x^i$ when $2^{t-r} \mid i$ and $0$ otherwise. At $n = 256 = 2^8, q = 2^{13}, K = 8 = 2^3$, trace projection multiplies every surviving coefficient by $2^{8 - r}$, **wiping out the top $8 - r$ bits of $\mathbb{Z}_{2^{13}}$** (for $r = 0$, $2^8 b_0 \bmod 2^{13}$ retains only $5$ bits, destroying $10$-bit MLWR completely!).
3. **Constant-Term Extraction Yields Plain-LWR, Not Module-LWR:** Reading only the constant coefficient $\mathrm{coeff}_0(b) = \langle \mathrm{rev}_\pm(a), \vec{s} \rangle_{\mathbb{Z}_q^{n\ell}} + e_0$ and comb-rejecting $b_0 \bmod K = L - 1$ succeeds at rate $1/L$, producing **unstructured scalar Plain-LWR** samples in $\mathbb{Z}_q^{n\ell} \times \mathbb{Z}_p$. However, $n$ independently accepted ring vectors $a^{(0)}, \dots, a^{(n-1)}$ do **not** form a negacyclic orbit $(a', x a', \dots, x^{n-1} a')$, so they cannot assemble a single Module-LWR sample in $R_q^\ell \times R_p$.

### 2.2 Oblivious $R_q$-Linear Block Recombinations (`[PROVED / VERIFIED]` + `[MEASURED]`)

Consider any $b$-oblivious $R_q$-linear combination $a' = \sum_{m=1}^M c_m a_m$, $b' = \sum_{m=1}^M c_m b_m = \langle a', s \rangle + \sum_{m=1}^M c_m e_m$ ($c_m \in R_{2^k}$):
- **Local-Ring Unit Requirement (`Finding 4`):** For $a'$ to be uniform on $R_{2^k}^\ell$, at least one $c_{m^*}$ **must be a unit in $R_{2^k}^\times$** ($\sum_{i=0}^{n-1} (c_{m^*})_i \equiv 1 \pmod 2$); if all $c_m \in \mathfrak{m} = (2, x-1)$, then $a' \in \mathfrak{m}^\ell$ deterministically ($\text{TV}(a', U(R_q^\ell)) = 1 - 2^{-\ell} = 7/8$).
- **Noise-Spread Monotonicity:** Any unit $c_1 \in R_{2^k}^\times$ satisfies $\|c_1\|_1 \ge 1$ with equality **iff $c_1 = \pm x^j$ is a signed monomial** (every other unit has odd coefficient sum $\implies \|c_1\|_1 \ge 3$ or coefficient $\ge 2$, strictly inflating error variance), and adding independent terms $\sum_{m \ge 2} c_m e_m$ convolves independent noises.
- **Exhaustive Toy Verification (`[MEASURED]`):** Testing all $128 \times 256 = \mathbf{32{,}768}$ pairs $(c_1 \in R_{16}^\times, c_2 \in R_{16})$ on $R_{16} = \mathbb{Z}_{16}[x]/(x^2+1)$ ($K = 4$, $\chi = \text{CBD}_1$) confirms that the global minimum $2$-coordinate divergence $D_2 = 2 \log_2(7/6) = \mathbf{0.44478484\text{ bits}}$ is achieved **exclusively by the $4$ trivial signed monomials** $(c_1, c_2) \in \{(\pm 1, 0), (\pm x, 0)\}$; all $32{,}764$ non-trivial block combinations strictly worsen $D_2$.

### 2.3 Adaptive / Post-Selected Filters & Subset-Sum Block Maps: Three Exact Obstruction Theorems (`[PROVED / VERIFIED]`)

What if the map inspects $(b_1, \dots, b_M) \bmod K$ adaptively — either via a **joint (non-product, ring-aware) $n$-coordinate rejection filter** $G : \mathbb{Z}_K^n \to [0, 1]$, or via **adaptive mod-$K$ subset-sum recombination** $b' = \sum_{m \in S} b_m$?

> **Theorem A.1 (`[PROVED / VERIFIED]` — Kronecker Tensorization Floor for Arbitrary Joint Ring Filters).**  
> For i.i.d. noise $\mathbf{e} \sim \chi^n$, the $n$-coordinate stay operator is $W_n = W_1^{\otimes n}$ where $(W_1)_{r, z} = \chi(z - r)\mathbf{1}_{0 \le z < K}$. For *every* joint non-negative filter $G : \mathbb{Z}_K^n \to [0, 1]$ (even correlated, Galois-invariant, or $\mathfrak{m}$-parity-coupled) with positive acceptance $\bar{G} = \mathbb{E}_u[G(u)] > 0$ and *every* Rényi order $\alpha \in [1, \infty]$:
> $$D_\alpha(P_{\text{MLWR}} \| Q_G) \;\ge\; n \cdot \min_{g : \mathbb{Z}_K \to [0, 1]} D_\alpha(P_{\text{LWR}, 1} \| Q_{g, 1}) \;=\; n \cdot D_{\alpha, *}^{(1)}.$$
> Equality forces $G \propto (g^*)^{\otimes n}$ wherever $g^*$ is unique and $W_1|_{\mathrm{supp}(g^*)}$ is injective, forcing exponential acceptance decay $\bar{G} \le (\bar{g}^*)^n$.

*Proof sketch (exact 5-line induction on $n$).* Normalize $\hat{G} = G / \bar{G}$ ($\mathrm{mean}(\hat{G}) = 1$) and factor $\hat{G}(z_0, \mathbf{z}') = g_0(z_0) H_{z_0}(\mathbf{z}')$ with $\mathrm{mean}(g_0) = \mathrm{mean}(H_{z_0}) = 1$. For each $r_0 \in \mathbb{Z}_K$, let $m_0(r_0) = (W_1 g_0)_{r_0}$; then $((W_1 \otimes W_{n-1})\hat{G})_{r_0, \mathbf{r}'} = m_0(r_0) (W_{n-1} \tilde{H}_{r_0})_{\mathbf{r}'}$ where $\tilde{H}_{r_0} := \sum_{z_0} \frac{(W_1)_{r_0, z_0} g_0(z_0)}{m_0(r_0)} H_{z_0}$ is a convex combination of mean-$1$ filters, hence satisfies $R_\alpha^{(n-1)}(\tilde{H}_{r_0}) \ge R_{\alpha, *}^{(n-1)}$. Averaging $m_0(r_0)^{1-\alpha} R_\alpha^{(n-1)}(\tilde{H}_{r_0})$ over $r_0$ yields $R_\alpha^{(n)}(\hat{G}) \ge R_\alpha^{(1)}(g_0) R_{\alpha, *}^{(n-1)} \ge (R_{\alpha, *}^{(1)})^n$. $\square$

> **Theorem A.2 (`[PROVED / VERIFIED]` — Pointwise Acceptance-Budget Ceiling for Polynomial-$M$ Filtering).**  
> For *any* randomized acceptance filter $G(a, b) \in [0, 1]$ keeping $a$ uniform with acceptance probability $\bar{G} \ge 1/M$, $0 \le G \le 1$ implies $Q_G(a, \mathbf{y}^*) \le \frac{1}{\bar{G}} Q_{\text{direct}}(a, \mathbf{y}^*) \le M \cdot Q_{\text{direct}}(a, \mathbf{y}^*)$ **pointwise** for every $(a, s)$. Consequently, for every $\alpha \in [1, \infty]$:
> $$D_\alpha(P_{\text{MLWR}} \| Q_G) \;\ge\; \max\!\Big(n \cdot D_{\alpha, \text{direct}}^{(1)} - \log_2 M,\;\; n \cdot D_{\alpha, *}^{(1)}\Big), \qquad \text{TV}(P_{\text{MLWR}}, Q_G) \;\ge\; 1 - M \cdot (\overline{p_{\text{stay}}})^n.$$
> At Kopis-768 ($n = 256, K = 8$), $(\overline{p_{\text{stay}}})^{256} \le (15/16)^{256} \approx 2^{-23.84}$ per ring sample ($2^{-71.5}$ across $3$ ring samples even for `Bin(0.5)`/`CBD_1`, and $2^{-109.1}$ for `CBD_2`), and any polynomial budget $M = \mathrm{poly}(n)$ saves at most $(\log_2 M)/256 = O((\log n)/n) \to 0$ bits/coord in $D_\alpha$.

> **Theorem A.3 (`[PROVED / VERIFIED]` — Carry Non-Cancellation in Adaptive Mod-$K$ Subset Sums).**  
> Suppose $e_m \sim U(\{0, \dots, K-1\})^n$ (so $z_m = b_m \bmod K$ is independent of $(a_m, s)$, keeping $a' = \sum_{m \in S} a_m$ uniform when $S$ is chosen from $(z_1, \dots, z_M)$), and we select $|S| = w \ge 2$ samples satisfying $\sum_{m \in S} z_m \equiv (K-1, \dots, K-1) \pmod K$. Unlike $w = 1$ (where $z_1 = K - 1 \implies r_1 + e_1 = K - 1 < K$ forces carry $c_1 = 0$ deterministically, achieving $\text{TV} = 0, D_2 = 0$), for **every $w \ge 2$**, any coordinate with $z_{m, i} \ne K - 1$ already incurred an unobservable internal carry $\lfloor (r_{m, i} + e_{m, i})/K \rfloor \in \{0, 1\}$ into bit $\log_2 K$ of $b_m$.
> - **Verified already at $w = 2, K = 4$ (`[MEASURED]`):** For every pair $(z_1, z_2)$ with $z_1 + z_2 \equiv 3 \pmod 4$, $\lfloor (b_1 + b_2)/4 \rfloor$ matches $\lfloor (x_1 + x_2)/4 \rfloor$ on only **$10/16 = 62.5\%$** of offset pairs $(r_1, r_2) \in \mathbb{Z}_4^2$ — **strictly worse than 1-sample comb-rejection ($100\%$)** and identical to unfiltered direct rounding, with **`min_p_stay = 0` ($D_2 = +\infty$)**!
> - **Asymptotic Wagner / Gaussian-Elimination Dilemma at $n = 256, K = 8$:** Hitting a $768$-bit target in $\mathbb{Z}_8^{256}$ with small subset size $w$ requires $\binom{M}{w} \ge 2^{768} \implies M \ge \frac{w}{e} 2^{768/w}$ (exponential for $w = O(1)$), whereas large-$w$ polynomial-time linear algebra mod $8$ ($w = \Theta(n)$) inflates $\sigma(\sum_{m \in S} e_m) = \sqrt{w}\,\sigma_e \gtrsim 10 > K = 8$, wrapping across multiple bins on a constant fraction of all $256$ coordinates.

### 2.4 Crisp Falsifiable Predictions for Astra's Round 2 Empirical Experiments

| Experiment on Toy (`n=2, K=4` / `n=4, K=8`) vs. Kopis (`n=256, K=8`) | Carbon's Theoretical Prediction (Before Seeing Astra's Results) |
|---|---|
| **1. Oblivious $R_q$-linear recombinations** $\sum_{m=1}^M c_m (a_m, b_m)$ with uniform $a'$ | **Zero improvement ($0.0000$ bits)** over $1$-sample direct rounding for *all* $(n, K, \chi, M)$; unique minimizers are single-sample signed monomials $c_{m^*} = \pm x^j$, $c_{m \ne m^*} = 0$. |
| **2. Joint correlated $n$-D filters $G(\mathbf{b} \bmod K)$ at finite budget $1 < M < (\bar{g}^*)^{-n}$ on toy $n = 2, 4$** | **THE TOY MIRAGE:** At intermediate budgets on `toy-16-4` ($n=2, K=4, U[-1,1]$), joint 2D filters **WILL strictly beat** product filters $g^{\otimes 2}$ (e.g., at $M = 2$: **`0.478047` bits** joint vs. **`0.500322` bits** product vs. **`0.643856` bits** direct)! |
| **3. Scaling of ANY joint $n$-D filter $G$ to $M \ge (\bar{g}^*)^{-n}$ on toy, and to $n = 256$ at $M = \mathrm{poly}(n)$** | Strictly trapped above $\max(n D_{\alpha, \text{direct}}^{(1)} - \log_2 M,\; n D_{\alpha, *}^{(1)})$ (`0.339850` bits floor on `toy-16-4` $U[-1,1]$ for all $M \ge 4$). At $n = 256$ (`CBD_2`: $256 D_{2,\text{direct}}^{(1)} = 45.24$ bits/ring-sample), any reasonable $M \le 2^{20}$ saves $\le 20$ bits out of $3 \times 45.24 = 135.7$ bits ($\le 0.078$ bits/coord $\to 0$). |
| **4. Multi-sample mod-$K$ subset-sum / syndrome matching** ($\sum_{m \in S} b_m \equiv \mathbf{K-1} \pmod K$, $|S| \ge 2$) | **Fails due to internal carry non-cancellation (`Theorem A.3`):** degrades immediately from $D_2 = 0$ at $|S| = 1$ to $D_2 = +\infty$ (or higher TV/Rényi divergence than $1$-sample direct rounding) for all $|S| \ge 2$. |
