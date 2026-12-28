# SOTA Literature Baseline: LWE / MLWE $\to$ LWR / MLWR Reductions

This document records the exact state of the art for proving the hardness of Learning with Rounding (LWR) and Module-LWR (MLWR) from LWE / MLWE, along with the structural barriers at small power-of-two ratios such as Kopis/Saber ($q = 2^{13}$, $p = 2^{10}$, $K = q/p = 8$, $n = 256$, $\ell \in \{3, 4\}$).

## 1. Chronological Reduction Matrix

| Paper | Venue / ePrint | Setting | Sample Limit $m$ | Required Ratio $K = q/p$ | Proof Mechanism | Key Limitation for Kopis/Saber ($K=8, n=256$) |
|---|---|---|---|---|---|---|
| **BPR12** (Banerjee–Peikert–Rosen) | EUROCRYPT 2012 | Plain LWR (Dec) | Unbounded poly | Super-polynomial $\omega(B \cdot m / \varepsilon)$ | Direct rounding + TV union bound $\Delta \le mB/K$ | Super-polynomial $K$ (at $K=8, N=768$, $\text{TV}_N = 1.0000$) |
| **AKPW13** (Alwen–Krenn–Pietrzak–Wichs) | CRYPTO 2013 (`2013/098`) | Plain LWR (Dec) | Bounded $m$ | Poly $K \gtrsim m B \cdot \text{poly}(n)$ | Lossy LWE $A = BC + E$ + conditional min-entropy + LHL | Requires secret entropy $H_\infty(s) > k n \log q + \text{border leakage}$; fails for Kopis-768 ($\text{CBD}_4$: $1436 < 3328$ bits even at $k=1$) |
| **BGM+16** (Bogdanov–Guo–Masny–Richelson–Rosen) | TCC 2016 (`2015/769`) | Plain LWR (Search & Dec) | Bounded $m$ (or $1/K$ rej.) | Thm 1 (Search): $K \ge 2B$, $R_2 \le (1 + 2B/K)^m$; Thm 2 (Dec): $K = \Omega(m B)$ | Thm 1: Rényi-2 on direct rounding; Thm 2: Lossy mode without prime-$q$ divisor restriction; Exact scalar rejection for $e \sim U([0, K-1])$ | Thm 1 bound needs $503$–$1024$ bits of Search-LWE for Kopis-768 ($128$-bit target); scalar comb-rejection incurs $L^{-n} = 2^{-256}$ on ring samples |
| **AA16** (Alperin-Sheriff–Apon) | ePrint `2016/589` | Plain LWR (Dec) | Bounded $m$ | Poly $K$, dimension-preserving (avoids $\log q$ dim loss) | Improved lossy mode; prime factors of $q$ $> B$ in one variant | Power-of-two $q = 2^{13}$ has prime factor $2$; still needs large $K$ |
| **BLSS18** (Bai–Langlois–Stehlé–Steinfeld) | J. Cryptol. 2018 (ASIACRYPT 2015) | Lattice primitives / Search | Bounded $m$ | Optimal Rényi-$\alpha$ over $R_\alpha(P\|Q)$ | General Rényi probability preservation $P(E) \le (R_\alpha \cdot Q(E))^{1 - 1/\alpha}$ | Applies to Search-MLWR (not directly Decision-MLWR without search-to-decision); still leaves gap at $K=8$ |
| **Montgomery18** | ePrint `2018/100` | Nonstandard LWR variant | Unbounded poly | Polynomial $q$ | Modified LWR problem (nonstandard rounding / structure) | Does not apply to standard Kopis/Saber LWR |
| **LW20** (Liu–Wang, *Rounding in the Rings*) | CRYPTO 2020 | Ring-LWR (Search & Dec) | Bounded $m$ | Polynomial $K$ over Galois number fields with NIB | Search-to-decision + ring-LWE $\to$ ring-LWR | Required Normal Integral Basis (NIB) & large $K$; modulus restrictions |
| **WZW21** (Wang–Zhao–Wang) | ePrint `2021/1026` | Ring/Module/Poly LWR | Bounded $m$ | Polynomial $K$ over any Galois number field | Removes NIB requirement; search-to-decision + MLWE $\to$ MLWR | Still requires $K$ growing polynomially with scalar sample count $N = m \cdot n$ and $B$ |
| **NR22 / NR23** (Newton–Richelson) | CRYPTO 2023 (`2022/727`) | Barrier / Lower bound | Unbounded poly | Polynomial $K$ | **Any pointwise LWE $\to$ LWR reduction breaks LWE itself** (affine agreement + Goldreich–Levin) | Rules out sample-by-sample maps $f(a_i, b_i)$ for unbounded poly samples; explicitly leaves open non-pointwise / rejection / bounded-sample reductions |
| **Basso et al. (SoK)** | ePrint `2025/1382` (ACM TECS 2026) | SoK on LWR schemes | Survey | Surveys Saber, Lizard, SMAUG, Florete, Sable, Espada | Consolidates all LWE $\to$ LWR reductions & side-channel motivations | Confirms no known reduction reaches deployed $K \in \{4, 8\}$ |
| **HMRS25** (Hoffmann–Méaux–Rossi–Standaert) | PQCrypto 2026 (`2025/2225`) | LWE-OD (Output Dependencies) | Bounded | Unifies LWE, LWR, LWPR, LPN-OD | Simulator-based reduction via intermediate $q\text{LWE}$ | Shows LWR is a special case of output-dependent error $e(a\cdot s \bmod K)$; directly relevant to Path C |
| **BTV26** (Bogdanov–Tan–Vasudevan) | ECCC / ePrint 2026 | General noisy linear eqs (LWE/LWR/LPN) | Sample-preserving | Large modulus $q$ (`poly(n, m, log q, q/sigma)`) | Sample-preserving search-to-decision | Relevant to turning Search-MLWR improvements into Decision-MLWR (when $q/\sigma$ is poly) |

## 2. Exact Mathematical Statements Tracked in `lab/`

### 2.1 Direct Rounding ($P = \text{LWR}^N$, $Q = \text{rLWE}^N$)
For $p \mid q$ with bin width $K = q / p$, noise distribution $\chi$ on $\mathbb{Z}$, and uniform intra-bin offsets $r_1, \dots, r_N \in \mathbb{Z}_K$:
- Stay probability at offset $r \in \{0, \dots, K-1\}$:
  $$p_{\text{stay}}(r) = \Pr_{e \sim \chi}[0 \le r + e < K].$$
- **Exact TV distance** (no union-bound slack):
  $$\Delta(\text{LWR}^N, \text{rLWE}^N) = 1 - \left(\frac{1}{K} \sum_{r=0}^{K-1} p_{\text{stay}}(r)\right)^N.$$
  When $\max |e| < K$, $\Delta_1 = 1 - \overline{p_{\text{stay}}} = \frac{\mathbb{E}[|e|]}{K}$ identically.
- **Exact additive Rényi-$\alpha$ divergence** (in bits, for $\alpha \in (1, \infty)$):
  $$D_\alpha(\text{LWR} \| \text{rLWE}) = \frac{1}{\alpha - 1} \log_2\!\left(\frac{1}{K} \sum_{r=0}^{K-1} p_{\text{stay}}(r)^{1 - \alpha}\right), \qquad D_\alpha(\text{LWR}^N \| \text{rLWE}^N) = N \cdot D_\alpha(\text{LWR} \| \text{rLWE}).$$
- **BGM+16 Theorem 1 analytical upper bound** (for balanced $B$-bounded $\chi$ and $K \ge 2B$):
  $$D_2(\text{LWR}^N \| \text{rLWE}^N) \le N \cdot \log_2\!\left(1 + \frac{2B}{K}\right).$$
- **Optimal Rényi-$\alpha$ Search-LWE requirement** to imply $\lambda_{\text{LWR}}$ bits of Search-LWR:
  $$\lambda_{\text{LWE}} \ge \min_{\alpha > 1} \left(\frac{\alpha}{\alpha - 1} \lambda_{\text{LWR}} + N \cdot D_\alpha(\text{LWR} \| \text{rLWE})\right).$$
- **Information-theoretically exact Neyman–Pearson / Hockey-Stick bound** (zero Hölder slack):
  $$Q_{\min}(E) = \sup_{\gamma > 0} \frac{2^{-\lambda_{\text{LWR}}} - E_\gamma(\text{LWR}^N \| \text{rLWE}^N)}{\gamma}, \qquad E_\gamma(\text{LWR}^N \| \text{rLWE}^N) = \mathbb{E}_r\!\left[\max\!\left(0,\, 1 - \gamma \prod_{i=1}^N p_{\text{stay}}(r_i)\right)\right].$$
  Computed to high precision down to $2^{-256}$ tails in `lab/divergences.py` via exact binomial log-space summation (when `p_stay` has 2 distinct values) and exponentially tilted (Esscher) FFT otherwise.
