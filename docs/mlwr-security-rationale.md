# Why MLWR Is Secure: A Plain-English Reduction Rationale

## TL;DR

**MLWR** (Module Learning with Rounding) replaces explicit random noise with deterministic rounding. In **Kopis-1280** (`ℓ = 5`, `q = 2^16`, `p = 2^10`, ratio `K = q/p = 64`), we proved in Lean that recovering one secret key is at least as hard as breaking standard **MLWE** (`163` bits classical, `145` bits quantum). This proof covers single-key recovery only, not **IND-CCA2**, **unlinkability**, or `10^6` diversified keys. Those remaining properties rest on **Decision-MLWR**, which draws confidence from theoretical reductions at larger ratios and over ten years of public cryptanalysis on Saber and NTRU LPRime.

---

## 1. Key Terms

- **MLWE (Module Learning with Errors):** A standard lattice problem. You compute `A · s` modulo `q` and add small random noise `e`.
- **MLWR (Module Learning with Rounding):** A rounding version of MLWE. You compute `A · s` modulo `q` and drop the bottom bits to scale down to a smaller modulus `p`.
- **Bin width (`K = q / p`):** The number of `q`-values that round to the same `p`-value (`K = 8` in Kopis-768/1024; `K = 64` in Kopis-1280).
- **Search problem:** Recover the secret vector `s` from public samples.
- **Decision problem:** Tell real public samples apart from uniform random numbers.
- **Rényi divergence:** A measure of distance between two probability distributions. It bounds how much a small failure or attack probability can grow when you switch distributions.
- **IND-CCA2:** Ciphertext confidentiality against an active attacker who can submit decryption queries.
- **Unlinkability:** An attacker cannot tell whether two diversified public keys come from the same secret key `s`.

---

## 2. Explicit Noise vs. Deterministic Rounding

In MLWE, explicit random noise `e` hides the exact product `A · s`. Without `e`, an attacker solves a linear system and recovers `s` immediately.

In MLWR, rounding plays the same role as `e`. When you divide `A · s` by `K = q / p` and keep the rounded integer, you discard the remainder. That remainder lies in `(-K/2, K/2]` (`[-31, 32]` for `K = 64`) and acts like uniform noise of width `K`. Because `A` is random, the discarded bits look unpredictable to an attacker who does not know `s`.

```mermaid
flowchart LR
  S["Secret vector s + random matrix A"] --> P["Exact product A * s (mod q)"]
  P --> LWE["MLWE: add small random noise e"]
  P --> LWR["MLWR: drop bottom log2(K) bits"]
  LWE --> OUT1["Noisy output (mod q)"]
  LWR --> OUT2["Rounded output (mod p)"]
```

MLWR removes the need to sample and store error polynomials. It also shrinks public keys and ciphertexts. The trade-off is that the error is deterministic, not freshly sampled.

---

## 3. Why Kopis-1280 Single-Key Recovery Reduces to MLWE

Start with a standard **Search-MLWE** sample `(A, b)` where `b = A · s + e (mod q)` and `e` is tiny (`-1`, `0`, or `+1` from `CBD₁`). Now drop the bottom 6 bits of `b` (divide by `K = 64` and round).

Look at a single coordinate of `A · s` inside a bin of width `64`:

- If the coordinate sits at any of the **62 interior positions**, adding `-1`, `0`, or `+1` keeps it in the same bin. The rounded MLWE output equals the exact MLWR output.
- If the coordinate sits at either of the **2 edge positions**, adding `-1` or `+1` can push it into a neighboring bin (`25%` chance at each edge).

Because `62 / 64` of positions never spill, rounded MLWE stays close to true MLWR. We measure that gap with **Rényi divergence** at order `α = 6`. Any solver that recovers `s` from one Kopis-1280 public key therefore also recovers `s` from `CBD₁`-MLWE.

```mermaid
flowchart LR
  IN["MLWE sample (A, A*s + e) with e in {-1, 0, +1}"] --> RND["Drop bottom 6 bits (K = 64)"]
  RND --> CHK{"Does e cross a bin edge?"}
  CHK -->|"62 of 64 positions: No"| MATCH["Output matches Kopis-1280 MLWR"]
  CHK -->|"2 edge positions: Maybe"| LOSS["Small Renyi penalty per coordinate"]
  MATCH --> SOLVE["MLWR key-recovery solver finds s"]
  LOSS --> SOLVE
  SOLVE --> WIN["Breaks standard Search-MLWE"]
```

Three parameter choices make this reduction clear the 128-bit bar in Kopis-1280:

1. **Larger ratio (`K = 64` instead of `8`):** Kopis-768 and Kopis-1024 use `K = 8`, where `2 / 8` of positions sit on a bin edge. Kopis-1280 uses `q = 2^16` and `p = 2^10`, so only `2 / 64` sit on an edge. That cuts the per-coordinate Rényi penalty by roughly `8x`.
2. **Higher dimension (`ℓ = 5`, dimension `1280`):** The starting `CBD₁`-MLWE problem needs enough strength to pay the reduction penalty and still beat `128` bits. At `ℓ = 5` and `q = 2^16`, `CBD₁`-MLWE has an estimated hardness of `231` bits classical (`210` bits quantum).
3. **Small sample count (`m = 5` ring elements, `1280` coordinates):** Each coordinate multiplies the Rényi factor. One public key has `1280` coordinates, which keeps the total penalty to `2^177` (at `α = 6`).

### What "163b classical / 145b quantum" means

The numbers `163` bits classical and `145` bits quantum are **proven lower bounds** on single-key recovery, not direct attack estimates. Under the Core-SVP lattice cost model:

- Direct lattice attacks on Kopis-1280 MLWR cost an estimated **`327` bits classical / `297` bits quantum**.
- The source `CBD₁`-MLWE problem costs an estimated **`231` bits classical / `210` bits quantum**.
- We pay the exact Lean-verified reduction loss (`2^177` at `α = 6`). Breaking one Kopis-1280 public key then costs **at least `163` bits classical / `145` bits quantum**. That leaves `+35` bits classical and `+17` bits quantum of margin above `128` bits.

---

## 4. Where the Reduction Stops — and Why

The Lean reduction stops at two clear boundaries:

1. **Decision-MLWR (`IND-CCA2` and `unlinkability`):** Rényi divergence transfers *search* probabilities well because a tiny probability like `2^-128` stays tiny after multiplying by a moderate factor. It does not transfer a *decision* advantage near `1/2` (such as `1/2 + 2^-128` vs `1/2`). Transferring a decision advantage directly needs small **total variation distance**, which requires almost zero coordinates to hit a bin edge. Across `1280` coordinates at `K = 64`, the chance that *at least one* coordinate hits an edge is close to `1`.
2. **Many diversified keys (`M = 10^6`):** Xiphos derives up to `10^6` diversified public keys from one secret `s`. Every extra key adds `1280` coordinates and multiplies the Rényi penalty. At `2` keys (`2560` coordinates), the bound drops to `134.5` bits classical and `118.5` bits quantum (below `128` bits quantum). At `10^6` keys (`1.28 × 10^9` coordinates), the penalty explodes and the reduction gives no bound.

```mermaid
flowchart TD
  X["Xiphos-1280 Security Properties"]
  X --> KR1["Single-key secret recovery (1 key)"]
  X --> KRM["Multi-key secret recovery (10^6 keys)"]
  X --> CCA["IND-CCA2 ciphertext security"]
  X --> UNL["Public-key unlinkability"]

  KR1 --> PROVEN["PROVEN IN LEAN: Reduces to Search-MLWE (163b cl / 145b q)"]
  KRM --> DEC["ASSUMED: Decision-MLWR (est. 327b cl / 297b q)"]
  CCA --> DEC
  UNL --> DEC
```

---

## 5. Why Cryptographers Trust Decision-MLWR

Cryptographers treat Decision-MLWR as hard for two independent reasons:

- **Theoretical reductions at larger parameters:** **BPR12** (Banerjee–Peikert–Rosen) proved the first LWE-to-LWR decision reduction with a super-polynomial ratio `q/p`. **AKPW13** (Alwen–Krenn–Pietrzak–Wichs) and **BGM+16** (Bogdanov–Guo–Masny–Richelson–Rosen) lowered that requirement to polynomial `q/p` for bounded sample counts. Later work (LW20, WZW21) extended those reductions to rings and modules. These proofs show no structural flaw in rounding itself. They stop short of `K = 64` or `M = 10^6` because of proof tightness losses, not because of an attack.
- **Public cryptanalysis track record:** Rounding-based schemes have survived over ten years of public cryptanalysis. Key examples include **Saber** (a NIST PQC Round 3 finalist with `K = 8`) and **NTRU LPRime** (Bernstein et al.). No known attack uses deterministic rounding to beat standard lattice attacks (BKZ / Core-SVP). Those attacks model rounding error as independent uniform noise of width `K`.

---

## 6. Proven in Lean vs. Believed / Assumed

| Claim | Status | Basis |
|---|---|---|
| Kopis-768/1024 (`K = 8`) cannot get a non-vacuous direct BGM+16 / Rényi MLWE reduction | **Proven in Lean** | `MLWR/Barriers.lean`, `MLWR/SearchReduction.lean` |
| Kopis-1280 single-key Search-MLWR reduces to `CBD₁`-MLWE (`(max(0, advMLWR - 2^-1280))^6 ≤ 2^177 · advMLWE^5`) | **Proven in Lean** | `MLWR/Kopis1280.lean` (pure `ℚ`, standard axioms) |
| Kopis-1280 single-key fixed-message DFR `≤ 2^-198` (`10^6`-key fixed-message union `≤ 2^-178`) | **Proven in Lean (conditional)** | `xiphos-fv` `Xiphos/Kopis/DFR.lean` (assumes coefficient independence) |
| `CBD₁`-MLWE at `d = 1280, q = 2^16` costs `231`b cl / `210`b q (giving `163`b cl / `145`b q Search-MLWR) | **Estimated (Core-SVP model)** | `lab/lattice_hardness.py`, pinned in `tests/test_phase2_crosscheck.py` |
| Kopis-1280 Decision-MLWR at `M = 10^6` keys is hard (`IND-CCA2`, `unlinkability`) | **Believed / Assumed** | BPR12/AKPW13/BGM+16 paradigm + Saber / NTRU LPRime cryptanalysis (`327`b cl / `297`b q Core-SVP) |
