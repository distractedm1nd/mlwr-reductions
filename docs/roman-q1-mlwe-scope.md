# Scope of MLWE Reductions for Independent-Key Xiphos

*Research note for Roman's Question 1 (`#pq-transparent`, Dec 29): using Xiphos like ML-KEM, with one independent key pair per address (`M = 1`) and PIR discovery, without `10^6`-key diversification.*

**Evidence tags used in this report:**
- **`[LEAN-PROVEN]`** — machine-checked in Lean 4 (`mlwr-reductions` or `xiphos-fv-kopis1280`), standard axioms only.
- **`[LITERATURE]`** — published peer-reviewed theorem or standards report.
- **`[COMPUTED]`** — exact rational or Core-SVP calculation from `lab/` (`ADPS16`: `0.292β` classical, `0.265β` quantum).
- **`[BELIEF/OPEN]`** — open mathematical question or cryptanalytic confidence without a reduction.

---

## TL;DR (5 Lines)

1. Removing `10^6`-key diversification (`M = 1`) rescues single-key **Search-MLWR** at Kopis-1280 (`163`b classical / `145`b quantum from `CBD₁`-MLWE `[LEAN-PROVEN]`/`[COMPUTED]`), but it does **not** put Xiphos `IND-CCA2` or ciphertext privacy onto **MLWE**.
2. Every security property Xiphos needs in the `M = 1` + PIR model (`IND-CCA2`, `OW-CPA`, recipient anonymity `ANO-CCA`, and uniform wire ciphertexts `PR-CT`) requires **Decision-MLWR** `[LEAN-PROVEN]`/`[LITERATURE]`.
3. Every known Decision-MLWE → Decision-MLWR reduction (BPR12, AKPW13, BGM+16, AA16, LW20, WZW21) **fails** at Kopis-768, Kopis-1024, and Kopis-1280; forcing pure MLWR into those regimes blows up `pk + ct` to **`18.8–209 KB`** `[COMPUTED]`.
4. To put `IND-CCA2`, `ANO-CCA`, and `PR-CT` tightly onto **Decision-MLWE** while keeping power-of-two uniform wire bytes, add explicit noise (**`Xiphos-MLWE`**): **`2,272 B`** (`ℓ = 3`) or **`3,040 B`** (`ℓ = 4`, only `+256 B` over Kopis-1024 and `-96 B` vs ML-KEM-1024) `[COMPUTED]`.
5. Standard **ML-KEM** (`q = 3329`) gives tight Decision-MLWE `IND-CCA2` and `ANO-CCA`, but it **breaks uniform wire ciphertexts** (`PR-CT` `TVD = 0.926` at ML-KEM-768; `1.000` at ML-KEM-1024) unless you add an obfuscation wrapper `[COMPUTED]`/`[LITERATURE]`.

---

## 1. Key Terms

- **MLWE (Module Learning with Errors):** A standard lattice problem. You compute `A · s (mod q)` and add explicit random noise `e`.
- **MLWR (Module Learning with Rounding):** A deterministic rounding variant. You compute `A · s (mod q)` and drop the bottom `log₂(K)` bits (`K = q / p`).
- **Search problem:** Recover the secret vector `s` from public samples.
- **Decision problem:** Tell real public samples apart from uniform random elements.
- **IND-CCA2:** Session-key confidentiality against an active attacker with a decapsulation oracle.
- **OW-CPA:** One-wayness of the inner public-key encryption scheme (an attacker cannot recover a random message `m` from `(pk, ct)`).
- **ANO-CCA (recipient anonymity):** An attacker cannot tell whether a ciphertext targets `pk₀` or `pk₁`.
- **PR-CT (ciphertext pseudorandomness):** A ciphertext looks indistinguishable from uniform random bytes on the wire.
- **FO transform (Fujisaki–Okamoto):** A generic construction that turns an `OW-CPA` encryption scheme into an `IND-CCA2` KEM.
- **DFR (decryption failure rate):** The probability that honest decryption fails to recover the sent message.
- **TVD (total variation distance):** The maximum probability gap between two distributions on any event (`0` = identical, `1` = completely distinguishable).

---

## 2. Independent-Key Xiphos (`M = 1` + PIR): Needed Properties and Exact Assumptions

When each address uses one independent key pair (`M = 1`) and wallets discover notes via PIR, cross-address key unlinkability no longer applies. You still need four core cryptographic properties (plus constant-time decapsulation).

| Property | Needed for `M = 1` + PIR? | Minimal Assumption | Status in `xiphos-fv-kopis1280` | Exact Lattice Input |
|---|---|---|---|---|
| **KEM `IND-CCA2`** (session-key secrecy + hybrid U-12) | **Yes** | **Decision-MLWR** `[LITERATURE]` | **Proven (ROM)**; **Conditional (QROM)** `[LEAN-PROVEN]` | Seeded **Decision-MLWR** (`1`-block key hop + `1`-block ct hop), external `hDFR`, `hSpread`, AEAD |
| **Ciphertext anonymity (`ANO-CCA`) & uniform bytes (`PR-CT`)** | **Yes** (shielded chain + PIR privacy) | **Decision-MLWR** `[LITERATURE]` | **Implicit in Game 4** (no standalone `ANO-CCA`/`PR-CT` theorem) `[LEAN-PROVEN]` | Seeded **Decision-MLWR** (`game34KeysDist` + `game34CtDist`) replaces `(pk, ct)` with uniform bytes |
| **Single-key `PK` pseudorandomness** (`(ρ, b)` vs uniform) | **Yes** (hides real addresses; used inside `OW-CPA`) | **Decision-MLWR** (`1`-block) `[LITERATURE]` | **Proven** (`draft_3key_unlinkability_prob_le` at `M = 1`) `[LEAN-PROVEN]` | `mlwrAdvantage` (**Decision-MLWR**) |
| **Inner PKE `OW-CPA`** (input to FO transform) | **Yes** (feeds `IND-CCA2`) | **Decision-MLWR** `[LITERATURE]`/`[BELIEF/OPEN]` | **Proven** (`kopis*_mKey_owCpa_prob_le`, works at `M = 1`) `[LEAN-PROVEN]` | **Decision-MLWR** (`M`-block key hop + `1`-block ct hop) |
| **Secret-key recovery (`Search-MLWR`)** | Necessary, **not sufficient** | **Search-MLWR** (reduces to MLWE at Kopis-1280 only) | **Not defined** in `Xiphos/`; proved in `mlwr-reductions` `[LEAN-PROVEN]` | `MLWR/Kopis1280.lean` (`CBD₁`-MLWE → Search-MLWR) |
| **Stage-1 constant-time decapsulation** | **Yes** (side-channel hardening) | Leaf timing contracts | **Proven** (`Leakage/Stage1CT.lean`) `[LEAN-PROVEN]` | Trace non-interference only (not `PR-CT`/`ANO-CCA`) |

```mermaid
flowchart TD
  PROP["Needed for M = 1 Xiphos + PIR"]
  PROP --> CCA["KEM IND-CCA2"]
  PROP --> ANON["CT Anonymity (ANO-CCA) and Uniform Bytes (PR-CT)"]
  PROP --> PK["Single-Key PK Pseudorandomness"]
  PROP --> SK["Secret-Key Recovery (Necessary Only)"]

  CCA --> OW["Inner PKE OW-CPA (via FO)"]
  OW --> DMLWR["Decision-MLWR (NO MLWE reduction at Kopis-768/1024/1280)"]
  ANON --> DMLWR
  PK --> DMLWR

  SK --> SMLWR["Search-MLWR"]
  SMLWR -->|"Kopis-1280 ONLY (Lean-proven)"| MLWE["Standard CBD1-MLWE (163b cl / 145b q)"]
  SMLWR -.->|"Kopis-768 / 1024 (K = 8 barrier)"| FAIL["Sub-128b (43b / 63b cl)"]
```

### Key findings from `xiphos-fv-kopis1280`

- **Zero `MLWE` or `Search-MLWR` inside `Xiphos/` `[LEAN-PROVEN]`:** Every computational lattice bound in `Xiphos/Security/` uses `mlwrAdvantage` (**Decision-MLWR**).
- **Generic `M` proofs work at `M = 1` `[LEAN-PROVEN]`:** The core ROM theorems (`xiphos_unified_rom_ind_cca2_u12_prob_le`, `kopis*_mKey_owCpa_prob_le`, `game24_combined_prob_le`) take arbitrary `M`, so `M = 1` collapses the key hop from `10^6` blocks to `1` block. The concrete capstones in `Xiphos/Capstones.lean` currently pin `M = 10^6`, and the QROM `IND-CCA2` capstone (`xiphos*_live_qrom_ind_cca2_u12_conditional_of_hop12`) remains conditional on a hop-12 witness `LiveHop12Witness`.
- **Why the FO transform does not remove Decision-MLWR `[LITERATURE]`/`[LEAN-PROVEN]`:** FO converts PKE `OW-CPA` into KEM `IND-CCA2`. In Kopis and Saber, no known proof reduces PKE `OW-CPA` (recovering message `m` from `(A, b, u, v)`) to `Search-MLWR` (recovering key `s` from `(A, b)`). Both Saber (`ePrint 2018/230`) and `xiphos-fv-kopis1280` (`mKey_owCpa_prob_le`) prove `OW-CPA` through `IND-CPA` using **Decision-MLWR**.
- **Ciphertext privacy is strictly decisional `[LITERATURE]`:** Even if someone later proved `Search-MLWR → OW-CPA`, both `ANO-CCA` and `PR-CT` still require **Decision-MLWR**.

---

## 3. Known MLWE → MLWR Reductions at Kopis-768, 1024, and 1280

All three Kopis sets use `n = 256`, `R_q = Z_{2^k}[X] / (X^{256} + 1)`, and `p = 2^{10} | q`:
- **Kopis-768:** `ℓ = 3`, `q = 2^{13}`, `K = 8`, `T = 2^4`, `μ = 8` (`CBD₄` secret), PK `N = 768` coords (`m = 3`), CT `N = 1024` (`m = 4`).
- **Kopis-1024:** `ℓ = 4`, `q = 2^{13}`, `K = 8`, `T = 2^6`, `μ = 6` (`CBD₃` secret), PK `N = 1024` (`m = 4`), CT `N = 1280` (`m = 5`).
- **Kopis-1280:** `ℓ = 5`, `q = 2^{16}`, `K = 64`, `T = 2^6`, `μ = 4` (`CBD₂` secret), PK `N = 1280` (`m = 5`), CT `N = 1536` (`m = 6`).

*(Note on notation: `μ = 4` in `xiphos-fv` equals `CBD₂` in `η = μ / 2` notation in `mlwr-reductions`, with support `{-2, …, 2}` and `σ = 1`.)*

### 3.1 Applicability of Every Known Reduction (`M = 1`)

| Reduction (Venue / Target) | Main Requirement | Kopis-768 (`K = 8`) | Kopis-1024 (`K = 8`) | Kopis-1280 (`K = 64`) |
|---|---|---|---|---|
| **BPR12** (EUROCRYPT '12; **Dec**) `[LITERATURE]` | `K = ω(N · B / ε)` (`TVD_N ≤ 2^{-128}`) | **FAIL** (`log₂ K` needs `≥ 136.6`) `[COMPUTED]` | **FAIL** (`≥ 137.0`) `[COMPUTED]` | **FAIL** (`≥ 137.3`) `[COMPUTED]` |
| **AKPW13** (CRYPTO '13; **Dec**) `[LITERATURE]` | Lossy `A = BC + E`; `H_∞(s) > k·n·log₂ q` | **FAIL** (`H_∞` short by `1,891`b even at `k = 1`) `[COMPUTED]` | **FAIL** (short by `1,610`b) `[COMPUTED]` | **FAIL** (short by `2,285`b) `[COMPUTED]` |
| **BGM+16 Thm 1** (TCC '16; **Search**) `[LITERATURE]` | `K ≥ 2B`; `R₂^N ≤ (1 + 2B/K)^N` | Passes `K ≥ 2B`, **VACUOUS** (`-42`b cl PK) `[COMPUTED]` | Passes, **VACUOUS** (`-52`b cl PK) `[COMPUTED]` | Passes, **SUB-128b** (`87`b cl / `76`b q PK) `[COMPUTED]` |
| **BGM+16 Thm 2** (TCC '16; **Dec**) `[LITERATURE]` | Lossy mode; `K = Ω(N · B)` + entropy | **FAIL** (`8 ≪ 1,536` + entropy wall) `[COMPUTED]` | **FAIL** (`8 ≪ 2,048` + entropy wall) `[COMPUTED]` | **FAIL** (`64 ≪ 2,560` + entropy wall) `[COMPUTED]` |
| **BGM+16 §4** (TCC '16; **S/D** exact rej.) `[LITERATURE]` | Per-coord rejection `1 / L` (`L \| K`) | **FAIL** (`K^N = 2^{2304}` loss) `[COMPUTED]` | **FAIL** (`2^{3072}` loss) `[COMPUTED]` | **FAIL** (`2^{7680}` loss) `[COMPUTED]` |
| **AA16** (ePrint 2016/589; **Dec**) `[LITERATURE]` | `K ≥ 4e B w n κ` (and prime factors `> B`) | **FAIL** (`8 ≪ 1.07 × 10^6`) `[COMPUTED]` | **FAIL** (`8 ≪ 1.43 × 10^6`) `[COMPUTED]` | **FAIL** (`64 ≪ 1.78 × 10^6`) `[COMPUTED]` |
| **LW20** (CRYPTO '20) & **WZW21** (2021/1026) (**S+D**) `[LITERATURE]` | CRT prime splitting + `K = poly(N, B)` | **FAIL** (`q = 2^{13}` non-splitting, `K = 8`) | **FAIL** (`q = 2^{13}`, `K = 8`) | **FAIL** (`q = 2^{16}` non-splitting, `K = 64`) |
| **HMRS25** (PQCrypto '26; `LWE-OD`) `[LITERATURE]` | Prime `q`, unstructured `F_q^n`, `(qK)^N` rej. | **FAIL** (composite `q`, `2^{12288}` loss) `[COMPUTED]` | **FAIL** (`2^{16384}` loss) `[COMPUTED]` | **FAIL** (`2^{28160}` loss) `[COMPUTED]` |
| **BTV26** (`arXiv:2610.12913`; **S→D**) `[LITERATURE]` | Prime `q` native; unstructured `poly(n, m, q/σ)` | **FAIL** (composite `q = 2^{13}`, no ring bound) | **FAIL** | **FAIL** (composite `q = 2^{16}`, no `R_{2^{16}}` theorem) |
| **Track B** (`MLWR/Kopis1280.lean`; **Search**) `[LEAN-PROVEN]` | `R_{2^k}`, `p \| q`, `2B ≤ K`, exact Rényi-`α` | Passes, **SUB-128b** (`42.6`b cl / `32.7`b q) `[COMPUTED]` | Passes, **SUB-128b** (`62.9`b cl / `48.9`b q) `[COMPUTED]` | **PASSES ≥ 128b PQ**: **`163.0`b cl / `145.2`b q** PK (`157.0 / 139.2` `m=6` proxy) |

### 3.2 Concrete Search-MLWR Bit-Security Loss (`CBD₁`-MLWE Source)

We use `CBD₁` as the MLWE source noise because `MLWR/Barriers.lean` proves `CBD₁` minimizes the Rényi factor `rhoAlpha` over all symmetric noise distributions with `H_∞(χ) ≥ 1` and `2B ≤ K` `[LEAN-PROVEN]`.

| Scheme (`K, N`) | Direct MLWR Core-SVP (cl / q) | Source `CBD₁`-MLWE (cl / q) | BGM+16 Thm 1 (cl / q) | Optimal Rényi-`α*` (cl / q) | **Lean Track B** (cl / q; `α, L`) |
|---|---|---|---|---|---|
| Kopis-768 PK (`8, 768`) | `189.5 / 172.0` | `162.4 / 147.3` | `-42.4 / -50.0` | `42.6 / 32.7` | *(sub-128b; `α=4, L=327`)* |
| Kopis-1024 PK (`8, 1024`) | `260.2 / 236.1` | `225.4 / 204.6` | `-52.1 / -62.5` | `62.9 / 48.9` | *(sub-128b)* |
| **Kopis-1280 PK (`64, 1280`)** | `327.3 / 297.1` | `231.0 / 209.6` | `87.1 / 76.4` | `163.1 / 145.2` | **`163.0 / 145.2`** (`α=6, L=177`) |
| **Kopis-1280 `m = 6` proxy (`64, 1536`)** | `327.3 / 297.1` | `231.0 / 209.6` | `81.4 / 70.7` | `157.1 / 139.5` | **`157.0 / 139.2`** (`α=6, L=213`) |
| Kopis-1280 `2`-PK proxy (`64, 2560`) | `327.3 / 297.1` | `231.0 / 209.6` | `58.7 / 48.0` | `136.6 / 119.7` | **`134.5 / 118.5`** (`α=4, L=155`) |

*(All Core-SVP and achievable bit security figures `[COMPUTED]`; exact Rényi power bounds `2^{177}, 2^{213}, 2^{155}` and `pBad = 2^{-1280}` `[LEAN-PROVEN]` in `MLWR/Kopis1280.lean`.)*

### 3.3 Exact Stopping Point of Track B — and Why Decision-MLWR Does Not Follow

Track B (`MLWR/Kopis1280.lean`) proves `(max 0 (advMLWR - 2^{-1280}))^6 ≤ 2^{177} · advMLWE^5` for one Kopis-1280 public key (`m = 5`, `N = 1280`) `[LEAN-PROVEN]`. Its `m = 6` theorem is **only a uniform-regressor sample-count proxy**: a real ciphertext's 6th component `cm` uses compressed `b ∈ R_p^5`, `p → T` rounding (`2^{10} → 2^6`), and the message `m`.

Three exact mathematical barriers block lifting Track B to **Decision-MLWR**:

1. **Rényi divergence is vacuous near probability `1/2` `[COMPUTED]`:** By Hölder's inequality, `P(E) ≤ (R_α^N · Q(E))^{1 - 1/α} = exp((1 - 1/α)(N · D_α - ln 2))` at `Q(E) = 1/2`. Because `N · D_α ≥ N · KL₁ = 11.51 nats > ln 2 = 0.693 nats` at Kopis-1280 (`K = 64, N = 1280`), the right-hand side stays **strictly greater than `1` for every `α > 1`** (its infimum as `α → 1⁺` is `1.000`). It gives zero bound on distinguishing advantage `|P(E) - 1/2|`.
2. **Total variation distance is almost `1` `[COMPUTED]`:** For `CBD₁` at `K = 64`, each coordinate changes bin with probability `1/128`. Across `N = 1280` coordinates, **`TVD_N = 1 - (127/128)^{1280} = 0.99995635`** (`1 - TVD_N = 2^{-14.48}`), and **`KL_N = 16.60 bits`** (`11.51 nats`). Pinsker's inequality gives `√(KL_N / 2) = 2.40 > 1` (vacuous).
3. **Search-to-Decision fails over `R_{2^k}` `[LEAN-PROVEN]`/`[LITERATURE]`/`[BELIEF/OPEN]`:** In `MLWR/Power2Ring.lean`, we proved `R_{2^k} = Z_{2^k}[X] / (X^{256} + 1)` is a local chain ring (`X^{256} + 1 ≡ (X - 1)^{256} mod 2`). It does not split into linear CRT factors, so Galois Search-to-Decision proofs (LPR, LW20, WZW21) do not apply. Moreover, `MLWR/ParityInvisibility.lean` shows the `(2)` parity ideal sits inside every good secret's ideal (`s ∈ 𝔪^ℓ` occurs with probability `2^{-ℓ}`; `s ∈ (2R_q)^ℓ` occurs with probability `pBad = 2^{-nℓ}`). Zero divisors break additive secret-shift proofs; whether any Search-to-Decision MLWR reduction exists over `R_{2^k}` at `K = 64` is open.

---

## 4. How to Put `IND-CCA2` and Ciphertext Privacy onto MLWE — and the Exact Byte Cost

If Roman wants `IND-CCA2` and ciphertext privacy (`ANO-CCA` / `PR-CT`) to reduce to **Decision-MLWE** for independent keys (`M = 1`), four design paths exist:

- **Option A1 — Pure MLWR pushed to BPR12 direct TVD:** Make `K = q / p` huge (`log₂ K ≥ 137`, so `q = 2^{147}` or `2^{148}`) so `TVD_N ≤ 2^{-128}`. Because `q` grows by `11×`, lattice security collapses unless you raise rank `ℓ` to `29–30`. Wire size explodes to **`18.8–19.4 KB`** (`6.7×–7.0×` Kopis-1024) `[COMPUTED]`.
- **Option A2 — Pure MLWR pushed to AKPW13 / BGM+16 lossy mode:** Setting `K ≥ 2 N B` alone (`q = 2^{22}`) is **invalid** because lossy mode (`A = B·C + E`) leaks `C·s` and requires min-entropy `H_∞(s) > k_lossy · 256 · log₂ q + 256` with `MLWE(256 · k_lossy, q) ≥ 128`b quantum. For `CBD₂` secrets, that forces `ℓ = 111–326` and **`71–209 KB`** (`54–158 KB` for `CBD₄`) `[COMPUTED]`.
- **Option B1 — Switch to NIST ML-KEM-768 / ML-KEM-1024 (`q = 3329`):** Gives a tight (`~1`-bit loss) **Decision-MLWE** reduction for `IND-CCA2` and **`ANO-CCA`** `[LITERATURE]`, at **`2,272 B`** (ML-KEM-768) or **`3,136 B`** (ML-KEM-1024). **Trade-off for Zcash:** Because `2^{d_u}` does not divide `3329`, ML-KEM fails **`PR-CT`** (`TVD = 0.926` for ML-KEM-768 `c₁`; `1.000` for ML-KEM-1024 `c₁`; `pk` valid in 12-bit packing with probability `2^{-230}` / `2^{-306}`) `[COMPUTED]`. Uniform wire bytes require a wrapper like **Kemeleon** `[LITERATURE]`.
- **Option B2 — Explicit-noise power-of-two MLWE (`Xiphos-MLWE`):** Send uncompressed `pk = (ρ, A·s + e mod 2^{12})` and add explicit `CBD₂` noise `e₁, e₂` *before* power-of-two compression `(d_u = 10, d_v = 4/5/6)`. Compression of a noisy MLWE sample is public post-processing, so `IND-CCA2`, `ANO-CCA`, and `PR-CT` all reduce **tightly (`~1`-bit loss) to Decision-MLWE** `[LITERATURE]`. Because `2^{d_u} | 2^{12}` and `2^{d_v} | 2^{12}`, wire packing adds **zero encoding bias** (`TVD = 0` to uniform bytes after the Decision-MLWE hop) `[COMPUTED]`.
- **Option D — Alternatives (prime NTT MLWR or randomized rounding):** Prime-modulus MLWR (LW20/WZW21) still needs `K = poly(N, B)` and reintroduces non-power-of-two wire bias `[LITERATURE]`/`[COMPUTED]`. Randomized rounding (`MLWR/Barriers.lean`: `bin05_randomized_rounding_beats_floor_capstone`) only nudges `Z₂` from `9/8` to `13/12` at `K = 8` `[LEAN-PROVEN]` and keeps `TVD_N ≈ 1` (does not reach Decision-MLWE) `[COMPUTED]`.

```mermaid
flowchart LR
  Q["Want IND-CCA2 + CT privacy on MLWE (M = 1)?"]
  Q -->|"Keep Kopis (Decision-MLWR)"| C["Kopis-1024: 2,784 B / Kopis-1280: 3,424 B"]
  Q -->|"Push pure MLWR to MLWE"| A["BPR12/BGM+16: 18.8 KB to 209 KB (impractical)"]
  Q -->|"Add explicit noise (q = 3329)"| B1["ML-KEM-768/1024: 2,272 / 3,136 B (ANO-CCA ok, breaks PR-CT)"]
  Q -->|"Add explicit noise (q = 2^12)"| B2["Xiphos-MLWE: 2,272 / 3,040 B (tight MLWE + zero wire bias)"]
```

### Concrete Byte-Cost and Security Comparison (`M = 1`, `n = 256`)

| Scheme / Option | Assumption (`IND-CCA2` + CT Privacy) | `pk` (B) | `ct` (B) | `pk + ct` (B) | Δ vs Kopis-1024 | Wire `PR-CT` Bias | Security (cl / q) & DFR |
|---|---|---:|---:|---:|---:|---|---|
| **Kopis-768** (`ℓ=3, q=2^{13}, K=8`) | Decision-MLWR | 992 | 1,088 | **2,080** | `-704` | Zero (`2^k`) | `189.5 / 172.0` MLWR; DFR `≤ 2^{-131}` `[LEAN-PROVEN]`/`[COMPUTED]` |
| **Kopis-1024** (`ℓ=4, q=2^{13}, K=8`) | Decision-MLWR | 1,312 | 1,472 | **2,784** | `0` | Zero (`2^k`) | `260.2 / 236.1` MLWR; DFR `≤ 2^{-159}` `[LEAN-PROVEN]`/`[COMPUTED]` |
| **Kopis-1280** (`ℓ=5, q=2^{16}, K=64`) | Decision-MLWR *(Search PK → MLWE)* | 1,632 | 1,792 | **3,424** | `+640` | Zero (`2^k`) | `327.3 / 297.1` MLWR (`163/145` Search PK); DFR `≤ 2^{-198}` `[LEAN-PROVEN]`/`[COMPUTED]` |
| **A1: BPR12 pure MLWR** (`ℓ=29, q=2^{147}`) | **Decision-MLWE** (`TVD ≤ 2^{-128}`) | 9,312 | 9,472 | **18,784** | `+16,000` | Zero (`2^k`) | `142.5 / 129.3` `CBD₁`-MLWE (`147`-bit math) `[COMPUTED]` |
| **A2: AKPW/BGM lossy MLWR** (`ℓ=326, q=2^{46}`) | **Decision-MLWE** (lossy `k = 10`) | 104,352 | 104,512 | **208,864** | `+206,080` | Zero (`2^k`) | `158.3 / 143.6` MLWE (`CBD₂`; `158 KB` for `CBD₄`) `[COMPUTED]` |
| **B1: ML-KEM-768** (`ℓ=3, q=3329, η=2`) | **Decision-MLWE** (tight, `~1`b) | 1,184 | 1,088 | **2,272** | `-512` | **`TVD = 0.926`** (`c₁`) | `182.2 / 165.4` MLWE; DFR `2^{-164}` `[LITERATURE]`/`[COMPUTED]` |
| **B1: ML-KEM-1024** (`ℓ=4, q=3329, η=2`) | **Decision-MLWE** (tight, `~1`b) | 1,568 | 1,568 | **3,136** | `+352` | **`TVD = 1.000`** (`c₁`) | `255.2 / 231.6` MLWE; DFR `2^{-174}` `[LITERATURE]`/`[COMPUTED]` |
| **B2: Xiphos-MLWE-768** (`ℓ=3, q=2^{12}, u_{10}, v_4, CBD_2`) | **Decision-MLWE** (tight, `~1`b) | 1,184 | 1,088 | **2,272** | `-512` | **Zero** (`2^k`) | `177.2 / 160.9` MLWE; DFR `2^{-206.6}` `[COMPUTED]` |
| **B2: Xiphos-MLWE-1024** (`ℓ=4, q=2^{12}, u_{10}, v_6, CBD_2`) | **Decision-MLWE** (tight, `~1`b) | 1,568 | 1,472 | **3,040** | `+256` | **Zero** (`2^k`) | `248.8 / 225.8` MLWE (`CBD₃`: `262.5/238.2`); DFR `2^{-190.8}` `[COMPUTED]` |

```mermaid
flowchart LR
  subgraph P2["Power-of-Two Modulus (Kopis / Xiphos-MLWE, q = 2^12 or 2^13)"]
    U1["Uniform mod 2^12"] --> C1["Drop bottom 2 bits (4 values per bin)"] --> O1["Exact uniform 10-bit wire bytes (TVD = 0)"]
  end
  subgraph PM["Prime Modulus (ML-KEM, q = 3329)"]
    U2["Uniform mod 3329"] --> C2["Compress to 10 or 11 bits (unequal bin sizes)"] --> O2["Biased wire bytes (TVD = 0.926 or 1.000; ANO-CCA holds, PR-CT fails)"]
  end
```

---

## 5. Common Misreadings to Avoid

1. **"Separate keys per address (`M = 1`) put Xiphos on MLWE."**
   - **Correction:** `M = 1` removes the `10^6`-key sample explosion and lets Kopis-1280 prove single-key **Search-MLWR** from MLWE (`163`b cl / `145`b q) `[LEAN-PROVEN]`/`[COMPUTED]`. It does **not** put `IND-CCA2`, `ANO-CCA`, `PR-CT`, or Kopis-768/1024 onto MLWE.
2. **"NIST's Saber Round 3 finalist status implies an MLWE reduction at Saber parameters (`K = 8`)."**
   - **Correction:** Saber's own Round 3 spec (`ePrint 2018/230`, 2020) proved `IND-CPA` from **Mod-LWR itself** and cited BPR12/BGM+16 only as asymptotic motivation `[LITERATURE]`. NISTIR 8413 (§4.3.4, July 2022) noted no known attack on Saber's deterministic rounding, but chose Kyber (MLWE) partly for cleaner, better-studied security foundations `[LITERATURE]`. Neither Saber nor NIST ever claimed an MLWE reduction at `K = 8`.
3. **"The FO transform turns Search-MLWR into `IND-CCA2`."**
   - **Correction:** FO turns PKE **`OW-CPA`** (recovering message `m`) into KEM `IND-CCA2` `[LITERATURE]`. Recovering `s` (`Search-MLWR`) does not imply `OW-CPA`; both Saber and `xiphos-fv-kopis1280` prove `OW-CPA` from **Decision-MLWR** `[LEAN-PROVEN]`/`[LITERATURE]`.
4. **"You can turn our Rényi Search-MLWR bound into Decision-MLWR with Pinsker or a small parameter tweak."**
   - **Correction:** At Kopis-1280 (`K = 64, N = 1280`), `TVD_N = 0.99995635`, `KL_N = 16.60 bits`, Pinsker gives `2.40 > 1`, and the Rényi bound at `Q(E) = 1/2` exceeds `1` for every `α > 1` `[COMPUTED]`. Reaching `TVD_N ≤ 2^{-128}` requires `K ≥ 2^{137.3}` (`18.8 KB` wire size).
5. **"ML-KEM gives the same wire privacy properties as Xiphos for Zcash and PIR."**
   - **Correction:** ML-KEM gives recipient anonymity (`ANO-CCA`) under Decision-MLWE because ciphertexts for `pk₀` and `pk₁` share the same bias `[LITERATURE]`. It **fails** uniform-byte pseudorandomness (`PR-CT`, `TVD = 0.926 / 1.000` on `c₁`) unless wrapped (e.g., Kemeleon) `[COMPUTED]`/`[LITERATURE]`. `Xiphos-MLWE` (`q = 2^{12}`) gives **both** tight Decision-MLWE and zero wire encoding bias.

---

## 6. Summary Decision Guide for Independent-Key Xiphos (`M = 1` + PIR)

- **If Decision-MLWR is acceptable as a direct assumption** (matching Saber's cryptanalytic basis, with `260–327`b classical Core-SVP): **Kopis-1024** (`2,784 B`) stays compact; **Kopis-1280** (`3,424 B`, `+640 B`) adds a Lean-verified single-key **Search-MLWR → MLWE** backstop (`163`b cl / `145`b q) against key-recovery attacks.
- **If `IND-CCA2` and ciphertext privacy MUST reduce to standard Decision-MLWE**: do **not** push pure MLWR into BPR12/BGM+16 (`18.8–209 KB`). Instead, add explicit noise:
  - Choose **`Xiphos-MLWE-1024`** (`3,040 B`: `+256 B` vs Kopis-1024, `-96 B` vs ML-KEM-1024) or **`Xiphos-MLWE-768`** (`2,272 B`: matches ML-KEM-768) if Zcash needs **uniform wire bytes (`PR-CT`)** without a Kemeleon wrapper.
  - Choose **NIST ML-KEM-768/1024** (`2,272 B` / `3,136 B`) if standardization and `ANO-CCA` matter more than raw `PR-CT` uniformity (or pair ML-KEM with Kemeleon).
