# Constant-Degree and Large-Prime Cases of Carlsson's (1986) Rank Conjecture Hold

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2027-01-01)  
**Permanent record:** https://mathpreprints.org/ZBDXQ.WFVNP  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25869366  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25869365

## Abstract

Let p ≥ 3 be an odd prime, h ≥ 4, and E = (ℤ/p)^h act freely on a connected nonempty finite E-CW complex X with ordinary mod-p cohomology M = H*(X; k) over the algebraic closure k of 𝔽_p. Carlsson's (1986) rank conjecture predicts dim_k M ≥ 2^h without dimension, Poincaré duality, or trivial-action hypotheses. Across earlier higher-codimension Chow-obstruction results at odd transgression degrees n = 2d₀ − 1 ≥ 1, every degree threshold for arbitrary generic homology rank a ≥ 1 grew at least linearly in the cyclic norm rank B = b_max(M) (from n ≥ 2p^(B−1) + 1 down to n ≥ 2.89 B), while every root-confinement obstruction stopped at n ≥ 3 and the trivial-norm collapse required p ≥ 2^h − 1. We break both barriers by introducing three self-contained mechanisms: (1) dual-bundle Segre generating duality and lacunary hook-Schur Pringsheim confinement for globally generated rank-t₁ dual pairs (F, G = F^∨(δ)) on ℙ^m_k (m ≥ t₁), establishing universal Segre–Chern caps and t₁-independent complex-root confinement |z₀| < R(m/t₁) δ with R(α) → 1 as α → ∞, together with exact minimal-dimension elimination of all odd n ≥ 3 for t₁ = 1, 2, 3 and dual sharpness at t₁ = 4, m = 4 and in codimension t₁ for every even t₁ ≥ 2; (2) ambient-restriction Chow decoupling, restricting L₀ ≅ ℙ^(t₁) ⊆ M₀ ≅ ℙ^m ⊆ ℙ(V₀) ∖ Z_drop to deliver m-th order Segre positivity at zero extra dim W₀ = t₁ + 1 cost in both single-stage and singular multi-stage nonlinear towers—slashing the degree threshold for all a ≥ 1, all B ≥ 1, and all p | d₀ to O(1) (n ≥ 11 for m ≥ t₁, n ≥ 7 for m ≥ 2t₁, n ≥ 5 for m ≥ (5/2)t₁, and all odd n ≥ 3 for m ≥ 5t₁ under the subspace, ker_E, and rank-drop codimension hypotheses)—alongside a rank-floor codimension barrier eliminating scalar-factor-divisible norm matrices at all odd n ≥ 1 whenever the restricted transgression height is at least 2; and (3) parity-Euler total-norm-rank collapse, using χ(M) = 0 and T(M; u) ≤ ⌊(2^h − 2)/p⌋ to prove H*(M, m_y) = 0 whenever P_y|_(V₀) ≢ 0 for p ≥ 2^(h−1) (yielding unconditional c₁(X) ≥ r₁(X) at n = 1 with zero hypotheses on X), to eliminate components of codimension 2 ≤ c < r_eff at all n ≥ 1 and c = 1 at all n ≥ 3 with zero rank-drop hypothesis for p ≥ 2^(h−2) (under the W₀ and ker_E hypotheses), and to eliminate 3 ≤ c < r_eff at all n ≥ 1 for p ≥ 2^(h−3) as well as c = 2 at all n ≥ 3 for 6p > 2^h − 2 (under the W₀, ker_E, and codimension-4 rank-drop hypotheses). Assembling these mechanisms yields unified sub-(h − 3) constant-degree and large-prime Carlsson rank theorems dim_k M ≥ 2^h, including new non-Poincaré-duality h = 5 regimes; the unrestricted odd-prime topological Carlsson conjecture remains open.

## Contents

- `paper/carlsson_const_deg_large_p_v1.pdf`: the paper (v1, 19 pages).
- `paper/carlsson_const_deg_large_p_v1.tex`: its LaTeX source.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2027-01-01 15:15:08 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982637** (`2027-01-01 16:18:49 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
