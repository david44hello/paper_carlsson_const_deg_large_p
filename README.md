# Constant-Degree and Large-Prime Cases of Carlsson's (1986) Rank Conjecture Hold

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2027-01-02)  
**Permanent record:** https://mathpreprints.org/ZBDXQ.WFVNP  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25888808  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25869365

## Abstract

Let p ≥ 3 be an odd prime, h ≥ 4, and E = (ℤ/p)^h act freely on a connected nonempty finite E-CW complex X with ordinary mod-p cohomology M = H*(X; k) over the algebraic closure k of 𝔽_p. Carlsson's (1986) rank conjecture predicts dim_k M ≥ 2^h without dimension, Poincaré duality, or trivial-action hypotheses. Across earlier higher-codimension Chow-obstruction results at odd transgression degrees n = 2d₀ − 1 ≥ 1, every degree threshold for arbitrary generic homology rank a ≥ 1 grew at least linearly in the cyclic norm rank B = b_max(M) (from n ≥ 2p^(B−1) + 1 down to n ≥ 2.89 B), every polynomial-root obstruction stopped at n ≥ 3, blowup-free bundle methods required dim V₀, dim W₀, codim(Z_drop) ≥ t₁ + 1, and the trivial-norm prime threshold stood at p ≥ 2^h − 1. We break all four barriers via interlocking geometric and modular-representation-theoretic mechanisms: (1) dual-bundle Segre generating duality, lacunary hook-Schur Pringsheim confinement (with an alternating-parity hook-Schur refinement), and ambient-restriction Chow decoupling on L₀ ≅ ℙ^(t₁) ⊆ M₀ ≅ ℙ^m ⊆ ℙ(V₀) ∖ Z_drop, slashing the arbitrary-a degree threshold to O(1) across single-stage and singular multi-stage nonlinear towers (n ≥ 11 for m ≥ t₁, n ≥ 7 for m ≥ 2t₁, n ≥ 5 for m ≥ (5/2)t₁, and all odd n ≥ 3 for m ≥ 5t₁ or t₁ ≤ 3) alongside dual sharpness at t₁ = m = 4 (including a golden-ratio pentagonal extremizer) and in codimension t₁; (2) exact acyclic Betti Chern resolution, dual-bundle boundary rigidity (c_(t₁)(G) = 0), and finite-m right-half-plane confinement, penetrating the n = 1 barrier across all odd primes p ≥ 3, all a ≥ 1, and all t₁ ≥ 1 (eliminating τ_low < a for t₁ ≤ 2, τ_low ≤ a/2 for t₁ = 3, and arbitrary-rank τ_low ≤ θa for any θ < 1 once m ≥ α(θ)t₁, e.g. m ≥ 5t₁ for τ_low ≤ 0 and m ≥ 11, 16, 21 for t₁ = 4, 5, 6, while forcing universal tail Betti floors ≥ 4 / ≥ 5 and c_(t₁)(G) = 0 at a = 1); (3) characteristic-free incidence extraction and the exact cyclic and graded multi-vector norm-support dimension theorems over k(ℤ/p)^r (dim_k N ≥ p + r − 1 for all r ≥ 2, sharp dim_k N ≥ 1 + r(p − 1) for r = 2, 3, 4 at every prime p ≥ 2 and for r = 5, p = 3, and graded multi-vector bound dim_k N ≥ tp + (r − 1)(p − 1), sharp at r = 2); (4) sub-t₁ corank-q Chow truncation, lowering dim V₀, dim W₀, codim(Z_drop) below t₁ + 1 down to ≥ 2 with zero rank-drop hypothesis at full rank a = t₁ (d₀ ≤ t₁ at r = 1, d₀ ≤ 3 at r = t₁, and all-degree n ≥ 1 elimination for τ_low ≤ t₁); and (5) parity-balanced resolution-rank collapse, proving c_i(X) ≥ r_eff unconditionally at all odd n ≥ 1 down to Mersenne primes p ≥ 2^(h−1) − 1, eliminating all 1 ≤ c < r_eff components at all odd n ≥ 1 for p ≥ 2^(h−2) with zero rank-drop hypothesis (under W₀/ker_E at c = 1), establishing 4× single-degree n = 1 collapse for h ≥ 5, p ≥ 2^(h−3) + 1 at a = 1 (or a_max = 1, under W₀/ker_E and codim(Z_drop) ≥ 4), and settling non-Poincaré-duality h = 5 regimes at p ≥ 11, p = 7 (all 1 ≤ c < r_eff, both rank 2 and rank 4, all odd n ≥ 1, zero rank-drop), and p = 5 (n = 1, all c = 1 profiles except total-rank-4 shape (2, 2), under W₀/ker_E, rank-drop, and generic-point annihilation for (2, 2), (2, 3), (3, 2)). Assembling these mechanisms yields unified sub-(h − 3) constant-degree, all-degree (n ≥ 1), and large-prime Carlsson rank theorems dim_k M ≥ 2^h; the unrestricted odd-prime topological Carlsson conjecture remains open.

## Contents

- `paper/carlsson_const_deg_large_p_v2.pdf`: the paper (v2, 45 pages).
- `paper/carlsson_const_deg_large_p_v2.tex`: its LaTeX source.
- `lean/`: Lean 4 formalization files (see `lean/README.md`).
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_carlsson_const_deg_large_p/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_carlsson_const_deg_large_p/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2027-01-01 15:15:08 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982637** (`2027-01-01 16:18:49 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_carlsson_const_deg_large_p/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_carlsson_const_deg_large_p/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2027-01-02 04:34:09 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982715** (`2027-01-02 05:07:09 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
