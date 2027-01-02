# Constant-Degree and Large-Prime Cases of Carlsson's (1986) Rank Conjecture Hold

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2027-01-02)  
**Permanent record:** https://mathpreprints.org/ZBDXQ.WFVNP  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25893654  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25869365

## Abstract

Let p ≥ 3 be an odd prime, h ≥ 4, and E = (ℤ/p)^h act freely on a connected nonempty finite E-CW complex X with ordinary mod-p cohomology M = H*(X; k) over k = F̄_p. Carlsson's (1986) rank conjecture predicts dim_k M ≥ 2^h without dimension, Poincaré duality, or trivial-action hypotheses. Across earlier Chow-obstruction results at odd transgression degrees n = 2d_0 − 1 ≥ 1, every degree threshold for arbitrary generic homology rank a ≥ 1 grew at least linearly in B = b_max(M), every polynomial-root obstruction stopped at n ≥ 3, blowup-free bundle methods required dim V_0, dim W_0, codim(Z_drop) ≥ t_1 + 1, and every prime-threshold collapse weakened at small primes (stopping at p ≥ 2^h − 1). We break all five barriers via six interlocking mechanisms: (1) dual-bundle Segre generating duality, lacunary hook-Schur Pringsheim confinement (with an alternating-parity refinement), and ambient-restriction Chow decoupling, slashing the arbitrary-a degree threshold to O(1) across single- and multi-stage nonlinear towers (n ≥ 11 for m ≥ t_1, 7 for 2t_1, 5 for (5/2)t_1, and all odd n ≥ 3 for m ≥ 5t_1 or t_1 ≤ 3) with dual sharpness at t_1 = m = 4; (2) acyclic Betti Chern resolution, dual-bundle boundary rigidity, and the Characteristic-Free Schur–Hurwitz Half-Plane and Dual Strip Theorem (over any algebraically closed field of arbitrary characteristic, m ≥ max(t, C(t,2)) forces Re(α_i) ≥ 0 and dual-pair strip 0 ≤ Re(α_i), Re(β_i) ≤ δ, sharp at m = t ≥ 4 via T_{P^t}(−1) and at t = 4, m = 5, with |β_i| ≤ δ at t = m = 2 and ≤ √2 δ at t = m = 3), eliminating all τ_low(D', d) ≤ a (including r_1 = 0) across all odd n ≥ 1, t_1, a ≥ 1, and odd p ≥ 3 at m ≥ max(t_1, C(t_1,2)) (d_0 ≤ a) plus τ_low ≤ θa (θ < 1) at linear m ≥ α(θ) t_1; (3) Kronecker–Schur small-prime bundle collapse and characteristic-free Porteous multi-vector extraction: whenever |β_i| < p (unconditional at t_1 = m = 2 for all odd p ≥ 3, t_1 = m = 3 at p = 3, and m ≥ α_KS(p) t_1 with α_KS(3) = 10), the n = 1 Chow factor collapses to Q_a(γ) = γ^a, forcing τ_low(M, d) ≥ 2a, c_{t_1−a+1}(G) = ⋯ = c_{t_1}(G) = 0, and an a-dimensional simultaneous norm-support subspace V_sub ⊆ M^{d+1}; (4) exact cyclic and multi-vector norm-support dimension theorems over k(ℤ/p)^r (ungraded dim_k N ≥ tp + r − 1 for all r, t, p; sharp cyclic 1 + r(p − 1) at r ≤ 4 all p and r = 5, p = 3; Loewy-≤ p / graded tp + (r − 1)(p − 1); and sharp ungraded 8 at r = 2, t = 2, p = 3); (5) sub-t_1 corank-q Chow truncation, lowering dim V_0, dim W_0, codim(Z_drop) below t_1 + 1 with zero rank-drop at a = t_1; and (6) parity-balanced resolution-rank and single-parity Kronecker–Schur collapse (a(p + 2) + m + 2 ≥ 2^{h−1}), proving c_i(X) ≥ r_eff down to Mersenne primes p ≥ 2^{h−1} − 1, zero-rank-drop elimination at p ≥ 2^{h−2} (W_0 / ker_E at c = 1), 4× single-degree n = 1 collapse at p ≥ 2^{h−3} + 1, and non-Poincaré-duality h = 5 closure at p ≥ 11, p = 7 (zero rank-drop, all odd n ≥ 1), p = 5 (n = 1, closing all a = t_1 = 2 and balanced (2, 2) on P²), and p = 3 on P³ (closing a = t_1 = 3, forcing zero slack at a = 2, t_1 ∈ {2, 3}, and closing those with Loewy length ≤ 3). Unified Carlsson rank theorems dim_k M ≥ 2^h follow; the unrestricted odd-prime conjecture remains open.

## Lean 4 Verification

Lean source link (when available): https://github.com/david44hello/paper_carlsson_const_deg_large_p/tree/main/lean

## Contents

- `paper/carlsson_const_deg_large_p_v3.pdf`: the paper (v3, 57 pages).
- `paper/carlsson_const_deg_large_p_v3.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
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
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_carlsson_const_deg_large_p/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_carlsson_const_deg_large_p/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2027-01-02 09:30:07 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982751** (`2027-01-02 10:03:37 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
