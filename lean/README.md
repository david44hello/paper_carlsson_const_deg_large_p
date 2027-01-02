<!-- LIVE-LINKS-START -->
**Lean 4 checked all proofs. Comparator matched all 29 compared declarations to their standalone Lean statements. nanoda checked the exported proof terms.**

**Partial formalization.** Of the 36 claim rows in [CLAIM_MAP.tsv](CLAIM_MAP.tsv) (29 mapped comparison rows and 7 unmapped rows across Sections 2–5 of version 1 of the paper), this package proves in full the algebraic, combinatorial, analytic, and linear-algebraic cores of Lemma 2.1(b)–(c), Lemma 2.2, Theorem 2.3(a)–(d), Proposition 2.4(a), Remark 4.3, and the algebraic/combinatorial parts of Proposition 2.4(b), Theorem 3.1, Proposition 3.2, Theorem 4.1(a)–(e), Corollary 4.2, and Theorems 5.1–5.2. The 7 unmapped rows—geometric basepoint-free Segre positivity on projective space (Lemma 2.1(a)), scheme-theoretic two-factor Chow rings and cyclic perfection (Theorem 3.1, Proposition 3.2), the Borel spectral sequence and New Intersection Theorem (Theorem 4.1), and the topological Carlsson rank transfer to `dim_k M >= 2^h` (Corollary 4.2, Theorems 5.1–5.2)—together with the scheme-theoretic blowup construction in Proposition 2.4(b) are outside the comparison scope of this package.

All 29 compared proofs add no custom Lean axioms and take no external theorems as hypotheses beyond the explicitly stated mathematical premises of each theorem.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean verified all 29 compared proofs and supporting modules. | Passed |
| Comparator | All 29 compared theorems match their standalone Lean statements. | Passed |
| nanoda | Independent kernel checked the exported proof terms. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_carlsson_const_deg_large_p/
<!-- LIVE-LINKS-END -->

# Constant-Degree and Large-Prime Cases of Carlsson's (1986) Rank Conjecture Hold

Dave Goel · The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_carlsson_const_deg_large_p) ([Paper, version 1](https://doi.org/10.5281/zenodo.25869366)).

The [claim map](CLAIM_MAP.tsv) tracks all 36 claim rows across Sections 2–5 of version 1 of the paper (29 mapped comparison rows and 7 unmapped geometric/topological remainder rows).

Theorem numbers as in version 1 of the paper.

## Formalized and compared results (29 declarations across Sections 2–5)

### Section 2 · Dual-bundle Segre duality, lacunary hook-Schur multiplication, Pringsheim confinement, and sharpness

- **Lemma 2.1(b)–(c):** `CarlssonSegre.dualChernRel_from_roots`, `CarlssonSegre.segre_duality_identity`, `CarlssonSegre.segre_chern_universal_caps` (splitting-principle dual Chern relation, exact power-series identity `(1 - δ x)^{-t₁} = c_G(x/(1 - δ x)) c_F(-x)^{-1} = c_F(x/(1 - δ x)) c_G(-x)^{-1}`, and universal binomial Segre–Chern caps). Basepoint-free geometric Segre positivity on `ℙ^m_k` (Lemma 2.1(a)) is outside this package.
- **Lemma 2.2:** `CarlssonSegre.lacunary_segre_multiplication`, `CarlssonSegre.pieri_hook_schur`, `CarlssonSegre.hook_coeff_eq_hook_schur` (lacunary polynomial multiplication `P_F(z) Q_m(z)`, constructive SSYT proof of Stanley's hook-Schur Pieri rule `e_b h_a = s_{(a,1^b)} + s_{(a+1,1^{b-1})}`, and hook-Schur identification `H_{m,j}(F) = s_{(m+1,1^{j-1})}(α)`).
- **Theorem 2.3(a)–(d):** `CarlssonSegre.finite_m_pringsheim_abstract`, `CarlssonSegre.R_abs_values_and_limit`, `CarlssonSegre.finite_m_pringsheim_sharp`, `CarlssonSegre.R_sharp_values`, `CarlssonSegre.low_rank_exact_confinement_t1`, `CarlssonSegre.low_rank_exact_confinement_t2`, `CarlssonSegre.low_rank_exact_confinement_t3`, `CarlssonSegre.universal_odd_degree_thresholds` (abstract and sharpened `t₁`-independent complex-root confinement, exact values and `lim_{α → ∞} R_abs(α) = 1`, exact low-rank bounds for `t₁ = 1, 2, 3`, and all universal `B`-independent odd-degree thresholds).
- **Proposition 2.4(a)–(b):** `CarlssonSegre.sharpness_t3`, `CarlssonSegre.sharpness_t4_p11`, `CarlssonSegre.sharpness_toeplitz_injective_iff`, `CarlssonSegre.sharpness_blowup_ring` (exact dual sharpness pairs at `t₁ = 3` and `t₁ = 4, m = 4, p = 11`, Toeplitz matrix exact rank-drop locus over any field, and Fulton blowup Chow-ring intersection numbers with even-`t₁` dual failure). The scheme-theoretic blowup construction `Bl_P ℙ^{t₁}` is outside this package.

### Section 3 · Ambient-restriction Chow elimination and rank-floor barrier (algebraic cores)

- **Theorem 3.1 (algebraic core):** `CarlssonSegre.chow_factorization_degree_elimination` (from the truncated Whitney sum relation `c(E₁^∨(1)) ≡ c(Q) c(E)(-D_n H₁) (mod H₁^{t₁ + 1})` and nonnegative dual Segre data on `ℙ^m`, proves existence of a complex root `u₀` of `P_rec` with `‖u₀‖ ≥ p d₀` and all constant-degree elimination bounds). The geometric two-factor Chow-ring isomorphism and cyclic perfection bridge are outside this package.
- **Proposition 3.2 (algebraic core):** `CarlssonSegre.rank_floor_divisorial_elimination` (over any algebraically closed field `k`, proves `Z_{<a}(M) ⊆ V(P)`, rank-attainment when `span(P) ≠ ⊥`, and divisorial nullity elimination via Hilbert's Nullstellensatz and Krull's Principal Ideal Theorem when `a ≥ 1` and `ht(span(P)) ≥ 2`). The geometric cyclic-perfection realization on `ℙ(V₀)` is outside this package.

### Section 4 · Parity-Euler total-norm-rank collapse, small-rank classification, and prime table (algebraic/combinatorial cores)

- **Theorem 4.1(a)–(e) (algebraic/linear-algebraic/combinatorial core):** `CarlssonSegre.nilpotent_norm_rank_bound`, `CarlssonSegre.euler_parity_and_total_norm_rank_cap`, `CarlssonSegre.parity_euler_T_le_1_collapse`, `CarlssonSegre.krull_codim_lower_bound`, `CarlssonSegre.parity_euler_small_rank_classification`, `CarlssonSegre.simultaneous_zariski_max_rank`, `CarlssonSegre.double_triple_end_caps`. The Borel spectral sequence (`p^h ∣ χ(M)`), cyclic perfection, and the New Intersection Theorem / mixed-parity floor bridge are outside this package.
- **Corollary 4.2 (arithmetic) and Remark 4.3 (in full):** `CarlssonSegre.h5_nonpd_and_prime_table` (all exact `⌊(2^h - 2)/p⌋` prime thresholds for `h = 5, 6, 7, 8`). The topological `h = 5` Carlsson rank conclusions are outside this package.

### Section 5 · Unified σ-transfer combinatorial assembly

- **Theorems 5.1 & 5.2 (combinatorial σ-transfer core):** `CarlssonSegre.sigma_transfer_assembly` (single-stage and multi-stage `σ(X) = min_q (r_q + ∑_{j > q} c_j) ≥ h_eff`). The topological Loewy–exterior transfer to `dim_k M ≥ 2^h` is outside this package.

The [standalone statements](RegistryChallenge.lean) give all hypotheses. The [audit](AUDIT.md) lists the kernel axioms used by each proof.

## What to read

- [Defs.lean](CarlssonSegre/Defs.lean): shared definitions for all 29 compared statements.
- [SegreDuality.lean](CarlssonSegre/SegreDuality.lean): proofs of Lemma 2.1(b)–(c), Lemma 2.2 (including constructive SSYT hook-Schur Pieri rule), and a compiled non-vacuous witness.
- [Sharpness.lean](CarlssonSegre/Sharpness.lean): proofs of Proposition 2.4(a)–(b).
- [Pringsheim.lean](CarlssonSegre/Pringsheim.lean): proofs of Theorem 2.3(a)–(d).
- [AmbientElim.lean](CarlssonSegre/AmbientElim.lean): proofs of the algebraic cores of Theorem 3.1 and Proposition 3.2, and a compiled non-vacuous witness.
- [ParityEuler.lean](CarlssonSegre/ParityEuler.lean): proofs of the algebraic, linear-algebraic, and combinatorial cores of Theorem 4.1(a)–(e), Corollary 4.2, Remark 4.3, and Theorems 5.1–5.2, plus compiled non-vacuous witnesses.
- [Guide](WHAT_TO_READ.md): proof architecture, assumptions, and verification details.

## How to verify

Use Lean 4.37.1 with the pinned Mathlib revision in [lake-manifest.json](lake-manifest.json). Run these commands from this `lean/` directory, keeping the repository layout intact.

```sh
./scripts/check.sh
export PATH="$(lean --print-prefix)/bin:$PATH"
lake --no-cache comparator --config=comparator.json
```

Expected final output:
- `./scripts/check.sh` ends with `PASS Build, source scan and mapped declaration audit.`
- `lake --no-cache comparator --config=comparator.json` ends with `Your solution is okay!`

The template in `RegistryChallenge.lean` deliberately leaves the 29 compared proofs open; `RegistrySolution.lean` imports `CarlssonSegre` and never imports the template.

## Rights

Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](../LICENSE).
