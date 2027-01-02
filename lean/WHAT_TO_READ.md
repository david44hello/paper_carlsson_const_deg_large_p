# Constant-Degree and Large-Prime Cases of Carlsson's (1986) Rank Conjecture Hold

Dave Goel · Version 1 partial formalization (Sections 2–5: Lemma 2.1(b)–(c), Lemma 2.2, Theorem 2.3(a)–(d), Proposition 2.4(a)–(b), Theorem 3.1 algebraic core, Proposition 3.2 algebraic core, Theorem 4.1(a)–(e) algebraic/combinatorial core, Corollary 4.2 arithmetic / Remark 4.3, Theorems 5.1–5.2 σ-transfer assembly)

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## Exact scope and external hypotheses

This is a **partial formalization** covering 29 compared declarations across 36 rows of [CLAIM_MAP.tsv](CLAIM_MAP.tsv) (29 mapped comparison rows and 7 unmapped rows). All 29 compared proofs add no custom Lean axioms (relying only on Lean's three standard axioms) and take no external theorems as hypotheses beyond the explicitly stated mathematical hypotheses of each theorem.

1. **Proved in full (21 compared declarations, marked `PROVED` in `CLAIM_MAP.tsv`):**
   - Lemma 2.1(b)–(c): `dualChernRel_from_roots`, `segre_duality_identity`, `segre_chern_universal_caps`.
   - Lemma 2.2: `lacunary_segre_multiplication`, `pieri_hook_schur`, `hook_coeff_eq_hook_schur`.
   - Theorem 2.3(a)–(d): `finite_m_pringsheim_abstract`, `R_abs_values_and_limit`, `finite_m_pringsheim_sharp`, `R_sharp_values`, `low_rank_exact_confinement_t1`, `low_rank_exact_confinement_t2`, `low_rank_exact_confinement_t3`, `universal_odd_degree_thresholds`.
   - Proposition 2.4(a) and 2.4(b) Toeplitz locus: `sharpness_t3`, `sharpness_t4_p11`, `sharpness_toeplitz_injective_iff`.
   - Theorem 4.1 linear-algebraic, Krull-height, and Zariski-open components: `nilpotent_norm_rank_bound`, `krull_codim_lower_bound`, `simultaneous_zariski_max_rank`, `double_triple_end_caps`.
2. **Algebraic, linear-algebraic, and combinatorial cores of geometric/topological results (8 compared declarations, marked `PARTIAL` in `CLAIM_MAP.tsv`):**
   - Proposition 2.4(b) blowup ring calculation: `sharpness_blowup_ring` (works directly in `ℤ[H, E]` with the Fulton blowup top-degree intersection functional `H^{t₁} ↦ 1`, `E^{t₁} ↦ (-1)^{t₁ - 1}`; the scheme-theoretic blowup construction `Bl_P ℙ^{t₁}` is not formalized).
   - Theorem 3.1: `chow_factorization_degree_elimination` (works from the truncated Whitney sum relation `c(E₁^∨(1)) ≡ c(Q) c(E)(-D_n H₁) (mod H₁^{t₁ + 1})` and nonnegative dual Segre data).
   - Proposition 3.2: `rank_floor_divisorial_elimination` (proves the pointwise rank-floor elimination and divisorial nullity barrier over any algebraically closed field via Hilbert's Nullstellensatz and Krull's Principal Ideal Theorem).
   - Theorem 4.1(a)–(e): `euler_parity_and_total_norm_rank_cap`, `parity_euler_T_le_1_collapse`, `parity_euler_small_rank_classification` (alongside the four `PROVED` components listed above).
   - Corollary 4.2 & Remark 4.3: `h5_nonpd_and_prime_table` (exact arithmetic bounds for `⌊(2^h - 2)/p⌋`, proving Remark 4.3 in full and the arithmetic core of Corollary 4.2).
   - Theorems 5.1 & 5.2: `sigma_transfer_assembly` (single- and multi-stage `σ(X) ≥ h_eff` inequality).
3. **Outside the scope of this package (7 unmapped rows in `CLAIM_MAP.tsv`):**
   - Lemma 2.1(a): geometric basepoint-free Segre positivity `S_k(F) ≥ 0, S_k(G) ≥ 0` for globally generated vector bundles on `ℙ^m_k`.
   - Theorem 3.1 and Proposition 3.2 geometric bridges: scheme-theoretic two-factor Chow-ring isomorphism `CH^*(Ω₀)/D_n`, ambient restriction on `ℙ(V₀) \ Z_drop`, and cyclic perfection.
   - Theorem 4.1 topological/commutative-algebraic bridges: Borel spectral sequence of a free `(ℤ/p)^h`-action on a finite `E`-CW complex (yielding `p^h ∣ χ(M)`), cyclic perfection of `(D'_K, m_y)`, and the Roberts/Peskine–Szpiro New Intersection Theorem / mixed-parity total-rank floor.
   - Corollary 4.2 and Theorems 5.1–5.2 topological rank conclusions: transfer from `σ(X) ≥ h_eff(X)` to `dim_k H^*(X; k) ≥ 2^h`.

## Proof architecture by module

### Shared definitions ([Defs.lean](CarlssonSegre/Defs.lean))

Defines every object appearing in the 29 compared statements: Chern polynomials and power series (`chernPoly`, `chernPolyNeg`, `chernSeries`, `chernSeriesNeg`), inverse shift series (`invOneSubDelta`, `xDivOneSubDelta`), signed Segre series and coefficients (`segreSeries`, `segreCoeff`), the dual Chern relation (`DualChernRel`), root-generated Chern polynomials (`chernPolyFromRoots`), reversed/reciprocal/twisted Chern polynomials (`revChernPoly`, `recChernPoly`, `twistedChernPoly`), truncated Segre polynomials (`truncSegrePoly`), lacunary hook coefficients (`hookCoeff`), elementary/complete homogeneous symmetric sums (`elemSymm`, `completeHomog`), semistandard Young tableaux of hook shape (`HookSSYT`, `hookSchur`), Pringsheim confinement radii (`R_abs`, `y_star`, `R_sharp`), Toeplitz matrix (`toeplitzMatrix`), Fulton blowup intersection functional (`blowupInt`), Euler characteristic (`eulerChar`), nilpotent cyclic norm rank (`nilpNormRank`), mixed-parity rank floor (`mixedParityFloor`), exact-complex rank profiles (`profileFromRanks`), and the transfer term (`sigmaTerm`).

### Section 2 · Segre duality and hook-Schur multiplication ([SegreDuality.lean](CarlssonSegre/SegreDuality.lean))

1. **Lemma 2.1(b)–(c):** Establishes symmetry of `DualChernRel`, verifies `DualChernRel` from complex Chern roots `(α_i, δ - α_i)` via polynomial substitution (`dualChernRel_from_roots`), proves the formal power-series generating identity `(1 - δ x)^{-t₁} = c_G(x/(1 - δ x)) c_F(-x)^{-1} = c_F(x/(1 - δ x)) c_G(-x)^{-1}` (`segre_duality_identity`), and extracts the universal binomial caps `S_k(F), S_k(G) ≤ C(t₁ + k - 1, k) δ^k` and `N_r, M_r ≤ C(t₁ + r - 1, r) δ^r` from nonnegativity of the product terms (`segre_chern_universal_caps`).
2. **Lemma 2.2:** Proves the lacunary polynomial identity `P_F(z) Q_m(z) = z^{m+t₁} - ∑_{j=1}^{t₁} (-1)^{j-1} H_{m,j}(F) z^{t₁ - j}` directly by coefficient extraction (`lacunary_segre_multiplication`). Constructs an explicit bijection on `HookSSYT` proving Stanley's hook-Schur Pieri rule `e_b(α) h_a(α) = s_{(a,1^b)}(α) + s_{(a+1,1^{b-1})}(α)` (`pieri_hook_schur`), identifies `S_k(F) = h_k(α)` via the formal power-series generating function, and telescopes the alternating sum to prove `H_{m,j}(F) = s_{(m+1,1^{j-1})}(α)` (`hook_coeff_eq_hook_schur`).
3. Includes the compiled non-vacuity witness `witness_dual_segre_t2`.

### Section 2 · Dual sharpness ([Sharpness.lean](CarlssonSegre/Sharpness.lean))

1. **Proposition 2.4(a):** Computes the exact Segre recurrence for `t₁ = 3` (`c_F(t) = 1 + 3 δ t + 3 δ² t²`, `c_G(t) = 1 + δ³ t³`, attaining `‖z₀‖ = √3 · δ`, `sharpness_t3`) and `t₁ = 4, m = 4, p = 11` (`c_F(t) = 1 + 36 t + 490 t²`, `c_G(t) = 1 + 4 t + 10 t² + 3000 t³ + 23000 t⁴`, attaining `‖u₀‖² = 527 > 484 = (2 · 11)²`, `sharpness_t4_p11`).
2. **Proposition 2.4(b):** Identifies multiplication by `toeplitzMatrix t₁ x` with polynomial multiplication in `k[X]` to prove injectivity iff `x ≠ 0` over every field `k` (`sharpness_toeplitz_injective_iff`), and computes `blowupInt t₁ ((H - E)^r H^{t₁ - r})` in `ℤ[H, E]` for all `t₁ ≥ 2`, showing `N_r = C(t₁, r)` for `r < t₁`, `N_{t₁} = 0`, `P(z) = (z + 1)^{t₁} - 1`, and for even `t₁ ≥ 2` both `M_{t₁} = -1 < 0` and `P_F(2) = 0` (`sharpness_blowup_ring`).

### Section 2 · Finite-`m` Pringsheim root confinement ([Pringsheim.lean](CarlssonSegre/Pringsheim.lean))

1. **Theorem 2.3(a)–(b):** Combines the lacunary identity `lacunary_segre_multiplication`, the universal Segre–Chern caps `segre_chern_universal_caps`, and a finite exponential tilt `y ∈ (0, 1)` (using a direct finite binomial-sum bound, requiring no infinite-series Cauchy products) to prove `‖z₀‖ < R_abs(m/t₁) δ` (`finite_m_pringsheim_abstract`) and, under `N_r ≤ C(t₁, r) δ^r`, `‖z₀‖ < R_sharp(m/t₁) δ` (`finite_m_pringsheim_sharp`). Proves all concrete values and `Filter.Tendsto R_abs atTop (nhds 1)` (`R_abs_values_and_limit`) and the sharpened thresholds `R_sharp 1 = 3 + 2√2 < 6`, `R_sharp 2 < 10/3`, `R_sharp (5/2) < 3`, `R_sharp 3 < 3`, `R_sharp 5 < 2` (`R_sharp_values`; at `α = 2`, the rational certificate `y = 5/8` strictly improves on `y = 3/5`, proving `R_sharp 2 < 10/3`).
2. **Theorem 2.3(c)–(d):** Proves exact low-rank complex root bounds for `t₁ = 1, 2, 3` (`low_rank_exact_confinement_t1`, `t2`, `t3`) and derives every `B`-independent odd-degree bound for roots of `P_rec(u) = 0` with `‖u₀‖ ≥ p d₀` (`universal_odd_degree_thresholds`).

### Section 3 · Ambient-restriction elimination and rank-floor barrier ([AmbientElim.lean](CarlssonSegre/AmbientElim.lean))

1. **Theorem 3.1 algebraic core (`chow_factorization_degree_elimination`):** From the truncated Whitney factorization `c(E₁^∨(1)) ≡ c(Q) c(E)(-D_n H₁) (mod H₁^{t₁ + 1})`, reverses the polynomial factors over `ℂ` to extract a root `u₀` of `P_rec(u) = 0` with `‖u₀‖ ≥ D_n = p d₀` (via root-product modulus on `ℂ`) and applies `universal_odd_degree_thresholds`. Includes `witness_chow_factorization_p5`.
2. **Proposition 3.2 algebraic core (`rank_floor_divisorial_elimination`):** Uses `MvPolynomial.funext` and Hilbert's Nullstellensatz (`MvPolynomial.vanishingIdeal_zeroLocus_eq_radical`) together with Krull's Principal Ideal Theorem (`Ideal.height_le_spanRank_toENat_of_mem_minimalPrimes`) to show that any non-unit common divisor `f` of the entries of `M` forces `ht(span(P)) ≤ ht((f)) ≤ 1`, contradicting `ht(span(P)) ≥ 2`.

### Sections 4 & 5 · Parity-Euler collapse, prime table, and σ-transfer ([ParityEuler.lean](CarlssonSegre/ParityEuler.lean))

1. **Theorem 4.1(a)–(e):** Proves `p * rank(T^{p-1}) ≤ dim_k V` via the chain `im(T^{p-1}) ⊆ ⋯ ⊆ im(T) ⊆ V` and rank–nullity (`nilpotent_norm_rank_bound`), Euler-characteristic vanishing and parity/total-rank caps (`euler_parity_and_total_norm_rank_cap`), the `T ≤ 1` collapse (`parity_euler_T_le_1_collapse`), Krull's Height Theorem for linear transgression maps (`krull_codim_lower_bound`), the complete small-rank classification for `T ≤ 3, 5, 7` (`parity_euler_small_rank_classification`), simultaneous Zariski-open attainment of maximal ranks for finite families of polynomial matrices over any infinite field (`simultaneous_zariski_max_rank`), and the double/triple-end rank caps (`double_triple_end_caps`).
2. **Corollary 4.2 & Remark 4.3 (`h5_nonpd_and_prime_table`):** Verifies all exact `⌊(2^h - 2)/p⌋` prime thresholds for `h = 5, 6, 7, 8`.
3. **Theorems 5.1 & 5.2 (`sigma_transfer_assembly`):** Proves the single-stage and multi-stage combinatorial inequalities `h_eff ≤ sigmaTerm K r c q` for all `q`. Includes `witness_parity_euler_h5_p11` and `witness_sigma_transfer_multi`.

## Verification

Lean 4.37.1 checks all proofs (`./scripts/check.sh` verifies frozen statement checksums, scans sources, builds `CarlssonSegre`, `RegistrySolution`, and `RegistryChallenge`, runs `PrintAxioms.lean`, and checks [AUDIT.md](AUDIT.md)), Comparator verifies that all 29 compared declarations match [RegistryChallenge.lean](RegistryChallenge.lean), and `nanoda` independently checks the exported proof terms. The [audit](AUDIT.md) records the kernel axioms reported by Lean for every compared declaration.
