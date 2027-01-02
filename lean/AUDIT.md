# Kernel axiom audit

Lean reported dependencies for 29 distinct declarations in 29 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 7.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `CarlssonSegre.R_abs_values_and_limit` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonSegre.R_sharp_values` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonSegre.chow_factorization_degree_elimination` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonSegre.double_triple_end_caps` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonSegre.dualChernRel_from_roots` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonSegre.euler_parity_and_total_norm_rank_cap` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonSegre.finite_m_pringsheim_abstract` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonSegre.finite_m_pringsheim_sharp` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonSegre.h5_nonpd_and_prime_table` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonSegre.hook_coeff_eq_hook_schur` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonSegre.krull_codim_lower_bound` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonSegre.lacunary_segre_multiplication` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonSegre.low_rank_exact_confinement_t1` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonSegre.low_rank_exact_confinement_t2` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonSegre.low_rank_exact_confinement_t3` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonSegre.nilpotent_norm_rank_bound` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonSegre.parity_euler_T_le_1_collapse` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonSegre.parity_euler_small_rank_classification` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonSegre.pieri_hook_schur` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonSegre.rank_floor_divisorial_elimination` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonSegre.segre_chern_universal_caps` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonSegre.segre_duality_identity` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonSegre.sharpness_blowup_ring` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonSegre.sharpness_t3` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonSegre.sharpness_t4_p11` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonSegre.sharpness_toeplitz_injective_iff` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonSegre.sigma_transfer_assembly` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonSegre.simultaneous_zariski_max_rank` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonSegre.universal_odd_degree_thresholds` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
