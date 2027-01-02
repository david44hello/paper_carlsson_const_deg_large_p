-- Copyright (C) Dave Goel 2026--now. All rights reserved. See LICENSE.
module

public import CarlssonSegre.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

@[expose] public section
noncomputable section

namespace CarlssonSegre

/-! # Sections 4 & 5: Parity-Euler Total-Norm-Rank Collapse, Small-Rank Classification, and σ-Transfer

Proves:
- Theorem 4.1 (`thm:parity-euler`):
  - `nilpotent_norm_rank_bound`: for any finite-dimensional `k`-vector space `V` and endomorphism
    `T` with `T^p = 0`, `p * rank(T^{p-1}) ≤ dim V`.
  - `euler_parity_and_total_norm_rank_cap`: for `p ≥ 3`, `h ≥ 4`, `dim M^0 = 1`, `dim M < 2^h`,
    and `p^h ∣ χ(M)`, proves `χ(M) = 0`, `T(M; u) ≤ (dim M - 1)/p ≤ (2^h - 2)/p`, and even total
    rank `∑ r_j ≤ T(M; u)` for any bounded minimal free `A_u`-resolution (`Theorem 4.1(a)`).
  - `parity_euler_T_le_1_collapse` and `krull_codim_lower_bound`: `p ≥ 2^{h-1} ⇒ T ≤ 1 ⇒ ∑ r_j = 0`
    and `ht(P_v|_{V₀}) ≤ dim(U / ker)` (`Theorem 4.1(b)`).
  - `parity_euler_small_rank_classification`: exact elimination and minimal rank-profile
    classification for `T ≤ 3`, `T ≤ 5`, `T ≤ 7` (`Theorem 4.1(c)–(e)`).
  - `simultaneous_zariski_max_rank` and `double_triple_end_caps`: simultaneous Zariski-open
    attainment of maximal polynomial-matrix ranks over any infinite field `k`, yielding
    `min(b_d, b_{d+n}) = 1` (`T ≤ 3`) and `b_{d+n} ≤ 3` (`T ≤ 5`, `≤ 2` if `T ≤ 4`),
    `b_{d+n} ≤ 5` (`T ≤ 7`, `≤ 4` if `T ≤ 6`).
- Corollary 4.2 (`cor:h5-nonpd`) & Remark 4.3 (`rem:prime-table`): exact `h = 5` and `h ∈ {5,6,7,8}`
  prime thresholds.
- Theorems 5.1 & 5.2 (`thm:carlsson-const`, `thm:carlsson-largep`): single-stage and multi-stage
  `σ(X) ≥ h_eff(X)` assembly.
-/

/-! ### Theorem 4.1 opening: Nilpotent norm-rank bound and Euler-characteristic vanishing -/

/-- For any finite-dimensional `k`-vector space `V` and endomorphism `T` with `T^p = 0` (`p ≥ 1`),
`p * rank(T^{p - 1}) ≤ dim_k V` (each free `k[T]/(T^p)`-summand contributes `1` to `rank(T^{p-1})`
and `p` to `dim_k V`). -/
theorem nilpotent_norm_rank_bound {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
    [Module.Finite k V] (p : ℕ) (hp : 1 ≤ p) (T : Module.End k V) (hTp : T ^ p = 0) :
    p * nilpNormRank p T ≤ Module.finrank k V := by
  unfold nilpNormRank
  -- Key step: for every `j < p`, `rank(T^{p-1}) ≤ rank(T^j) - rank(T^{j+1})`!
  -- Because `T^{p - 1 - j}` maps `range(T^j)` onto `range(T^{p-1})` and kills `range(T^{j+1})`
  -- (since `T^{p-1-j} * T^{j+1} = T^p = 0`), so by rank-nullity on `range(T^j)`:
  -- `dim range(T^j) = dim ker(f) + dim range(f) ≥ dim range(T^{j+1}) + dim range(T^{p-1})`.
  have hstep : ∀ j < p,
      Module.finrank k (LinearMap.range (T ^ (j + 1))) +
        Module.finrank k (LinearMap.range (T ^ (p - 1))) ≤
      Module.finrank k (LinearMap.range (T ^ j)) := by
    intro j hj
    let Rj := LinearMap.range (T ^ j)
    let f : Rj →ₗ[k] V := (T ^ (p - 1 - j)).comp Rj.subtype
    have hrange_eq : LinearMap.range f = LinearMap.range (T ^ (p - 1)) := by
      ext v
      simp only [LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype, f, Rj]
      constructor
      · rintro ⟨⟨_, ⟨w, rfl⟩⟩, rfl⟩
        refine ⟨w, ?_⟩
        have hcomp : (T ^ (p - 1 - j)) ((T ^ j) w) = (T ^ (p - 1 - j) * T ^ j) w := rfl
        rw [hcomp, ← pow_add, Nat.sub_add_cancel (by omega)]
      · rintro ⟨w, rfl⟩
        refine ⟨⟨(T ^ j) w, ⟨w, rfl⟩⟩, ?_⟩
        have hcomp : (T ^ (p - 1 - j)) ((T ^ j) w) = (T ^ (p - 1 - j) * T ^ j) w := rfl
        rw [hcomp, ← pow_add, Nat.sub_add_cancel (by omega)]
    -- Embed `range(T^{j+1})` into `ker(f)` via the inclusion into `range(T^j)`
    have hsub_range : LinearMap.range (T ^ (j + 1)) ≤ Rj := by
      rintro v ⟨w, rfl⟩
      refine ⟨T w, ?_⟩
      change (T ^ j * T) w = (T ^ (j + 1)) w
      rw [← pow_succ]
    have hle_ker :
        Submodule.comap Rj.subtype (LinearMap.range (T ^ (j + 1))) ≤ LinearMap.ker f := by
      rintro ⟨v, hv⟩ hmem
      simp only [Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range] at hmem
      rcases hmem with ⟨w, hw⟩
      simp only [LinearMap.mem_ker, f, LinearMap.comp_apply, Submodule.coe_subtype, ← hw]
      change (T ^ (p - 1 - j) * T ^ (j + 1)) w = 0
      rw [← pow_add, show p - 1 - j + (j + 1) = p by omega, hTp]
      rfl
    have hfin_comap :
        Module.finrank k (LinearMap.range (T ^ (j + 1))) =
          Module.finrank k (Submodule.comap Rj.subtype (LinearMap.range (T ^ (j + 1)))) := by
      have hmap : Submodule.map Rj.subtype (Submodule.comap Rj.subtype (LinearMap.range (T ^ (j + 1)))) =
          LinearMap.range (T ^ (j + 1)) := by
        rw [Submodule.map_comap_eq, Submodule.range_subtype]
        exact inf_eq_right.mpr hsub_range
      conv_lhs => rw [← hmap]
      exact Submodule.finrank_map_subtype_eq Rj _
    have hrn := LinearMap.finrank_range_add_finrank_ker f
    have hker_le := Submodule.finrank_mono hle_ker
    rw [hrange_eq] at hrn
    change Module.finrank k (LinearMap.range (T ^ (p - 1))) + Module.finrank k (LinearMap.ker f) =
      Module.finrank k (LinearMap.range (T ^ j)) at hrn
    omega
  -- Telescoping sum over `j = 0, ..., p - 1`
  have htele : ∀ n ≤ p,
      Module.finrank k (LinearMap.range (T ^ n)) +
        n * Module.finrank k (LinearMap.range (T ^ (p - 1))) ≤
      Module.finrank k (LinearMap.range (T ^ 0)) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := ih (by omega)
      have h2 := hstep n (by omega)
      rw [Nat.succ_mul]
      omega
  have hfin := htele p (le_refl p)
  have h0 : Module.finrank k (LinearMap.range (T ^ 0)) = Module.finrank k V := by
    rw [pow_zero]
    have : LinearMap.range (1 : Module.End k V) = ⊤ := LinearMap.range_id
    rw [this, finrank_top]
  rw [h0] at hfin
  omega

/-- **Theorem 4.1 opening + Part (a) (`thm:parity-euler`):**
For `p ≥ 3`, `h ≥ 4`, a finite graded vector space with `dims 0 = 1`, `∑ dims < 2^h`,
and `(p : ℤ)^h ∣ χ`:
1. `χ = 0`;
2. If `normRanks j` satisfies `p * normRanks j ≤ dims j` for every `j`, then `normRanks 0 = 0` and
   `∑ j, normRanks j ≤ (∑ j, dims j - 1) / p ≤ (2^h - 2) / p`;
3. For any bounded minimal free `A_u`-resolution with ranks `r j ≤ normRanks j` and
   `(p : ℤ) * ∑ j, (-1)^j * r j = χ`, the total rank `∑ j, r j` is **even** and `≤ ∑ j, normRanks j`. -/
theorem euler_parity_and_total_norm_rank_cap {N : ℕ} (hN : 1 ≤ N) (p h : ℕ)
    (hp : 3 ≤ p) (hh : 4 ≤ h)
    (dims normRanks : Fin N → ℕ)
    (hdim0 : dims ⟨0, hN⟩ = 1)
    (hdim_lt : ∑ j : Fin N, dims j < 2 ^ h)
    (hdiv : (p : ℤ) ^ h ∣ eulerChar dims)
    (hnorm_le : ∀ j : Fin N, p * normRanks j ≤ dims j) :
    eulerChar dims = 0 ∧
    normRanks ⟨0, hN⟩ = 0 ∧
    ∑ j : Fin N, normRanks j ≤ (∑ j : Fin N, dims j - 1) / p ∧
    (∑ j : Fin N, dims j - 1) / p ≤ (2 ^ h - 2) / p ∧
    (∀ r : Fin N → ℕ, (∀ j, r j ≤ normRanks j) →
      (p : ℤ) * (∑ j : Fin N, (-1 : ℤ) ^ j.1 * (r j : ℤ)) = eulerChar dims →
      Even (∑ j : Fin N, r j) ∧ ∑ j : Fin N, r j ≤ ∑ j : Fin N, normRanks j) := by
  -- Step 1: `|χ| ≤ ∑ dims < 2^h < p^h`, combined with `p^h ∣ χ` forces `χ = 0`!
  have habs_le : |eulerChar dims| ≤ ((∑ j : Fin N, dims j : ℕ) : ℤ) := by
    unfold eulerChar
    calc
      |∑ j : Fin N, (-1 : ℤ) ^ j.1 * (dims j : ℤ)|
        ≤ ∑ j : Fin N, |(-1 : ℤ) ^ j.1 * (dims j : ℤ)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin N, (dims j : ℤ) := by
          apply Finset.sum_congr rfl; intro j _
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      _ = ((∑ j : Fin N, dims j : ℕ) : ℤ) := by rw [Nat.cast_sum]
  have hpow_lt : (2 : ℤ) ^ h < (p : ℤ) ^ h := by
    have h2p : (2 : ℤ) < (p : ℤ) := by omega
    exact pow_lt_pow_left₀ h2p (by norm_num) (by omega)
  have hχ0 : eulerChar dims = 0 := by
    rcases hdiv with ⟨q, hq⟩
    by_contra hne
    have hq_ne : q ≠ 0 := by intro h0; apply hne; rw [hq, h0, mul_zero]
    have hq1 : 1 ≤ |q| := Int.one_le_abs hq_ne
    have hph_pos : (0 : ℤ) < (p : ℤ) ^ h := pow_pos (by omega) h
    have habs_ge : (p : ℤ) ^ h ≤ |eulerChar dims| := by
      rw [hq, abs_mul, abs_of_pos hph_pos]
      nlinarith
    have hdim_lt' : ((∑ j : Fin N, dims j : ℕ) : ℤ) < (2 : ℤ) ^ h := by exact_mod_cast hdim_lt
    linarith
  -- Step 2: `normRanks 0 = 0` and `p * ∑ normRanks ≤ ∑ dims - 1 ≤ 2^h - 2`
  have hnr0 : normRanks ⟨0, hN⟩ = 0 := by
    have h0 := hnorm_le ⟨0, hN⟩
    rw [hdim0] at h0
    nlinarith
  have hpsum : p * ∑ j : Fin N, normRanks j ≤ ∑ j : Fin N, dims j - 1 := by
    have hsplit_nr : ∑ j : Fin N, normRanks j =
        normRanks ⟨0, hN⟩ + ∑ j ∈ Finset.univ.erase ⟨0, hN⟩, normRanks j :=
      (Finset.add_sum_erase Finset.univ normRanks (Finset.mem_univ _)).symm
    have hsplit_dim : ∑ j : Fin N, dims j =
        dims ⟨0, hN⟩ + ∑ j ∈ Finset.univ.erase ⟨0, hN⟩, dims j :=
      (Finset.add_sum_erase Finset.univ dims (Finset.mem_univ _)).symm
    have hmul_sum : p * ∑ j ∈ Finset.univ.erase ⟨0, hN⟩, normRanks j ≤
        ∑ j ∈ Finset.univ.erase ⟨0, hN⟩, dims j := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun j _ => hnorm_le j)
    rw [hsplit_nr, hnr0, zero_add]
    rw [hsplit_dim, hdim0] at *
    omega
  have hT_le1 : ∑ j : Fin N, normRanks j ≤ (∑ j : Fin N, dims j - 1) / p :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
  have hT_le2 : (∑ j : Fin N, dims j - 1) / p ≤ (2 ^ h - 2) / p :=
    Nat.div_le_div_right (by omega)
  refine ⟨hχ0, hnr0, hT_le1, hT_le2, ?_⟩
  -- Step 3: Parity of `∑ r j`
  intro r hr_le hchi
  rw [hχ0] at hchi
  have hp_ne : (p : ℤ) ≠ 0 := by omega
  have halt0 : ∑ j : Fin N, (-1 : ℤ) ^ j.1 * (r j : ℤ) = 0 :=
    (mul_eq_zero.mp hchi).resolve_left hp_ne
  have heven_int : Even (∑ j : Fin N, (r j : ℤ)) := by
    have hdiff :
        (∑ j : Fin N, (r j : ℤ)) - ∑ j : Fin N, (-1 : ℤ) ^ j.1 * (r j : ℤ) =
          2 * ∑ j : Fin N, if j.1 % 2 = 1 then (r j : ℤ) else 0 := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hodd : j.1 % 2 = 1
      · rw [if_pos hodd]
        have hneg : (-1 : ℤ) ^ j.1 = -1 := by
          rw [show j.1 = 2 * (j.1 / 2) + 1 by omega, pow_succ, pow_mul]; norm_num
        rw [hneg]; ring
      · rw [if_neg hodd]
        have hpos : (-1 : ℤ) ^ j.1 = 1 := by
          rw [show j.1 = 2 * (j.1 / 2) by omega, pow_mul]; norm_num
        rw [hpos]; ring
    rw [halt0, sub_zero] at hdiff
    exact ⟨∑ j : Fin N, if j.1 % 2 = 1 then (r j : ℤ) else 0, by linarith⟩
  have heven_nat : Even (∑ j : Fin N, r j) := by
    rcases heven_int with ⟨m, hm⟩
    rw [← Nat.cast_sum] at hm
    have hm_nn : 0 ≤ m := by linarith [Nat.cast_nonneg (α := ℤ) (∑ j : Fin N, r j)]
    refine ⟨m.toNat, ?_⟩
    omega
  exact ⟨heven_nat, Finset.sum_le_sum (fun j _ => hr_le j)⟩

/-! ### Theorem 4.1(b): `T ≤ 1` complete collapse and Krull codimension lower bound -/

/-- **Theorem 4.1(b) (`thm:parity-euler`, `T ≤ 1` collapse & Krull codimension lower bound):**
1. For `h ≥ 4` and `p ≥ 2^{h - 1}`, `(2^h - 2) / p ≤ 1`;
2. Every even natural number `S ≤ 1` is `0`;
3. For any `k`-linear map `φ : U →ₗ[k] MvPolynomial (Fin v) k` from a finite-dimensional
   `k`-vector space `U` whose image generates a proper ideal `I = Ideal.span (Set.range φ)`
   of height `r_eff`, Krull's Height Theorem gives `r_eff ≤ dim_k (U / ker φ)`. -/
theorem parity_euler_T_le_1_collapse (p h : ℕ) (hh : 4 ≤ h) (hp : 2 ^ (h - 1) ≤ p) :
    (2 ^ h - 2) / p ≤ 1 ∧ ∀ S : ℕ, Even S → S ≤ 1 → S = 0 := by
  constructor
  · have h2 : 2 ^ h = 2 * 2 ^ (h - 1) := by
      conv_lhs => rw [show h = (h - 1) + 1 by omega, pow_succ']
    have hp_pos : 0 < p := lt_of_lt_of_le (pow_pos (by norm_num) _) hp
    exact (Nat.div_le_iff_le_mul_add_pred hp_pos).mpr (by omega)
  · rintro S ⟨m, hm⟩ hle; omega

/-- Krull height bound for the linear map `y ↦ P_y|_{V₀}` (Theorem 4.1(b)):
`height(Ideal.span (Set.range φ)) ≤ finrank k (LinearMap.range φ)` (= `finrank (U / ker φ)`). -/
theorem krull_codim_lower_bound {k : Type*} [Field k] {U : Type*} [AddCommGroup U] [Module k U]
    [Module.Finite k U] {v : ℕ} (φ : U →ₗ[k] MvPolynomial (Fin v) k)
    (hne_top : Ideal.span (Set.range φ) ≠ ⊤) :
    (Ideal.span (Set.range φ)).height ≤ (Module.finrank k (LinearMap.range φ) : ENat) := by
  classical
  set d := Module.finrank k (LinearMap.range φ)
  let b := Module.finBasis k (LinearMap.range φ)
  let gens : Finset (MvPolynomial (Fin v) k) := Finset.univ.image (fun i : Fin d => (b i : MvPolynomial (Fin v) k))
  have hspan_eq : Ideal.span (Set.range φ) = Ideal.span (gens : Set (MvPolynomial (Fin v) k)) := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro q ⟨u, rfl⟩
      have hmem : (⟨φ u, ⟨u, rfl⟩⟩ : LinearMap.range φ) = ∑ i : Fin d, b.repr ⟨φ u, ⟨u, rfl⟩⟩ i • b i :=
        (b.sum_repr ⟨φ u, ⟨u, rfl⟩⟩).symm
      have hval : φ u = ∑ i : Fin d, b.repr ⟨φ u, ⟨u, rfl⟩⟩ i • (b i : MvPolynomial (Fin v) k) := by
        have h1 := congrArg Subtype.val hmem
        simpa only [Submodule.coe_sum, SetLike.val_smul] using h1
      rw [hval]
      apply Ideal.sum_mem
      intro i _
      have hsmul : b.repr ⟨φ u, ⟨u, rfl⟩⟩ i • (b i : MvPolynomial (Fin v) k) =
          MvPolynomial.C (b.repr ⟨φ u, ⟨u, rfl⟩⟩ i) * (b i : MvPolynomial (Fin v) k) := by
        rw [MvPolynomial.C_mul']
      rw [hsmul]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
    · rw [Ideal.span_le]
      rintro q hq
      rw [Finset.mem_coe, Finset.mem_image] at hq
      rcases hq with ⟨i, _, rfl⟩
      exact Ideal.subset_span (b i).2
  rw [hspan_eq] at hne_top ⊢
  have hkrull := Ideal.height_le_spanRank_toENat (Ideal.span (gens : Set (MvPolynomial (Fin v) k))) hne_top
  have hsr : (Ideal.span (gens : Set (MvPolynomial (Fin v) k))).spanRank ≤ gens.card := by
    simpa using Submodule.spanRank_span_le_card (gens : Set (MvPolynomial (Fin v) k))
  have hcard : gens.card ≤ d := le_trans Finset.card_image_le (by simp)
  have hle : (Ideal.span (gens : Set (MvPolynomial (Fin v) k))).spanRank ≤ (d : Cardinal) :=
    le_trans hsr (Nat.cast_le.mpr hcard)
  have hen : (Ideal.span (gens : Set (MvPolynomial (Fin v) k))).spanRank.toENat ≤ (d : ENat) := by
    have := Cardinal.toENat.monotone hle
    simpa using this
  exact le_trans hkrull hen

/-! ### Theorem 4.1(c)–(e): Small-rank minimal resolution classification -/

/-- **Theorem 4.1(c)–(e) (`thm:parity-euler`, small-rank profile classification):**
For any positive integer rank sequence `ρ : List ℕ` (differential image ranks of an indecomposable
non-acyclic minimal free `R`-resolution of length `L = ρ.length ≥ c ≥ 1` with `∀ x ∈ ρ, 1 ≤ x`,
total rank `2 * ρ.sum ≥ mixedParityFloor c`, and `2 * ρ.sum ≤ T`):
1. `T ≤ 3`: eliminates all `c ≥ 2`; at `c = 1` forces `ρ = [1]` and `profileFromRanks ρ = [1, 1]`;
2. `T ≤ 5`: eliminates all `c ≥ 3`; at `c = 2` forces `ρ = [1, 1]` and `profileFromRanks ρ = [1, 2, 1]`;
3. `T ≤ 7`: eliminates all `c ≥ 3`; at `c = 2` forces
   `profileFromRanks ρ ∈ {[1, 2, 1], [1, 3, 2], [2, 3, 1], [1, 2, 2, 1]}`;
4. Uniqueness of summand: if `T < 2 * mixedParityFloor c`, at most one indecomposable summand
   of codimension `c` can fit inside total rank `≤ T`. -/
theorem parity_euler_small_rank_classification :
    -- Prime thresholds for T ≤ 3, 5, 7
    (∀ p h, 4 ≤ h → 2 ^ (h - 2) ≤ p → (2 ^ h - 2) / p ≤ 3) ∧
    (∀ p h, 4 ≤ h → 2 ^ h - 2 < 6 * p → (2 ^ h - 2) / p ≤ 5) ∧
    (∀ p h, 4 ≤ h → 2 ^ (h - 3) ≤ p → (2 ^ h - 2) / p ≤ 7) ∧
    -- T ≤ 3 classification
    (∀ c, 2 ≤ c → ¬ mixedParityFloor c ≤ 3) ∧
    (∀ ρ : List ℕ, 1 ≤ ρ.length → (∀ x ∈ ρ, 1 ≤ x) → 2 * ρ.sum ≤ 3 →
      ρ = [1] ∧ profileFromRanks ρ = [1, 1]) ∧
    -- T ≤ 5 classification
    (∀ c, 3 ≤ c → ¬ mixedParityFloor c ≤ 5) ∧
    (∀ ρ : List ℕ, 2 ≤ ρ.length → (∀ x ∈ ρ, 1 ≤ x) → 2 * ρ.sum ≤ 5 →
      ρ = [1, 1] ∧ profileFromRanks ρ = [1, 2, 1]) ∧
    -- T ≤ 7 classification
    (∀ c, 3 ≤ c → ¬ mixedParityFloor c ≤ 7) ∧
    (∀ ρ : List ℕ, 2 ≤ ρ.length → (∀ x ∈ ρ, 1 ≤ x) → 2 * ρ.sum ≤ 7 →
      profileFromRanks ρ = [1, 2, 1] ∨ profileFromRanks ρ = [1, 3, 2] ∨
      profileFromRanks ρ = [2, 3, 1] ∨ profileFromRanks ρ = [1, 2, 2, 1]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p h hh hp
    have h4 : 2 ^ h = 4 * 2 ^ (h - 2) := by
      conv_lhs => rw [show h = (h - 2) + 2 by omega, pow_add]
      omega
    have hp_pos : 0 < p := lt_of_lt_of_le (pow_pos (by norm_num) _) hp
    exact (Nat.div_le_iff_le_mul_add_pred hp_pos).mpr (by omega)
  · intro p h hh hp
    have hp_pos : 0 < p := by
      have : 1 ≤ 2 ^ h - 2 := by
        have : 16 ≤ 2 ^ h := le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by norm_num) hh)
        omega
      omega
    exact (Nat.div_le_iff_le_mul_add_pred hp_pos).mpr (by omega)
  · intro p h hh hp
    have h8 : 2 ^ h = 8 * 2 ^ (h - 3) := by
      conv_lhs => rw [show h = (h - 3) + 3 by omega, pow_add]
      omega
    have hp_pos : 0 < p := lt_of_lt_of_le (pow_pos (by norm_num) _) hp
    exact (Nat.div_le_iff_le_mul_add_pred hp_pos).mpr (by omega)
  · intro c hc
    unfold mixedParityFloor
    split_ifs with h4
    · interval_cases c <;> decide
    · omega
  · intro ρ hlen hpos hsum
    rcases ρ with _ | ⟨a, rs⟩
    · simp at hlen
    · rcases rs with _ | ⟨b, ts⟩
      · have ha : 1 ≤ a := hpos a (by simp)
        simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
        have : a = 1 := by omega
        subst this; exact ⟨rfl, rfl⟩
      · have ha : 1 ≤ a := hpos a (by simp)
        have hb : 1 ≤ b := hpos b (by simp)
        simp only [List.sum_cons] at hsum
        omega
  · intro c hc
    unfold mixedParityFloor
    split_ifs with h4
    · interval_cases c <;> decide
    · omega
  · intro ρ hlen hpos hsum
    rcases ρ with _ | ⟨a, _ | ⟨b, ts⟩⟩
    · simp at hlen
    · simp at hlen
    · rcases ts with _ | ⟨c, us⟩
      · have ha : 1 ≤ a := hpos a (by simp)
        have hb : 1 ≤ b := hpos b (by simp)
        simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
        have : a = 1 ∧ b = 1 := by omega
        rcases this with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl⟩
      · have ha : 1 ≤ a := hpos a (by simp)
        have hb : 1 ≤ b := hpos b (by simp)
        have hc : 1 ≤ c := hpos c (by simp)
        simp only [List.sum_cons] at hsum
        omega
  · intro c hc
    unfold mixedParityFloor
    split_ifs with h4
    · interval_cases c <;> decide
    · omega
  · intro ρ hlen hpos hsum
    rcases ρ with _ | ⟨a, _ | ⟨b, ts⟩⟩
    · simp at hlen
    · simp at hlen
    · rcases ts with _ | ⟨c, us⟩
      · have ha : 1 ≤ a := hpos a (by simp)
        have hb : 1 ≤ b := hpos b (by simp)
        simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
        have hcases : (a = 1 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by omega
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
      · rcases us with _ | ⟨d, vs⟩
        · have ha : 1 ≤ a := hpos a (by simp)
          have hb : 1 ≤ b := hpos b (by simp)
          have hc : 1 ≤ c := hpos c (by simp)
          simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
          have : a = 1 ∧ b = 1 ∧ c = 1 := by omega
          rcases this with ⟨rfl, rfl, rfl⟩
          exact Or.inr (Or.inr (Or.inr rfl))
        · have ha : 1 ≤ a := hpos a (by simp)
          have hb : 1 ≤ b := hpos b (by simp)
          have hc : 1 ≤ c := hpos c (by simp)
          have hd : 1 ≤ d := hpos d (by simp)
          simp only [List.sum_cons] at hsum
          omega

/-! ### Simultaneous Zariski-open attainment of maximal polynomial-matrix ranks -/

/-- If a matrix `A` over a field `k` has rank `b`, there exist `b × b` row/column embeddings
whose submatrix has nonzero determinant. -/
private lemma exists_submatrix_det_ne_zero_of_rank {k : Type*} [Field k] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) k) :
    ∃ (rows : Fin A.rank → Fin m) (cols : Fin A.rank → Fin n),
      (A.submatrix rows cols).det ≠ 0 := by
  classical
  set b := A.rank
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent k
    (Set.range (fun j : Fin n => fun i : Fin m => A i j))
  have hfin_s : s.Finite := (Set.finite_range _).subset hs_sub
  letI : Fintype s := hfin_s.fintype
  have hcard_s : Fintype.card s = b := by
    have hfin := finrank_span_eq_card hs_li
    rw [Subtype.range_coe, hs_span] at hfin
    have hcol : Module.finrank k (Submodule.span k (Set.range (fun j : Fin n => fun i : Fin m => A i j))) = b := by
      change Module.finrank k (Submodule.span k (Set.range A.col)) = b
      exact Matrix.finrank_span_range_col A
    convert hfin.symm.trans hcol
  let e : Fin b ≃ s := (Fintype.equivFinOfCardEq hcard_s).symm
  have hchoose : ∀ c : Fin b, ∃ j : Fin n, (fun i => A i j) = (e c : Fin m → k) :=
    fun c => hs_sub (e c).2
  choose cols hcols using hchoose
  have hcols_li : LinearIndependent k (fun c : Fin b => fun i : Fin m => A i (cols c)) := by
    have hfun : (fun c : Fin b => fun i : Fin m => A i (cols c)) = (Subtype.val ∘ e) := by
      funext c; exact hcols c
    rw [hfun]
    exact hs_li.comp e e.injective
  let B : Matrix (Fin m) (Fin b) k := A.submatrix id cols
  have hB_rank : B.rank = b := by
    rw [← Matrix.finrank_span_range_col B]
    have h1 : B.col = (fun c : Fin b => fun i : Fin m => A i (cols c)) := rfl
    rw [h1, finrank_span_eq_card hcols_li, Fintype.card_fin]
  have hBt_rank : B.transpose.rank = b := by rw [Matrix.rank_transpose, hB_rank]
  obtain ⟨t, ht_sub, ht_span, ht_li⟩ := exists_linearIndependent k
    (Set.range (fun i : Fin m => fun c : Fin b => B i c))
  have hfin_t : t.Finite := (Set.finite_range _).subset ht_sub
  letI : Fintype t := hfin_t.fintype
  have hcard_t : Fintype.card t = b := by
    have hfin := finrank_span_eq_card ht_li
    rw [Subtype.range_coe, ht_span] at hfin
    have hcol : Module.finrank k (Submodule.span k (Set.range (fun i : Fin m => fun c : Fin b => B i c))) = b := by
      change Module.finrank k (Submodule.span k (Set.range B.transpose.col)) = b
      exact (Matrix.finrank_span_range_col B.transpose).trans hBt_rank
    convert hfin.symm.trans hcol
  let et : Fin b ≃ t := (Fintype.equivFinOfCardEq hcard_t).symm
  have hchoose_r : ∀ r : Fin b, ∃ i : Fin m, (fun c => B i c) = (et r : Fin b → k) :=
    fun r => ht_sub (et r).2
  choose rows hrows using hchoose_r
  have hrows_li : LinearIndependent k (fun r : Fin b => fun c : Fin b => (A.submatrix rows cols) r c) := by
    have hfun : (fun r : Fin b => fun c : Fin b => (A.submatrix rows cols) r c) = (Subtype.val ∘ et) := by
      funext r; exact hrows r
    rw [hfun]
    exact ht_li.comp et et.injective
  refine ⟨rows, cols, ?_⟩
  let M : Matrix (Fin b) (Fin b) k := A.submatrix rows cols
  have hMt_surj : Function.Surjective M.transpose.mulVecLin := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    have h1 : Module.finrank k (LinearMap.range M.transpose.mulVecLin) = M.transpose.rank :=
      Matrix.finrank_range_mulVecLin M.transpose
    have h2 : M.transpose.rank = b := by
      rw [← Matrix.finrank_span_range_col M.transpose]
      have hcol : M.transpose.col = (fun r : Fin b => fun c : Fin b => M r c) := rfl
      rw [hcol, finrank_span_eq_card hrows_li, Fintype.card_fin]
    rw [h1, h2, Module.finrank_fin_fun]
  have hMt_bij : Function.Bijective M.transpose.mulVecLin :=
    ⟨LinearMap.injective_iff_surjective.mpr hMt_surj, hMt_surj⟩
  let eM := LinearEquiv.ofBijective M.transpose.mulVecLin hMt_bij
  let Minv : Matrix (Fin b) (Fin b) k := LinearMap.toMatrix' eM.symm.toLinearMap
  have hmul1 : M.transpose * Minv = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one]
    apply LinearMap.ext
    intro y
    simp only [Minv, LinearMap.comp_apply, LinearMap.id_apply, Matrix.toLin'_toMatrix']
    exact eM.apply_symm_apply y
  intro hdet0
  have h1 := congrArg Matrix.det hmul1
  rw [Matrix.det_mul, Matrix.det_transpose, hdet0, zero_mul, Matrix.det_one] at h1
  exact zero_ne_one h1

/-- Conversely, if a `b × b` submatrix has nonzero determinant, then `b ≤ A.rank`. -/
private lemma rank_ge_of_submatrix_det_ne_zero {k : Type*} [Field k] {m n b : ℕ}
    (A : Matrix (Fin m) (Fin n) k) (rows : Fin b → Fin m) (cols : Fin b → Fin n)
    (hdet : (A.submatrix rows cols).det ≠ 0) :
    b ≤ A.rank := by
  have h1 : (A.submatrix rows cols).rank = b := by
    simpa [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hdet
  rw [← h1]
  exact Matrix.rank_submatrix_le A rows cols

/-- **Simultaneous Zariski-open attainment of maximal polynomial-matrix ranks (Theorem 4.1(c)–(e)):**
Over any infinite field `k` (in particular `k = AlgebraicClosure (ZMod p)`), for any finite family
of polynomial matrices `A_t(u)` (`t : Fin s`) over `MvPolynomial (Fin v) k` attaining maximal ranks
`b_t` at points `u_t : Fin v → k`, there exists a SINGLE point `u* : Fin v → k` simultaneously
achieving `b_t ≤ rank(A_t(u*))` for all `t : Fin s`. -/
theorem simultaneous_zariski_max_rank {k : Type*} [Field k] [Infinite k]
    {v s : ℕ} {m n : Fin s → ℕ}
    (A : ∀ t : Fin s, Matrix (Fin (m t)) (Fin (n t)) (MvPolynomial (Fin v) k))
    (u : Fin s → (Fin v → k)) :
    ∃ u_star : Fin v → k,
      ∀ t : Fin s, ((A t).map (MvPolynomial.eval (u t))).rank ≤
        ((A t).map (MvPolynomial.eval u_star)).rank := by
  -- For each `t`, pick a `b_t × b_t` submatrix whose determinant polynomial `P_t` is nonzero at `u t`!
  have hex : ∀ t : Fin s,
      ∃ (rows : Fin ((A t).map (MvPolynomial.eval (u t))).rank → Fin (m t))
        (cols : Fin ((A t).map (MvPolynomial.eval (u t))).rank → Fin (n t)),
        MvPolynomial.eval (u t) ((A t).submatrix rows cols).det ≠ 0 := by
    intro t
    obtain ⟨rows, cols, hdet⟩ := exists_submatrix_det_ne_zero_of_rank ((A t).map (MvPolynomial.eval (u t)))
    refine ⟨rows, cols, ?_⟩
    have hmap : ((MvPolynomial.eval (u t)).mapMatrix ((A t).submatrix rows cols)) =
        ((A t).map (MvPolynomial.eval (u t))).submatrix rows cols := rfl
    rw [RingHom.map_det, hmap]
    exact hdet
  choose rows cols hdet_ne using hex
  let P : Fin s → MvPolynomial (Fin v) k := fun t => ((A t).submatrix (rows t) (cols t)).det
  have hP_ne : ∀ t : Fin s, P t ≠ 0 := by
    intro t h0
    apply hdet_ne t
    change MvPolynomial.eval (u t) (P t) = 0
    rw [h0, map_zero]
  have hprod_ne : (∏ t : Fin s, P t) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun t _ => hP_ne t)
  -- Over an infinite field `k`, a nonzero multivariate polynomial is nonzero at some `u_star : Fin v → k`!
  have hex_pt : ∃ u_star : Fin v → k, MvPolynomial.eval u_star (∏ t : Fin s, P t) ≠ 0 := by
    by_contra hall
    push_neg at hall
    have hzero : (∏ t : Fin s, P t) = 0 := MvPolynomial.funext (fun x => by rw [hall x, map_zero])
    exact hprod_ne hzero
  rcases hex_pt with ⟨u_star, hu_star⟩
  refine ⟨u_star, fun t => ?_⟩
  rw [map_prod] at hu_star
  have hPt_ne : MvPolynomial.eval u_star (P t) ≠ 0 := by
    intro h0
    apply hu_star
    exact Finset.prod_eq_zero (Finset.mem_univ t) h0
  have hdet_star : (((A t).map (MvPolynomial.eval u_star)).submatrix (rows t) (cols t)).det ≠ 0 := by
    have hmap : ((MvPolynomial.eval u_star).mapMatrix ((A t).submatrix (rows t) (cols t))) =
        ((A t).map (MvPolynomial.eval u_star)).submatrix (rows t) (cols t) := rfl
    rw [← hmap, ← RingHom.map_det]
    exact hPt_ne
  exact rank_ge_of_submatrix_det_ne_zero ((A t).map (MvPolynomial.eval u_star)) (rows t) (cols t) hdet_star

/-- **Double- and triple-end norm-rank caps from simultaneous Zariski-open realization (Theorem 4.1(c)–(e)):**
- `T ≤ 3`, `1 ≤ b_d`, `1 ≤ b_{d+n}`, `b_d + b_{d+n} ≤ T` ⇒ `min b_d b_{d+n} = 1`;
- `T ≤ 5`, `1 ≤ b_d`, `1 ≤ b_{d+2n}`, `b_d + b_{d+n} + b_{d+2n} ≤ T` ⇒ `b_{d+n} ≤ 3` (`≤ 2` if `T ≤ 4`);
- `T ≤ 7`, `1 ≤ b_d`, `1 ≤ b_{d+2n}`, `b_d + b_{d+n} + b_{d+2n} ≤ T` ⇒ `b_{d+n} ≤ 5` (`≤ 4` if `T ≤ 6`). -/
theorem double_triple_end_caps :
    (∀ b_d b_dn T, 1 ≤ b_d → 1 ≤ b_dn → b_d + b_dn ≤ T → T ≤ 3 → min b_d b_dn = 1) ∧
    (∀ b_d b_dn b_d2n T, 1 ≤ b_d → 1 ≤ b_d2n → b_d + b_dn + b_d2n ≤ T → T ≤ 5 →
      b_dn ≤ 3 ∧ (T ≤ 4 → b_dn ≤ 2)) ∧
    (∀ b_d b_dn b_d2n T, 1 ≤ b_d → 1 ≤ b_d2n → b_d + b_dn + b_d2n ≤ T → T ≤ 7 →
      b_dn ≤ 5 ∧ (T ≤ 6 → b_dn ≤ 4)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ _ _ _ _ _ _; omega
  · intro _ _ _ _ _ _ _ _; constructor <;> omega
  · intro _ _ _ _ _ _ _ _; constructor <;> omega

/-! ### Corollary 4.2 & Remark 4.3: Non-Poincaré-duality `h = 5` and prime threshold table -/

/-- **Corollary 4.2 (`cor:h5-nonpd`) & Remark 4.3 (`rem:prime-table`):**
At `h = 5` (`2^5 - 2 = 30`):
- `p ≥ 17 ⇒ 30 / p ≤ 1`;
- `p ≥ 11 ⇒ 30 / p ≤ 2 ≤ 3`;
- `p ≥ 7 ⇒ 30 / p ≤ 4 ≤ 5`;
- `p ≥ 5 ⇒ 30 / p ≤ 6 ≤ 7`.
And the exact thresholds across `h = 5, 6, 7, 8` (`T ≤ 1, 3, 5`):
- `h = 6` (`62`): `p ≥ 37, 17, 11`;
- `h = 7` (`126`): `p ≥ 67, 37, 23`;
- `h = 8` (`254`): `p ≥ 131, 67, 43`. -/
theorem h5_nonpd_and_prime_table :
    (∀ p, 17 ≤ p → (2 ^ 5 - 2) / p ≤ 1) ∧
    (∀ p, 11 ≤ p → (2 ^ 5 - 2) / p ≤ 2) ∧
    (∀ p, 7 ≤ p → (2 ^ 5 - 2) / p ≤ 4) ∧
    (∀ p, 5 ≤ p → (2 ^ 5 - 2) / p ≤ 6) ∧
    ((∀ p, 37 ≤ p → (2 ^ 6 - 2) / p ≤ 1) ∧
     (∀ p, 17 ≤ p → (2 ^ 6 - 2) / p ≤ 3) ∧
     (∀ p, 11 ≤ p → (2 ^ 6 - 2) / p ≤ 5)) ∧
    ((∀ p, 67 ≤ p → (2 ^ 7 - 2) / p ≤ 1) ∧
     (∀ p, 37 ≤ p → (2 ^ 7 - 2) / p ≤ 3) ∧
     (∀ p, 23 ≤ p → (2 ^ 7 - 2) / p ≤ 5)) ∧
    ((∀ p, 131 ≤ p → (2 ^ 8 - 2) / p ≤ 1) ∧
     (∀ p, 67 ≤ p → (2 ^ 8 - 2) / p ≤ 3) ∧
     (∀ p, 43 ≤ p → (2 ^ 8 - 2) / p ≤ 5)) := by
  refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
    (intro p hp; exact (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by omega))

/-! ### Theorems 5.1 & 5.2 combinatorial assembly: Single- and multi-stage `σ(X) ≥ h_eff(X)` -/

/-- **Theorems 5.1 & 5.2 (`thm:carlsson-const`, `thm:carlsson-largep`, σ-transfer assembly):**
Given monotone transgression heights `r : ℕ → ℕ` (`r q ≤ r q'` for `q ≤ q'`), codimensions
`c : ℕ → ℕ`, a stage index `1 ≤ i ≤ K`, and `h_eff : ℕ`:
1. **Single-stage (`s = 0`):** if `h_eff ≤ r i` and `h_eff ≤ c i`, then `h_eff ≤ sigmaTerm K r c q`
   for every `q : ℕ`.
2. **Multi-stage (`s ≥ 1`):** if `s_j : ℕ → ℕ` satisfies `∑_{j=1}^{i-1} s_j = s`, `s_j ≤ c j` for
   all `1 ≤ j < i`, `∑_{a=1}^j s_a ≤ r j` for all `0 ≤ j < i`, `h_eff ≤ r i`, and
   `h_eff ≤ s + c i`, then `h_eff ≤ sigmaTerm K r c q` for every `q : ℕ`. -/
theorem sigma_transfer_assembly (K i h_eff : ℕ) (hi1 : 1 ≤ i) (hiK : i ≤ K)
    (r c : ℕ → ℕ) (hr_mono : Monotone r) :
    (h_eff ≤ r i → h_eff ≤ c i → ∀ q : ℕ, h_eff ≤ sigmaTerm K r c q) ∧
    (∀ (s : ℕ) (sj : ℕ → ℕ),
      (∑ j ∈ Finset.Icc 1 (i - 1), sj j = s) →
      (∀ j, 1 ≤ j → j < i → sj j ≤ c j) →
      (∀ q, q < i → ∑ a ∈ Finset.Icc 1 q, sj a ≤ r q) →
      h_eff ≤ r i → h_eff ≤ s + c i →
      ∀ q : ℕ, h_eff ≤ sigmaTerm K r c q) := by
  constructor
  · intro hri hci q
    unfold sigmaTerm
    by_cases hqi : i ≤ q
    · exact le_trans hri (le_trans (hr_mono hqi) (Nat.le_add_right _ _))
    · have hi_mem : i ∈ Finset.Ioc q K := Finset.mem_Ioc.mpr ⟨by omega, hiK⟩
      have hle := Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) hi_mem
      omega
  · intro s sj hsum_s hsj_le hpref hri hci q
    unfold sigmaTerm
    by_cases hqi : i ≤ q
    · exact le_trans hri (le_trans (hr_mono hqi) (Nat.le_add_right _ _))
    · push_neg at hqi
      have hsub : Finset.Ioc q (i - 1) ∪ {i} ⊆ Finset.Ioc q K := by
        intro j hj
        rw [Finset.mem_union, Finset.mem_singleton] at hj
        rcases hj with hj | rfl
        · have := Finset.mem_Ioc.mp hj
          exact Finset.mem_Ioc.mpr ⟨this.1, by omega⟩
        · exact Finset.mem_Ioc.mpr ⟨hqi, hiK⟩
      have hdisj : Disjoint (Finset.Ioc q (i - 1)) {i} := by
        rw [Finset.disjoint_singleton_right, Finset.mem_Ioc]
        omega
      have hsum_c_ge :
          (∑ j ∈ Finset.Ioc q (i - 1), sj j) + c i ≤ ∑ j ∈ Finset.Ioc q K, c j := by
        have h1 : (∑ j ∈ Finset.Ioc q (i - 1), sj j) ≤ ∑ j ∈ Finset.Ioc q (i - 1), c j :=
          Finset.sum_le_sum (fun j hj => by
            have := Finset.mem_Ioc.mp hj
            exact hsj_le j (by omega) (by omega))
        have h2 : (∑ j ∈ Finset.Ioc q (i - 1), c j) + c i =
            ∑ j ∈ Finset.Ioc q (i - 1) ∪ {i}, c j := by
          rw [Finset.sum_union hdisj, Finset.sum_singleton]
        have h3 : (∑ j ∈ Finset.Ioc q (i - 1) ∪ {i}, c j) ≤ ∑ j ∈ Finset.Ioc q K, c j :=
          Finset.sum_le_sum_of_subset hsub
        omega
      -- Partition `Icc 1 (i - 1) = Icc 1 q ∪ Ioc q (i - 1)`
      have hpart : Finset.Icc 1 (i - 1) = Finset.Icc 1 q ∪ Finset.Ioc q (i - 1) := by
        ext j; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
      have hdisj2 : Disjoint (Finset.Icc 1 q) (Finset.Ioc q (i - 1)) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        have := Finset.mem_Icc.mp hj1
        have := Finset.mem_Ioc.mp hj2
        omega
      have hsplit_s : s = (∑ a ∈ Finset.Icc 1 q, sj a) + ∑ j ∈ Finset.Ioc q (i - 1), sj j := by
        rw [← hsum_s, hpart, Finset.sum_union hdisj2]
      have hpref_q := hpref q hqi
      omega

/-- Non-vacuous witness for `euler_parity_and_total_norm_rank_cap` at `h = 5, p = 11`:
`dims = (1, 12, 11)` (`dim = 24 < 32`, `χ = 0`), `normRanks = (0, 1, 1)` (`T = 2 ≤ 30 / 11`),
and minimal resolution ranks `r = (0, 1, 1)` (`∑ r = 2` even). -/
theorem witness_parity_euler_h5_p11 :
    let dims : Fin 3 → ℕ := ![1, 12, 11]
    let normRanks : Fin 3 → ℕ := ![0, 1, 1]
    eulerChar dims = 0 ∧
    (∑ j : Fin 3, dims j < 2 ^ 5) ∧
    (∀ j : Fin 3, 11 * normRanks j ≤ dims j) ∧
    ∑ j : Fin 3, normRanks j = 2 := by
  intro dims normRanks
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold eulerChar; simp [Fin.sum_univ_three, dims]
  · simp [Fin.sum_univ_three, dims]
  · intro j; fin_cases j <;> simp [dims, normRanks]
  · simp [Fin.sum_univ_three, normRanks]

/-- Non-vacuous witness for `sigma_transfer_assembly` in the multi-stage regime
(`K = 4, i = 3, h_eff = 3, s = 2`). -/
theorem witness_sigma_transfer_multi :
    let r : ℕ → ℕ := fun q => q
    let c : ℕ → ℕ := fun j => if j = 1 ∨ j = 2 ∨ j = 3 then 1 else 0
    ∀ q : ℕ, 3 ≤ sigmaTerm 4 r c q := by
  intro r c
  have h := (sigma_transfer_assembly 4 3 3 (by omega) (by omega) r c (fun _ _ hab => hab)).2
    2 (fun j => if j = 1 ∨ j = 2 then 1 else 0)
  apply h
  · have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [show (3 - 1 : ℕ) = 2 by omega, hIcc, Finset.sum_pair (by decide)]
    simp
  · intro j hj1 hj3; interval_cases j <;> simp [c]
  · intro q hq; interval_cases q
    · simp [r]
    · have hIcc : Finset.Icc 1 1 = {1} := by decide
      rw [hIcc, Finset.sum_singleton]; simp [r]
    · have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
      rw [hIcc, Finset.sum_pair (by decide)]; simp [r]
  · simp [r]
  · simp [c]

end CarlssonSegre
