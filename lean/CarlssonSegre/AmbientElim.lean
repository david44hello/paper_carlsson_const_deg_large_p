-- Copyright (C) Dave Goel 2026--now. All rights reserved. See LICENSE.
module

public import CarlssonSegre.Pringsheim
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.Polynomial.Basic

@[expose] public section
noncomputable section

namespace CarlssonSegre

/-! # Section 3: Ambient-Restriction Two-Factor Chow Elimination and Rank-Floor Barrier

Proves the algebraic cores of:
- Theorem 3.1 (`thm:ambient-elim`): exact reciprocal factorization of the truncated Whitney sum
  relation in `ℤ[H₁]/(H₁^{t₁ + 1})` with `H₂ = -D_n H₁`, producing a complex root `u₀` of
  `P_rec` with `‖u₀‖ ≥ D_n = p d₀` and deducing every constant-degree elimination regime from
  Theorem 2.3(d).
- Proposition 3.2 (`prop:rank-floor`): pointwise subrank inclusion `Z_{<a} ⊆ V(P)` and
  divisorial nullity elimination (`height(P) ≥ 2` rules out any non-unit scalar factor `f`
  dividing the norm matrix) via Hilbert's Nullstellensatz and Krull's Principal Ideal Theorem.
-/

/-! ### Theorem 3.1 algebraic core: Whitney sum reciprocal factorization -/

/-- Exact degree-`t₁` reciprocal evaluation identity:
`u^{t₁} * c(E₁^∨(1))(u⁻¹) = P_rec(u)` over `ℂ` for all `u ≠ 0`. -/
private lemma eval_twistedChernPoly_inv (t₁ : ℕ) (N : ℕ → ℤ) {u : ℂ} (hu : u ≠ 0) :
    u ^ t₁ * Polynomial.eval u⁻¹ ((twistedChernPoly t₁ N).map (Int.castRingHom ℂ)) =
      Polynomial.eval u ((recChernPoly t₁ N).map (Int.castRingHom ℂ)) := by
  unfold twistedChernPoly recChernPoly
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_add, Polynomial.map_one, poly_eval_sum,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_add, Polynomial.eval_one, Int.coe_castRingHom, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  have hrt : r ≤ t₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hsplit : u ^ t₁ = u ^ r * u ^ (t₁ - r) := by rw [← pow_add, Nat.add_sub_cancel' hrt]
  rw [hsplit]
  have h1 :
      u ^ r * u ^ (t₁ - r) * ((N r : ℂ) * (u⁻¹) ^ r * (1 + u⁻¹) ^ (t₁ - r)) =
        (N r : ℂ) * (u * u⁻¹) ^ r * (u * (1 + u⁻¹)) ^ (t₁ - r) := by
    rw [mul_pow, mul_pow]; ring
  rw [h1, mul_inv_cancel₀ hu, one_pow, mul_one, mul_add, mul_one, mul_inv_cancel₀ hu]

/-- Over `ℂ`, any monic polynomial `R` of degree `a ≥ 1` with `1 ≤ ‖R.eval 0‖` has a complex root
`x₀` with `1 ≤ ‖x₀‖`. -/
private lemma exists_root_norm_ge_one_of_monic (R : Polynomial ℂ) (hmon : R.Monic)
    (hdeg : 1 ≤ R.natDegree) (h0 : 1 ≤ ‖R.eval 0‖) :
    ∃ x₀ : ℂ, R.eval x₀ = 0 ∧ 1 ≤ ‖x₀‖ := by
  -- Use `Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq` on `ℂ`!
  have hsplit : R.Splits := IsAlgClosed.splits R
  have hcard : R.roots.card = R.natDegree := Polynomial.splits_iff_card_roots.mp hsplit
  have hprod : (R.roots.map fun a => Polynomial.X - Polynomial.C a).prod = R :=
    Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon hcard
  have heval0 := congrArg (Polynomial.eval 0) hprod
  rw [Polynomial.eval_multiset_prod, Multiset.map_map] at heval0
  have hnorm_mprod : ∀ s : Multiset ℂ, ‖s.prod‖ = (s.map (fun z : ℂ => ‖z‖)).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a t ih => rw [Multiset.prod_cons, norm_mul, ih, Multiset.map_cons, Multiset.prod_cons]
  have hnorm_prod : (R.roots.map (fun a : ℂ => ‖a‖)).prod = ‖R.eval 0‖ := by
    rw [← heval0, hnorm_mprod, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro a _
    simp
  by_contra hall
  push_neg at hall
  have hlt1 : ∀ a ∈ R.roots, ‖a‖ < 1 := by
    intro a ha
    have hroot : R.eval a = 0 := (Polynomial.mem_roots hmon.ne_zero).mp ha
    exact hall a hroot
  have hne_empty : R.roots ≠ 0 := by
    intro hemp
    rw [hemp, Multiset.card_zero] at hcard
    omega
  have hprod_lt : (R.roots.map (fun a : ℂ => ‖a‖)).prod < 1 := by
    -- Induction on nonempty multiset of reals in `[0, 1)`
    have hgen : ∀ (s : Multiset ℝ), s ≠ 0 → (∀ x ∈ s, 0 ≤ x ∧ x < 1) → s.prod < 1 := by
      intro s
      induction s using Multiset.induction_on with
      | empty => intro h; exact absurd rfl h
      | @cons x t ih =>
        intro _ hall'
        have hx := hall' x (Multiset.mem_cons_self x t)
        rw [Multiset.prod_cons]
        by_cases ht0 : t = 0
        · rw [ht0, Multiset.prod_zero, mul_one]; exact hx.2
        · have ht_lt := ih ht0 (fun y hy => hall' y (Multiset.mem_cons_of_mem hy))
          have ht_nn : 0 ≤ t.prod := Multiset.prod_nonneg (fun y hy => (hall' y (Multiset.mem_cons_of_mem hy)).1)
          nlinarith
    apply hgen (R.roots.map fun a : ℂ => ‖a‖)
    · intro h; exact hne_empty (Multiset.map_eq_zero.mp h)
    · intro y hy
      rcases Multiset.mem_map.mp hy with ⟨a, ha, rfl⟩
      exact ⟨norm_nonneg a, hlt1 a ha⟩
  linarith

/-- **Theorem 3.1 (`thm:ambient-elim`, algebraic core):**
From the truncated Whitney sum relation `c(E₁^∨(1)) ≡ c(Q) * c(E)(-D_n H₁) (mod H₁^{t₁ + 1})`
with `D_n = p * d₀`, `deg c(Q) ≤ t₁ - a`, `deg c(E) ≤ a`, `c(E)(0) = 1`, `1 ≤ a ≤ t₁`,
and nonnegative dual Segre positivity on `ℙ^m` (`1 ≤ t₁ ≤ m`):
1. There exists a complex root `u₀ : ℂ` of `P_rec(u) = 0` with `p * d₀ ≤ ‖u₀‖`;
2. Every constant-degree elimination regime of Theorem 3.1 follows:
   - `t₁ ∈ {1, 2, 3}` eliminates all odd `n ≥ 3` (`d₀ ≥ 2`);
   - `m ≥ t₁` eliminates all odd `n ≥ 13` abstractly (and all odd `n ≥ 11` sharpened);
   - `m ≥ 2 t₁` eliminates all odd `n ≥ 7`;
   - `m ≥ 3 t₁` abstractly (and `2 m ≥ 5 t₁` sharpened) eliminates all odd `n ≥ 5`;
   - `m ≥ 6 t₁` abstractly (and `m ≥ 5 t₁` sharpened) eliminates all odd `n ≥ 3`. -/
theorem chow_factorization_degree_elimination (p t₁ m a d₀ : ℕ)
    (hp : 3 ≤ p) (ht : 1 ≤ t₁) (hm : t₁ ≤ m) (ha1 : 1 ≤ a) (hat : a ≤ t₁) (hd₀ : 1 ≤ d₀)
    (N M : ℕ → ℤ) (hN0 : N 0 = 1) (hM0 : M 0 = 1) (hdual : DualChernRel t₁ (p - 1) N M)
    (hN_nn : ∀ r ≤ t₁, 0 ≤ N r) (hM_nn : ∀ r ≤ t₁, 0 ≤ M r)
    (hSF_nn : ∀ k ≤ m, 0 ≤ segreCoeff t₁ N k) (hSG_nn : ∀ k ≤ m, 0 ≤ segreCoeff t₁ M k)
    (cQ cE : Polynomial ℤ) (hcQ_deg : cQ.natDegree ≤ t₁ - a) (hcE_deg : cE.natDegree ≤ a)
    (hcE0 : cE.coeff 0 = 1)
    (hwhitney : ∀ k ≤ t₁,
      (twistedChernPoly t₁ N).coeff k =
        (cQ * cE.comp (Polynomial.C (-(p * d₀ : ℤ)) * Polynomial.X)).coeff k) :
    (∃ u₀ : ℂ, Polynomial.eval u₀ ((recChernPoly t₁ N).map (Int.castRingHom ℂ)) = 0 ∧
      (p * d₀ : ℝ) ≤ ‖u₀‖) ∧
    (d₀ ≤ 6 ∧ 2 * d₀ - 1 ≤ 11) ∧
    (2 * t₁ ≤ m → d₀ ≤ 3 ∧ 2 * d₀ - 1 ≤ 5) ∧
    (3 * t₁ ≤ m → d₀ ≤ 2 ∧ 2 * d₀ - 1 ≤ 3) ∧
    (6 * t₁ ≤ m → d₀ = 1 ∧ 2 * d₀ - 1 = 1) ∧
    ((∀ r ≤ t₁, N r ≤ (Nat.choose t₁ r : ℤ) * ((p - 1 : ℕ) : ℤ) ^ r) →
      (d₀ ≤ 5 ∧ 2 * d₀ - 1 ≤ 9) ∧
      (2 * t₁ ≤ m → d₀ ≤ 3 ∧ 2 * d₀ - 1 ≤ 5) ∧
      (5 * t₁ ≤ 2 * m → d₀ ≤ 2 ∧ 2 * d₀ - 1 ≤ 3) ∧
      (5 * t₁ ≤ m → d₀ = 1 ∧ 2 * d₀ - 1 = 1)) ∧
    (t₁ ≤ 3 → d₀ = 1 ∧ 2 * d₀ - 1 = 1) := by
  set D : ℤ := (p * d₀ : ℤ)
  have hD_pos : (0 : ℤ) < D := by dsimp [D]; positivity
  -- Both sides of `hwhitney` have `natDegree ≤ t₁`, so they are EQUAL in `ℤ[X]`!
  have hdegL : (twistedChernPoly t₁ N).natDegree ≤ t₁ := by
    unfold twistedChernPoly
    refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le t₁, fun r hr => ?_⟩
    have hrt : r ≤ t₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have h1 : (Polynomial.C (N r) * Polynomial.X ^ r).natDegree ≤ r :=
      Polynomial.natDegree_C_mul_X_pow_le (N r) r
    have h2 : ((1 + Polynomial.X : Polynomial ℤ) ^ (t₁ - r)).natDegree ≤ t₁ - r := by
      refine le_trans Polynomial.natDegree_pow_le ?_
      have h1x : (1 + Polynomial.X : Polynomial ℤ).natDegree ≤ 1 := by
        refine le_trans (Polynomial.natDegree_add_le _ _) ?_
        simp
      have := Nat.mul_le_mul_left (t₁ - r) h1x
      omega
    have hmul := Polynomial.natDegree_mul_le (p := Polynomial.C (N r) * Polynomial.X ^ r)
      (q := (1 + Polynomial.X : Polynomial ℤ) ^ (t₁ - r))
    dsimp only [Function.comp_apply]
    omega
  have hdegR : (cQ * cE.comp (Polynomial.C (-D) * Polynomial.X)).natDegree ≤ t₁ := by
    refine le_trans Polynomial.natDegree_mul_le ?_
    have hcomp_deg : (cE.comp (Polynomial.C (-D) * Polynomial.X)).natDegree ≤ a := by
      refine le_trans Polynomial.natDegree_comp_le ?_
      have hlin : (Polynomial.C (-D) * Polynomial.X).natDegree ≤ 1 := by
        simpa using Polynomial.natDegree_C_mul_X_pow_le (-D) 1
      calc cE.natDegree * (Polynomial.C (-D) * Polynomial.X).natDegree
          ≤ a * 1 := Nat.mul_le_mul hcE_deg hlin
        _ = a := mul_one a
    omega
  have hpoly_eq : twistedChernPoly t₁ N = cQ * cE.comp (Polynomial.C (-D) * Polynomial.X) := by
    ext k
    by_cases hk : k ≤ t₁
    · exact hwhitney k hk
    · push_neg at hk
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdegL hk),
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdegR hk)]
  -- Extract leading coefficient `cE.coeff a ≠ 0` from `coeff t₁` of `hpoly_eq`!
  -- Wait: `(twistedChernPoly t₁ N).coeff t₁ = ∑_{r=0}^{t₁} N r ≥ N 0 = 1 > 0`!
  have hP0_ge : 1 ≤ (twistedChernPoly t₁ N).coeff t₁ := by
    have hsum_eq : (twistedChernPoly t₁ N).coeff t₁ = ∑ r ∈ Finset.range (t₁ + 1), N r := by
      unfold twistedChernPoly
      rw [poly_coeff_sum]
      apply Finset.sum_congr rfl
      intro r hr
      have hrt : r ≤ t₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [mul_assoc, Polynomial.coeff_C_mul, mul_comm (Polynomial.X ^ r), Polynomial.coeff_mul_X_pow',
          if_pos hrt]
      have hlead : ∀ k : ℕ, ((1 + Polynomial.X : Polynomial ℤ) ^ k).coeff k = 1 := by
        intro k
        rw [add_pow, poly_coeff_sum, Finset.sum_eq_single 0]
        · simp
        · intro j hj hj0
          have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hne : k ≠ k - j := by omega
          simp [Polynomial.coeff_X_pow, hne]
        · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) h
      rw [hlead (t₁ - r), mul_one]
    rw [hsum_eq]
    have h0le := Finset.single_le_sum (f := N)
      (fun r hr => hN_nn r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)))
      (Finset.mem_range.mpr (Nat.succ_pos t₁))
    linarith [hN0]
  -- Compute `(cQ * cE.comp (C (-D) * X)).coeff t₁ = cQ.coeff (t₁ - a) * cE.coeff a * (-D)^a`
  have hR_top :
      (cQ * cE.comp (Polynomial.C (-D) * Polynomial.X)).coeff t₁ =
        cQ.coeff (t₁ - a) * (cE.coeff a * (-D) ^ a) := by
    rw [Polynomial.coeff_mul, Finset.sum_eq_single (t₁ - a, a)]
    · congr 1
      -- `(cE.comp (C (-D) * X)).coeff a = cE.coeff a * (-D)^a`
      rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, poly_coeff_sum,
          Finset.sum_eq_single a]
      · rw [mul_pow, ← map_pow, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul,
            Polynomial.coeff_X_pow_self, mul_one]
      · intro k _ hka
        rw [mul_pow, ← map_pow, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul,
            Polynomial.coeff_X_pow, if_neg hka.symm, mul_zero]
      · intro ha_not
        have hcEa0 : cE.coeff a = 0 := Polynomial.notMem_support_iff.mp ha_not
        rw [hcEa0, map_zero, zero_mul, Polynomial.coeff_zero]
    · intro p hp hpne
      have hsum := Finset.mem_antidiagonal.mp hp
      by_cases h1 : t₁ - a < p.1
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hcQ_deg h1), zero_mul]
      · have h2 : a < p.2 := by
          by_contra hle; push_neg at hle
          apply hpne; ext <;> omega
        have hcomp_deg : (cE.comp (Polynomial.C (-D) * Polynomial.X)).natDegree ≤ a := by
          refine le_trans Polynomial.natDegree_comp_le ?_
          have hlin : (Polynomial.C (-D) * Polynomial.X).natDegree ≤ 1 := by
            simpa using Polynomial.natDegree_C_mul_X_pow_le (-D) 1
          calc cE.natDegree * (Polynomial.C (-D) * Polynomial.X).natDegree
              ≤ a * 1 := Nat.mul_le_mul hcE_deg hlin
            _ = a := mul_one a
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hcomp_deg h2), mul_zero]
    · intro h
      exact absurd (Finset.mem_antidiagonal.mpr (Nat.sub_add_cancel hat)) h
  have hcEa_ne : cE.coeff a ≠ 0 := by
    intro h0
    have hc := congrArg (fun q => q.coeff t₁) hpoly_eq
    rw [hR_top, h0, zero_mul, mul_zero] at hc
    linarith
  -- Construct monic polynomial `R̃(x) = ∑_{s=0}^a (-1)^s (cE.coeff s) x^{a - s} ∈ ℂ[x]`
  let Rtilde : Polynomial ℂ :=
    ∑ s ∈ Finset.range (a + 1),
      Polynomial.C (((-1 : ℤ) ^ s * cE.coeff s : ℤ) : ℂ) * Polynomial.X ^ (a - s)
  have hRtilde_monic : Rtilde.Monic ∧ Rtilde.natDegree = a := by
    have hcoeff : ∀ k : ℕ, Rtilde.coeff k =
        if k ≤ a then (((-1 : ℤ) ^ (a - k) * cE.coeff (a - k) : ℤ) : ℂ) else 0 := by
      intro k
      simp only [Rtilde, poly_coeff_sum]
      by_cases hk : k ≤ a
      · rw [if_pos hk, Finset.sum_eq_single (a - k)]
        · rw [show a - (a - k) = k by omega, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
        · intro s hs hne
          have hsa : s ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      · rw [if_neg hk]
        apply Finset.sum_eq_zero
        intro s hs
        have hsa : s ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
    have hdeg_le : Rtilde.natDegree ≤ a := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [hcoeff k, if_neg (not_le.mpr hk)]
    have hca : Rtilde.coeff a = 1 := by
      rw [hcoeff a, if_pos (le_refl a), tsub_self, pow_zero, one_mul, hcE0, Int.cast_one]
    have hdeg_eq : Rtilde.natDegree = a := le_antisymm hdeg_le
      (Polynomial.le_natDegree_of_ne_zero (by rw [hca]; exact one_ne_zero))
    refine ⟨?_, hdeg_eq⟩
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg_eq, hca]
  have hRtilde_eval0 : 1 ≤ ‖Rtilde.eval 0‖ := by
    have h0 : Rtilde.eval 0 = (((-1 : ℤ) ^ a * cE.coeff a : ℤ) : ℂ) := by
      simp only [Rtilde, poly_eval_sum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      rw [Finset.sum_eq_single a]
      · simp
      · intro s hs hsa
        have hs' : s ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        rw [zero_pow (by omega), mul_zero]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self a)) h
    rw [h0, Complex.norm_intCast, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
        abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have habs : (1 : ℤ) ≤ |cE.coeff a| := Int.one_le_abs hcEa_ne
    exact_mod_cast habs
  -- Obtain a complex root `x₀` of `Rtilde` with `1 ≤ ‖x₀‖`
  obtain ⟨x₀, hx₀_root, hx₀_norm⟩ := exists_root_norm_ge_one_of_monic Rtilde hRtilde_monic.1
    (by rw [hRtilde_monic.2]; exact ha1) hRtilde_eval0
  set u₀ : ℂ := (D : ℂ) * x₀
  have hD_ne : (D : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hD_pos)
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hx₀_norm; linarith
  have hu₀_ne : u₀ ≠ 0 := mul_ne_zero hD_ne hx₀_ne
  -- Show `(cE.comp (C (-D) * X)).eval (u₀⁻¹) = 0`, hence `P_rec(u₀) = 0`!
  have hcE_zero :
      Polynomial.eval u₀⁻¹ ((cE.comp (Polynomial.C (-D) * Polynomial.X)).map (Int.castRingHom ℂ)) = 0 := by
    have hmul_zero : u₀ ^ a * Polynomial.eval u₀⁻¹
        ((cE.comp (Polynomial.C (-D) * Polynomial.X)).map (Int.castRingHom ℂ)) =
        (D : ℂ) ^ a * Rtilde.eval x₀ := by
      rw [Polynomial.map_comp, Polynomial.eval_comp, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          Int.coe_castRingHom, Int.cast_neg]
      have harg : -(D : ℂ) * u₀⁻¹ = -x₀⁻¹ := by
        dsimp [u₀]; field_simp [hD_ne, hx₀_ne]
      rw [harg, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range' (Int.castRingHom ℂ) (Nat.lt_succ_of_le hcE_deg),
          Finset.mul_sum]
      simp only [Rtilde, poly_eval_sum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s hs
      have hsa : s ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hsplit : u₀ ^ a = (D : ℂ) ^ a * x₀ ^ (a - s) * x₀ ^ s := by
        dsimp [u₀]; rw [mul_pow, mul_assoc, ← pow_add, Nat.sub_add_cancel hsa]
      rw [hsplit, show (-x₀⁻¹) ^ s = (-1 : ℂ) ^ s * (x₀⁻¹) ^ s by rw [← mul_pow]; ring]
      simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
      have hcancel : x₀ ^ s * (x₀⁻¹) ^ s = 1 := by rw [← mul_pow, mul_inv_cancel₀ hx₀_ne, one_pow]
      calc
        (D : ℂ) ^ a * x₀ ^ (a - s) * x₀ ^ s * ((cE.coeff s : ℂ) * ((-1 : ℂ) ^ s * (x₀⁻¹) ^ s))
          = (D : ℂ) ^ a * ((-1 : ℂ) ^ s * (cE.coeff s : ℂ) * x₀ ^ (a - s)) * (x₀ ^ s * (x₀⁻¹) ^ s) := by
            ring
        _ = (D : ℂ) ^ a * ((-1 : ℂ) ^ s * (cE.coeff s : ℂ) * x₀ ^ (a - s)) := by rw [hcancel, mul_one]
    rw [hx₀_root, mul_zero] at hmul_zero
    exact (mul_eq_zero.mp hmul_zero).resolve_left (pow_ne_zero a hu₀_ne)
  have hu₀_root : Polynomial.eval u₀ ((recChernPoly t₁ N).map (Int.castRingHom ℂ)) = 0 := by
    rw [← eval_twistedChernPoly_inv t₁ N hu₀_ne, hpoly_eq, Polynomial.map_mul, Polynomial.eval_mul,
        hcE_zero, mul_zero, mul_zero]
  have hu₀_norm : (p * d₀ : ℝ) ≤ ‖u₀‖ := by
    dsimp [u₀, D]
    rw [norm_mul, Complex.norm_intCast, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
        abs_of_nonneg (by positivity)]
    have hpd_nn : (0 : ℝ) ≤ (p : ℝ) * (d₀ : ℝ) := by positivity
    nlinarith
  have hthresh := universal_odd_degree_thresholds p t₁ m d₀ hp ht hm hd₀ N M hN0 hM0 hdual
    hN_nn hM_nn hSF_nn hSG_nn hu₀_root hu₀_norm
  exact ⟨⟨u₀, hu₀_root, hu₀_norm⟩, hthresh⟩

/-! ### Proposition 3.2 algebraic core: Rank-floor codimension barrier & divisorial nullity elimination -/

/-- **Proposition 3.2 (`prop:rank-floor`, algebraic core):**
Over an algebraically closed field `k`, for any polynomial matrix
`M ∈ Mat_{r×r}(k[x₁, ..., x_v])` and polynomials `P₁, ..., P_s ∈ k[x₁, ..., x_v]` satisfying the
pointwise rank floor `∀ u, (∃ w, P_w(u) ≠ 0) → a ≤ rank(M(u))`:
1. `Z_{<a}(M) ⊆ V(P)` (every `u` with `rank(M(u)) < a` vanishes on all `P_w`);
2. If `Ideal.span (Set.range P) ≠ ⊥`, then `∃ u, a ≤ rank(M(u))` (max rank `≥ a`);
3. **Divisorial nullity elimination:** If `1 ≤ a`, `2 ≤ (Ideal.span (Set.range P)).height`, and
   `Ideal.span (Set.range P) ≠ ⊤`, then NO nonzero non-unit polynomial `f ∈ k[x₁, ..., x_v]`
   can divide every entry of `M`. -/
theorem rank_floor_divisorial_elimination {k : Type*} [Field k] [IsAlgClosed k]
    {v r s : ℕ} (a : ℕ)
    (M : Matrix (Fin r) (Fin r) (MvPolynomial (Fin v) k))
    (P : Fin s → MvPolynomial (Fin v) k)
    (hfloor : ∀ u : Fin v → k, (∃ w : Fin s, MvPolynomial.eval u (P w) ≠ 0) →
      a ≤ (M.map (MvPolynomial.eval u)).rank) :
    (∀ u : Fin v → k, (M.map (MvPolynomial.eval u)).rank < a →
      ∀ w : Fin s, MvPolynomial.eval u (P w) = 0) ∧
    (Ideal.span (Set.range P) ≠ ⊥ →
      ∃ u : Fin v → k, a ≤ (M.map (MvPolynomial.eval u)).rank) ∧
    (1 ≤ a → (2 : ENat) ≤ (Ideal.span (Set.range P)).height → Ideal.span (Set.range P) ≠ ⊤ →
      ∀ f : MvPolynomial (Fin v) k, f ≠ 0 → ¬ IsUnit f → (∀ i j, f ∣ M i j) → False) := by
  have h1 : ∀ u : Fin v → k, (M.map (MvPolynomial.eval u)).rank < a →
      ∀ w : Fin s, MvPolynomial.eval u (P w) = 0 := by
    intro u hlt w
    by_contra hne
    have hge := hfloor u ⟨w, hne⟩
    omega
  refine ⟨h1, ?_, ?_⟩
  · -- Part 2: if `span P ≠ ⊥`, some `P w ≠ 0`; since `k` is algebraically closed (hence infinite),
    -- `∃ u, eval u (P w) ≠ 0`!
    intro hne_bot
    have hex_w : ∃ w : Fin s, P w ≠ 0 := by
      by_contra hall
      push_neg at hall
      apply hne_bot
      rw [Ideal.span_eq_bot]
      rintro q ⟨w, rfl⟩
      exact hall w
    rcases hex_w with ⟨w, hw⟩
    have hex_u : ∃ u : Fin v → k, MvPolynomial.eval u (P w) ≠ 0 := by
      by_contra hall
      push_neg at hall
      exact hw (MvPolynomial.funext (fun x => by rw [hall x, map_zero]))
    rcases hex_u with ⟨u, hu⟩
    exact ⟨u, hfloor u ⟨w, hu⟩⟩
  · -- Part 3: Divisorial nullity elimination via Nullstellensatz + Krull's Principal Ideal Theorem!
    intro ha1 hht2 hne_top f hf0 hf_nu hdiv
    -- Every `u ∈ zeroLocus k (Ideal.span {f})` has `eval u f = 0`, so `M.map (eval u) = 0`,
    -- hence `rank = 0 < a`, so `u ∈ zeroLocus k (Ideal.span (Set.range P))`!
    have hzero_sub :
        MvPolynomial.zeroLocus k (Ideal.span ({f} : Set (MvPolynomial (Fin v) k))) ⊆
          MvPolynomial.zeroLocus k (Ideal.span (Set.range P)) := by
      intro u hu
      have hfu : MvPolynomial.eval u f = 0 :=
        MvPolynomial.mem_zeroLocus_iff.mp hu f (Ideal.subset_span (Set.mem_singleton f))
      have hM0 : M.map (MvPolynomial.eval u) = 0 := by
        ext i j
        simp only [Matrix.map_apply, Matrix.zero_apply]
        rcases hdiv i j with ⟨g, hg⟩
        rw [hg, map_mul, hfu, zero_mul]
      have hrank0 : (M.map (MvPolynomial.eval u)).rank = 0 := by
        rw [hM0]; simp [Matrix.rank]
      have hPw0 : ∀ w : Fin s, MvPolynomial.eval u (P w) = 0 := h1 u (by omega)
      rw [MvPolynomial.mem_zeroLocus_iff]
      intro q hq
      -- `q ∈ Ideal.span (Set.range P)` implies `eval u q = 0`
      have hsub : Ideal.span (Set.range P) ≤ RingHom.ker (MvPolynomial.eval u) := by
        rw [Ideal.span_le]
        rintro _ ⟨w, rfl⟩
        exact hPw0 w
      exact hsub hq
    -- Apply `vanishingIdeal` + Nullstellensatz (`vanishingIdeal_zeroLocus_eq_radical`)
    have hrad : Ideal.span (Set.range P) ≤ (Ideal.span ({f} : Set (MvPolynomial (Fin v) k))).radical := by
      have hanti := MvPolynomial.vanishingIdeal_anti_mono (k := k) hzero_sub
      rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical,
          MvPolynomial.vanishingIdeal_zeroLocus_eq_radical] at hanti
      exact le_trans Ideal.le_radical hanti
    have hf_span_ne_top : Ideal.span ({f} : Set (MvPolynomial (Fin v) k)) ≠ ⊤ := by
      rw [Ideal.ne_top_iff_one, Ideal.mem_span_singleton]
      intro hdvd
      exact hf_nu (isUnit_of_dvd_one hdvd)
    obtain ⟨m, hm_max, hfm⟩ := Ideal.exists_le_maximal _ hf_span_ne_top
    haveI : m.IsPrime := hm_max.isPrime
    obtain ⟨q, hq_min, hqm⟩ := Ideal.exists_minimalPrimes_le hfm
    haveI hq_prime : q.IsPrime := hq_min.1.1
    have hf_le_q : Ideal.span ({f} : Set (MvPolynomial (Fin v) k)) ≤ q := hq_min.1.2
    have hP_le_q : Ideal.span (Set.range P) ≤ q :=
      le_trans hrad (hq_prime.radical_le_iff.mpr hf_le_q)
    have hht_le_q : (Ideal.span (Set.range P)).height ≤ q.height := Ideal.height_mono hP_le_q
    have hkrull_q : q.height ≤ 1 := by
      have h := Ideal.height_le_spanRank_toENat_of_mem_minimalPrimes
        (Ideal.span ({f} : Set (MvPolynomial (Fin v) k))) q hq_min
      have hsr : (Ideal.span ({f} : Set (MvPolynomial (Fin v) k))).spanRank ≤ 1 := by
        simpa using Submodule.spanRank_span_le_card ({f} : Set (MvPolynomial (Fin v) k))
      have hsr_enat : (Ideal.span ({f} : Set (MvPolynomial (Fin v) k))).spanRank.toENat ≤ 1 := by
        have := Cardinal.toENat.monotone hsr
        simpa using this
      exact le_trans h hsr_enat
    have h2le1 : (2 : ENat) ≤ 1 := le_trans hht2 (le_trans hht_le_q hkrull_q)
    exact absurd h2le1 (by decide)

/-- Non-vacuous witness for `chow_factorization_degree_elimination` at `p = 5, t₁ = 2, m = 2, a = 1, d₀ = 1`
with `N = (1, 4, 0)`, `M = (1, 4, 0)`, `cQ = 1 + X`, `cE = 1 - X` (`D_n = 5`, `u₀ = -5`). -/
theorem witness_chow_factorization_p5 :
    let N : ℕ → ℤ := fun r => match r with | 0 => 1 | 1 => 4 | _ => 0
    let cQ : Polynomial ℤ := 1 + Polynomial.X
    let cE : Polynomial ℤ := 1 - Polynomial.X
    DualChernRel 2 4 N N ∧
    cQ.natDegree ≤ 1 ∧ cE.natDegree ≤ 1 ∧ cE.coeff 0 = 1 ∧
    (∀ k ≤ 2, (twistedChernPoly 2 N).coeff k =
      (cQ * cE.comp (Polynomial.C (-(5 * 1 : ℤ)) * Polynomial.X)).coeff k) := by
  intro N cQ cE
  have hdual : DualChernRel 2 4 N N := by
    unfold DualChernRel chernPolyNeg
    simp [Finset.sum_range_succ, N]
    ring
  have hdegQ : cQ.natDegree ≤ 1 := by
    dsimp [cQ]
    refine le_trans (Polynomial.natDegree_add_le _ _) ?_
    simp
  have hdegE : cE.natDegree ≤ 1 := by
    dsimp [cE]
    refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
    simp
  have hcE0 : cE.coeff 0 = 1 := by simp [cE]
  have heq : twistedChernPoly 2 N = cQ * cE.comp (Polynomial.C (-(5 * 1 : ℤ)) * Polynomial.X) := by
    unfold twistedChernPoly
    simp [Finset.sum_range_succ, N, cQ, cE, Polynomial.sub_comp, Polynomial.one_comp, Polynomial.X_comp]
    ring
  exact ⟨hdual, hdegQ, hdegE, hcE0, fun k _ => congrArg (fun p => p.coeff k) heq⟩

end CarlssonSegre
