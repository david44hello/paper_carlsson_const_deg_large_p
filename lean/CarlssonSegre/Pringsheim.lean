-- Copyright (C) Dave Goel 2026--now. All rights reserved. See LICENSE.
module

public import CarlssonSegre.SegreDuality
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Complex.BigOperators
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

@[expose] public section
noncomputable section

namespace CarlssonSegre

/-! # Section 2.3: Finite-`m` Quantitative Pringsheim Root Confinement (Theorem 2.3)

Proves Theorem 2.3(a)–(d) (`thm:finite-m-pringsheim`):
- Part (a): abstract dual-bundle `t₁`-independent complex root confinement `‖z₀‖ < R_abs(α) * δ`,
  exact evaluations `R_abs(1) = 27/4`, `R_abs(2) = 4`, `R_abs(3) = 3`, `R_abs(6) < 2`, and
  `R_abs(α) → 1` as `α → ∞`.
- Part (b): sharpened norm-bundle confinement `‖z₀‖ < R_sharp(α) * δ` under `N_r ≤ C(t₁, r) δ^r`,
  plus concrete bounds `R_sharp(1) = 3 + 2√2 < 6`, `R_sharp(2) < 10/3`, `R_sharp(5/2) < 3`,
  `R_sharp(3) < 3`, `R_sharp(5) < 2`.
- Part (c): exact minimal-dimension low-rank confinement `‖z₀‖ ≤ δ` (`t₁ = 1, 2`) and
  `‖z₀‖ ≤ √3 δ < 2 δ` (`t₁ = 3`).
- Part (d): universal `B`-independent odd-degree thresholds `d₀ ≤ ⌈R⌉ - 1`, `n ≤ 2 ⌈R⌉ - 3`
  for every odd prime `p ≥ 3` (`δ = p - 1`).
-/

/-! ### Negative-binomial infinite series and finite partial-sum bound -/

private lemma sum_negBinom_le (t₁ M : ℕ) (ht : 1 ≤ t₁) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ∑ k ∈ Finset.range (M + 1), (Nat.choose (t₁ + k - 1) k : ℝ) * x ^ k ≤ (1 - x)⁻¹ ^ t₁ := by
  have hgeom : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), x ^ k ≤ (1 - x)⁻¹ := by
    intro n
    have h1mx : 0 < 1 - x := by linarith
    have hmul : (1 - x) * ∑ k ∈ Finset.range (n + 1), x ^ k = 1 - x ^ (n + 1) := by
      have h := geom_sum_mul x (n + 1)
      linarith
    have hle : (1 - x) * ∑ k ∈ Finset.range (n + 1), x ^ k ≤ 1 := by
      rw [hmul]; linarith [pow_nonneg hx0 (n + 1)]
    rw [← one_div, le_div_iff₀ h1mx]
    linarith
  induction t₁ generalizing M with
  | zero => omega
  | succ t₁ ih =>
    cases t₁ with
    | zero =>
      simp only [Nat.reduceAdd, add_tsub_cancel_left, Nat.choose_self, Nat.cast_one, one_mul,
        pow_one]
      exact hgeom M
    | succ n =>
      have hn : 1 ≤ n + 1 := Nat.succ_pos n
      have hhs : ∀ k : ℕ, Nat.choose (n + 1 + 1 + k - 1) k =
          ∑ j ∈ Finset.range (k + 1), Nat.choose (n + 1 + j - 1) j := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [Finset.sum_range_succ, ← ihk]
          have h1 : n + 1 + (k + 1) - 1 = n + 1 + k := by omega
          have h2 : n + 1 + 1 + k - 1 = n + 1 + k := by omega
          have h3 : n + 1 + 1 + (k + 1) - 1 = (n + 1 + k) + 1 := by omega
          rw [h1, h2, h3, Nat.choose_succ_succ]
      have hstep :
          (∑ k ∈ Finset.range (M + 1), (Nat.choose (n + 1 + 1 + k - 1) k : ℝ) * x ^ k) ≤
            (∑ j ∈ Finset.range (M + 1), (Nat.choose (n + 1 + j - 1) j : ℝ) * x ^ j) *
              (∑ l ∈ Finset.range (M + 1), x ^ l) := by
        have hrew :
            (∑ k ∈ Finset.range (M + 1), (Nat.choose (n + 1 + 1 + k - 1) k : ℝ) * x ^ k) =
            ∑ k ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1),
              if j ≤ k then (Nat.choose (n + 1 + j - 1) j : ℝ) * x ^ j * x ^ (k - j) else 0 := by
          apply Finset.sum_congr rfl
          intro k hk
          have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [hhs k, Nat.cast_sum, Finset.sum_mul, ← Finset.sum_filter]
          have hfilt : Finset.filter (fun j => j ≤ k) (Finset.range (M + 1)) = Finset.range (k + 1) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
          rw [hfilt]
          apply Finset.sum_congr rfl
          intro j hj
          have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hjk]
        rw [hrew, Finset.sum_comm, Finset.sum_mul]
        apply Finset.sum_le_sum
        intro j hj
        rw [Finset.mul_sum, ← Finset.sum_filter]
        have hsub :
            (∑ k ∈ Finset.filter (fun k => j ≤ k) (Finset.range (M + 1)),
              (Nat.choose (n + 1 + j - 1) j : ℝ) * x ^ j * x ^ (k - j)) =
            ∑ l ∈ Finset.range (M + 1 - j),
              (Nat.choose (n + 1 + j - 1) j : ℝ) * x ^ j * x ^ l := by
          refine Finset.sum_nbij (fun k => k - j) ?_ ?_ ?_ ?_
          · intro k hk
            have := Finset.mem_filter.mp hk
            have := Finset.mem_range.mp this.1
            exact Finset.mem_range.mpr (by omega)
          · intro k₁ hk₁ k₂ hk₂ h
            dsimp only at h
            have h1 := (Finset.mem_filter.mp hk₁).2
            have h2 := (Finset.mem_filter.mp hk₂).2
            omega
          · intro l hl
            have hl' := Finset.mem_range.mp hl
            refine ⟨j + l, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, ?_⟩
            dsimp only; omega
          · intro _ _; rfl
        rw [hsub]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro l hl; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hl; omega)
        · intro _ _ _; positivity
      rw [pow_succ]
      have h1 := ih M hn
      have h2 := hgeom M
      have hnn1 : 0 ≤ ∑ j ∈ Finset.range (M + 1), (Nat.choose (n + 1 + j - 1) j : ℝ) * x ^ j :=
        Finset.sum_nonneg (fun _ _ => by positivity)
      have hnn2 : 0 ≤ (1 - x)⁻¹ ^ (n + 1) := pow_nonneg (inv_nonneg.mpr (by linarith)) _
      exact le_trans hstep (mul_le_mul h1 h2 (Finset.sum_nonneg (fun _ _ => pow_nonneg hx0 _)) hnn2)

/-! ### Master sum inequality (`eq:master-sum`) -/

private lemma master_sum_ineq (t₁ m δ : ℕ) (ht : 1 ≤ t₁) (hm : t₁ ≤ m) (hδ : 1 ≤ δ)
    (N M : ℕ → ℤ) (hN0 : N 0 = 1) (hM0 : M 0 = 1) (hdual : DualChernRel t₁ δ N M)
    (hN_nn : ∀ r ≤ t₁, 0 ≤ N r) (hM_nn : ∀ r ≤ t₁, 0 ≤ M r)
    (hSF_nn : ∀ k ≤ m, 0 ≤ segreCoeff t₁ N k) (hSG_nn : ∀ k ≤ m, 0 ≤ segreCoeff t₁ M k)
    {z₀ : ℂ} (hroot : Polynomial.eval z₀ ((revChernPoly t₁ N).map (Int.castRingHom ℂ)) = 0)
    (hz : (δ : ℝ) < ‖z₀‖) :
    let R : ℝ := ‖z₀‖ / (δ : ℝ)
    1 ≤ ∑ r ∈ Finset.Icc 1 t₁, ∑ a ∈ Finset.range (m + 1),
      if m + 1 ≤ r + a then
        ((N r : ℝ) / (δ : ℝ) ^ r) * (Nat.choose (t₁ + a - 1) a : ℝ) * R⁻¹ ^ (r + a)
      else 0 := by
  intro R
  have hδpos : (0 : ℝ) < (δ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR1 : 1 < R := (one_lt_div hδpos).mpr hz
  have hRpos : 0 < R := lt_trans zero_lt_one hR1
  have hzpos : 0 < ‖z₀‖ := lt_trans hδpos hz
  have hRd : R * (δ : ℝ) = ‖z₀‖ := div_mul_cancel₀ _ (ne_of_gt hδpos)
  have hcaps := segre_chern_universal_caps t₁ m δ ht hm N M hN0 hM0 hdual hN_nn hM_nn hSF_nn hSG_nn
  -- Evaluate `lacunary_segre_multiplication` at `z₀`
  have hlac := congrArg (fun p => Polynomial.eval z₀ (p.map (Int.castRingHom ℂ)))
    (lacunary_segre_multiplication t₁ m ht hm N hN0)
  rw [Polynomial.map_mul, Polynomial.eval_mul, hroot, zero_mul,
      Polynomial.map_sub, Polynomial.eval_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.map_sum, poly_eval_sum] at hlac
  have hzpow :
      z₀ ^ (m + t₁) =
        ∑ j ∈ Finset.Icc 1 t₁,
          (((-1 : ℤ) ^ (j - 1) * hookCoeff t₁ m N j : ℤ) : ℂ) * z₀ ^ (t₁ - j) := by
    have hsub := sub_eq_zero.mp hlac.symm
    simpa [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] using hsub
  have hnorm_le :
      ‖z₀‖ ^ (m + t₁) ≤
        ∑ j ∈ Finset.Icc 1 t₁, (|hookCoeff t₁ m N j| : ℝ) * ‖z₀‖ ^ (t₁ - j) := by
    rw [← norm_pow, hzpow]
    calc
      ‖∑ j ∈ Finset.Icc 1 t₁,
          (((-1 : ℤ) ^ (j - 1) * hookCoeff t₁ m N j : ℤ) : ℂ) * z₀ ^ (t₁ - j)‖
        ≤ ∑ j ∈ Finset.Icc 1 t₁,
          ‖(((-1 : ℤ) ^ (j - 1) * hookCoeff t₁ m N j : ℤ) : ℂ) * z₀ ^ (t₁ - j)‖ :=
            norm_sum_le _ _
      _ = ∑ j ∈ Finset.Icc 1 t₁, (|hookCoeff t₁ m N j| : ℝ) * ‖z₀‖ ^ (t₁ - j) := by
            apply Finset.sum_congr rfl
            intro j _
            rw [norm_mul, norm_pow, Complex.norm_intCast, Int.cast_mul,
                Int.cast_pow, Int.cast_neg, Int.cast_one, abs_mul, abs_pow, abs_neg, abs_one,
                one_pow, one_mul]
  -- Divide by `‖z₀‖ ^ (m + t₁)`
  have hdiv :
      1 ≤ ∑ j ∈ Finset.Icc 1 t₁, (|hookCoeff t₁ m N j| : ℝ) * ‖z₀‖⁻¹ ^ (m + j) := by
    have hpow_pos : 0 < ‖z₀‖ ^ (m + t₁) := pow_pos hzpos _
    have h1 := div_le_div_of_nonneg_right hnorm_le (le_of_lt hpow_pos)
    rw [div_self (ne_of_gt hpow_pos), div_eq_mul_inv, Finset.sum_mul] at h1
    refine le_trans h1 (le_of_eq ?_)
    apply Finset.sum_congr rfl
    intro j hj
    have hjt : j ≤ t₁ := (Finset.mem_Icc.mp hj).2
    have hsplit : m + t₁ = (t₁ - j) + (m + j) := by omega
    rw [hsplit, pow_add, mul_inv, ← mul_assoc, mul_assoc (|hookCoeff t₁ m N j| : ℝ),
        mul_inv_cancel₀ (pow_ne_zero _ (ne_of_gt hzpos)), mul_one, inv_pow]
  -- Bound each `|hookCoeff t₁ m N j|` by `∑_{r=j}^{t₁} N_r * S_{m+j-r}(F)` and substitute `S_a` cap
  have hstep2 :
      ∑ j ∈ Finset.Icc 1 t₁, (|hookCoeff t₁ m N j| : ℝ) * ‖z₀‖⁻¹ ^ (m + j) ≤
        ∑ j ∈ Finset.Icc 1 t₁, ∑ r ∈ Finset.Icc j t₁,
          ((N r : ℝ) / (δ : ℝ) ^ r) * (Nat.choose (t₁ + (m + j - r) - 1) (m + j - r) : ℝ) *
            R⁻¹ ^ (m + j) := by
    apply Finset.sum_le_sum
    intro j hj
    have hjb := Finset.mem_Icc.mp hj
    have habs_le :
        (|hookCoeff t₁ m N j| : ℝ) ≤
          ∑ r ∈ Finset.Icc j t₁,
            (N r : ℝ) * ((Nat.choose (t₁ + (m + j - r) - 1) (m + j - r) : ℝ) * (δ : ℝ) ^ (m + j - r)) := by
      unfold hookCoeff
      rw [Int.cast_sum]
      calc
        |∑ r ∈ Finset.Icc j t₁, (((-1 : ℤ) ^ (r - j) * N r * segreCoeff t₁ N (m + j - r) : ℤ) : ℝ)|
          ≤ ∑ r ∈ Finset.Icc j t₁,
              |(((-1 : ℤ) ^ (r - j) * N r * segreCoeff t₁ N (m + j - r) : ℤ) : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r ∈ Finset.Icc j t₁,
              (N r : ℝ) * ((Nat.choose (t₁ + (m + j - r) - 1) (m + j - r) : ℝ) * (δ : ℝ) ^ (m + j - r)) := by
            apply Finset.sum_le_sum
            intro r hr
            have hrb := Finset.mem_Icc.mp hr
            have ha_le : m + j - r ≤ m := by omega
            have hNr_nn : (0 : ℝ) ≤ (N r : ℝ) := by exact_mod_cast hN_nn r hrb.2
            have hS_cap := hcaps.1 (m + j - r) ha_le
            have hS_nn : (0 : ℝ) ≤ (segreCoeff t₁ N (m + j - r) : ℝ) := by
              exact_mod_cast hS_cap.1
            have hS_ub : (segreCoeff t₁ N (m + j - r) : ℝ) ≤
                (Nat.choose (t₁ + (m + j - r) - 1) (m + j - r) : ℝ) * (δ : ℝ) ^ (m + j - r) := by
              exact_mod_cast hS_cap.2
            simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, abs_mul, abs_pow,
              abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hNr_nn, abs_of_nonneg hS_nn]
            exact mul_le_mul_of_nonneg_left hS_ub hNr_nn
    calc
      (|hookCoeff t₁ m N j| : ℝ) * ‖z₀‖⁻¹ ^ (m + j)
        ≤ (∑ r ∈ Finset.Icc j t₁,
            (N r : ℝ) * ((Nat.choose (t₁ + (m + j - r) - 1) (m + j - r) : ℝ) *
              (δ : ℝ) ^ (m + j - r))) * ‖z₀‖⁻¹ ^ (m + j) :=
          mul_le_mul_of_nonneg_right habs_le (pow_nonneg (inv_nonneg.mpr (le_of_lt hzpos)) _)
      _ = ∑ r ∈ Finset.Icc j t₁,
            ((N r : ℝ) / (δ : ℝ) ^ r) * (Nat.choose (t₁ + (m + j - r) - 1) (m + j - r) : ℝ) *
              R⁻¹ ^ (m + j) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro r hr
          have hrb := Finset.mem_Icc.mp hr
          have hsplit : m + j = r + (m + j - r) := by omega
          have hRinv : ‖z₀‖⁻¹ = R⁻¹ * (δ : ℝ)⁻¹ := by
            rw [← hRd, mul_inv]
          rw [hRinv, mul_pow, show (δ : ℝ)⁻¹ ^ (m + j) = (δ : ℝ)⁻¹ ^ r * (δ : ℝ)⁻¹ ^ (m + j - r) by
            rw [← pow_add, ← hsplit]]
          have hcancel : (δ : ℝ) ^ (m + j - r) * (δ : ℝ)⁻¹ ^ (m + j - r) = 1 := by
            rw [← mul_pow, mul_inv_cancel₀ (ne_of_gt hδpos), one_pow]
          rw [div_eq_mul_inv, ← inv_pow]
          calc
            (N r : ℝ) * ((Nat.choose (t₁ + (m + j - r) - 1) (m + j - r) : ℝ) * (δ : ℝ) ^ (m + j - r)) *
                (R⁻¹ ^ (m + j) * ((δ : ℝ)⁻¹ ^ r * (δ : ℝ)⁻¹ ^ (m + j - r)))
              = (N r : ℝ) * (δ : ℝ)⁻¹ ^ r * (Nat.choose (t₁ + (m + j - r) - 1) (m + j - r) : ℝ) *
                  R⁻¹ ^ (m + j) * ((δ : ℝ) ^ (m + j - r) * (δ : ℝ)⁻¹ ^ (m + j - r)) := by ring
            _ = (N r : ℝ) * (δ : ℝ)⁻¹ ^ r * (Nat.choose (t₁ + (m + j - r) - 1) (m + j - r) : ℝ) *
                  R⁻¹ ^ (m + j) := by rw [hcancel, mul_one]
  -- Reindex `(j, r)` to `(r, a)` with `a = m + j - r`
  have hreindex :
      (∑ j ∈ Finset.Icc 1 t₁, ∑ r ∈ Finset.Icc j t₁,
        ((N r : ℝ) / (δ : ℝ) ^ r) * (Nat.choose (t₁ + (m + j - r) - 1) (m + j - r) : ℝ) *
          R⁻¹ ^ (m + j)) =
      ∑ r ∈ Finset.Icc 1 t₁, ∑ a ∈ Finset.range (m + 1),
        if m + 1 ≤ r + a then
          ((N r : ℝ) / (δ : ℝ) ^ r) * (Nat.choose (t₁ + a - 1) a : ℝ) * R⁻¹ ^ (r + a)
        else 0 := by
    -- Rewrite both sides over `Finset.Icc 1 t₁ ×ˢ Finset.Icc 1 t₁` vs `Finset.Icc 1 t₁ ×ˢ Finset.range (m+1)`
    -- Easier: swap `j` and `r` on LHS first!
    have hswap :
        (∑ j ∈ Finset.Icc 1 t₁, ∑ r ∈ Finset.Icc j t₁,
          ((N r : ℝ) / (δ : ℝ) ^ r) * (Nat.choose (t₁ + (m + j - r) - 1) (m + j - r) : ℝ) *
            R⁻¹ ^ (m + j)) =
        ∑ r ∈ Finset.Icc 1 t₁, ∑ j ∈ Finset.Icc 1 r,
          ((N r : ℝ) / (δ : ℝ) ^ r) * (Nat.choose (t₁ + (m + j - r) - 1) (m + j - r) : ℝ) *
            R⁻¹ ^ (m + j) := by
      have h1 : ∀ j ∈ Finset.Icc 1 t₁,
          (∑ r ∈ Finset.Icc j t₁,
            ((N r : ℝ) / (δ : ℝ) ^ r) * (Nat.choose (t₁ + (m + j - r) - 1) (m + j - r) : ℝ) *
              R⁻¹ ^ (m + j)) =
          ∑ r ∈ Finset.Icc 1 t₁,
            if j ≤ r then
              ((N r : ℝ) / (δ : ℝ) ^ r) * (Nat.choose (t₁ + (m + j - r) - 1) (m + j - r) : ℝ) *
                R⁻¹ ^ (m + j)
            else 0 := by
        intro j hj
        have hjb := Finset.mem_Icc.mp hj
        rw [← Finset.sum_filter]
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext r; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r hr
      have hrb := Finset.mem_Icc.mp hr
      rw [← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hswap]
    apply Finset.sum_congr rfl
    intro r hr
    have hrb := Finset.mem_Icc.mp hr
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij (fun j => m + j - r) ?_ ?_ ?_ ?_
    · intro j hj
      have hjb := Finset.mem_Icc.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
    · intro j₁ hj₁ j₂ hj₂ h
      dsimp only at h
      have h1 := Finset.mem_Icc.mp hj₁
      have h2 := Finset.mem_Icc.mp hj₂
      omega
    · intro a ha
      have ham := Finset.mem_filter.mp ha
      have ha' := Nat.lt_succ_iff.mp (Finset.mem_range.mp ham.1)
      refine ⟨r + a - m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      dsimp only; omega
    · intro j hj
      have hjb := Finset.mem_Icc.mp hj
      rw [show r + (m + j - r) = m + j by omega]
  linarith [hdiv, hstep2, hreindex]

/-! ### Part (a): Abstract dual-bundle confinement (`R_abs`) -/

/-- **Theorem 2.3(a) (`thm:finite-m-pringsheim`, abstract dual-bundle confinement):**
For `1 ≤ t₁ ≤ m`, `1 ≤ δ`, and a nonnegative dual Chern/Segre pair `(N, M)`, every complex root
`z₀ : ℂ` of `P_F(z) = 0` satisfies `‖z₀‖ < R_abs (m / t₁) * δ` (and symmetrically
`‖(δ : ℂ) - z₀‖ < R_abs (m / t₁) * δ`). -/
theorem finite_m_pringsheim_abstract (t₁ m δ : ℕ) (ht : 1 ≤ t₁) (hm : t₁ ≤ m) (hδ : 1 ≤ δ)
    (N M : ℕ → ℤ) (hN0 : N 0 = 1) (hM0 : M 0 = 1) (hdual : DualChernRel t₁ δ N M)
    (hN_nn : ∀ r ≤ t₁, 0 ≤ N r) (hM_nn : ∀ r ≤ t₁, 0 ≤ M r)
    (hSF_nn : ∀ k ≤ m, 0 ≤ segreCoeff t₁ N k) (hSG_nn : ∀ k ≤ m, 0 ≤ segreCoeff t₁ M k)
    {z₀ : ℂ} (hroot : Polynomial.eval z₀ ((revChernPoly t₁ N).map (Int.castRingHom ℂ)) = 0) :
    ‖z₀‖ < R_abs ((m : ℝ) / (t₁ : ℝ)) * (δ : ℝ) := by
  have htpos : (0 : ℝ) < (t₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hδpos : (0 : ℝ) < (δ : ℝ) := Nat.cast_pos.mpr (by omega)
  set α : ℝ := (m : ℝ) / (t₁ : ℝ)
  have hα1 : 1 ≤ α := (one_le_div htpos).mpr (Nat.cast_le.mpr hm)
  have hαpos : 0 < α := lt_of_lt_of_le zero_lt_one hα1
  have hm_eq : (m : ℝ) = α * (t₁ : ℝ) := (div_mul_cancel₀ _ (ne_of_gt htpos)).symm
  -- Core two-variable exponential-tilt contradiction helper
  have hcore : ∀ (x y : ℝ), 0 < x → x ≤ y → y < 1 →
      let R : ℝ := ‖z₀‖ / (δ : ℝ)
      1 < R → 1 < y * R →
      1 ≤ (x * R * (1 - x)) * ((y * R) ^ (α - 1) * (1 - y)) → False := by
    intro x y hxpos hxy hy1 R hR1 hY1 hprod_ge
    have hRpos : 0 < R := lt_trans zero_lt_one hR1
    have hypos : 0 < y := lt_of_lt_of_le hxpos hxy
    have hXpos : 0 < x * R := mul_pos hxpos hRpos
    have hYpos : 0 < y * R := mul_pos hypos hRpos
    have hXleY : x * R ≤ y * R := mul_le_mul_of_nonneg_right hxy (le_of_lt hRpos)
    have h1mx : 0 < 1 - x := by linarith
    have h1my : 0 < 1 - y := by linarith
    have hcaps := segre_chern_universal_caps t₁ m δ ht hm N M hN0 hM0 hdual hN_nn hM_nn hSF_nn hSG_nn
    have hms := master_sum_ineq t₁ m δ ht hm hδ N M hN0 hM0 hdual hN_nn hM_nn hSF_nn hSG_nn hroot
      ((one_lt_div hδpos).mp hR1)
    dsimp only at hms
    -- Tilt each term `(r, a)` by `(x R)^r * (y R)^a / ((x R)^{t₁} * (y R)^{m + 1 - t₁}) ≥ 1`
    have hdenom_pos : 0 < (x * R) ^ t₁ * (y * R) ^ (m + 1 - t₁) :=
      mul_pos (pow_pos hXpos _) (pow_pos hYpos _)
    have htilt :
        1 ≤ ((x * R) ^ t₁ * (y * R) ^ (m + 1 - t₁))⁻¹ *
          ((∑ r ∈ Finset.Icc 1 t₁, (Nat.choose (t₁ + r - 1) r : ℝ) * x ^ r) *
           (∑ a ∈ Finset.range (m + 1), (Nat.choose (t₁ + a - 1) a : ℝ) * y ^ a)) := by
      refine le_trans hms ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro r hr
      have hrb := Finset.mem_Icc.mp hr
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro a ha
      have ha' := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      by_cases hra : m + 1 ≤ r + a
      · rw [if_pos hra]
        have hNr_ub : (N r : ℝ) / (δ : ℝ) ^ r ≤ (Nat.choose (t₁ + r - 1) r : ℝ) := by
          rw [div_le_iff₀ (pow_pos hδpos r)]
          exact_mod_cast (hcaps.2.2.1 r hrb.2).2
        have hratio_ge : 1 ≤ (x * R) ^ r * (y * R) ^ a / ((x * R) ^ t₁ * (y * R) ^ (m + 1 - t₁)) := by
          rw [one_le_div hdenom_pos]
          -- `(x R)^{t₁} (y R)^{m + 1 - t₁} ≤ (x R)^r (y R)^{m + 1 - r} ≤ (x R)^r (y R)^a`
          have hstepA : (x * R) ^ t₁ * (y * R) ^ (m + 1 - t₁) ≤ (x * R) ^ r * (y * R) ^ (m + 1 - r) := by
            have h1 : t₁ = r + (t₁ - r) := by omega
            have h2 : m + 1 - r = (m + 1 - t₁) + (t₁ - r) := by omega
            have hpow : (x * R) ^ (t₁ - r) ≤ (y * R) ^ (t₁ - r) :=
              pow_le_pow_left₀ (le_of_lt hXpos) hXleY (t₁ - r)
            have hfac : 0 ≤ (x * R) ^ r * (y * R) ^ (m + 1 - t₁) := by positivity
            have hmul := mul_le_mul_of_nonneg_left hpow hfac
            have hL : (x * R) ^ t₁ * (y * R) ^ (m + 1 - t₁) =
                (x * R) ^ r * (y * R) ^ (m + 1 - t₁) * (x * R) ^ (t₁ - r) := by
              conv_lhs => arg 1; rw [h1, pow_add]
              ring
            have hR : (x * R) ^ r * (y * R) ^ (m + 1 - r) =
                (x * R) ^ r * (y * R) ^ (m + 1 - t₁) * (y * R) ^ (t₁ - r) := by
              conv_lhs => arg 2; rw [h2, pow_add]
              ring
            rw [hL, hR]
            exact hmul
          have hstepB : (x * R) ^ r * (y * R) ^ (m + 1 - r) ≤ (x * R) ^ r * (y * R) ^ a := by
            apply mul_le_mul_of_nonneg_left _ (pow_nonneg (le_of_lt hXpos) r)
            exact pow_le_pow_right₀ (le_of_lt hY1) (by omega)
          exact le_trans hstepA hstepB
        have hterm_nn : 0 ≤ (Nat.choose (t₁ + r - 1) r : ℝ) * (Nat.choose (t₁ + a - 1) a : ℝ) *
            R⁻¹ ^ (r + a) := by positivity
        have hmul1 :
            ((N r : ℝ) / (δ : ℝ) ^ r) * (Nat.choose (t₁ + a - 1) a : ℝ) * R⁻¹ ^ (r + a) ≤
              (Nat.choose (t₁ + r - 1) r : ℝ) * (Nat.choose (t₁ + a - 1) a : ℝ) * R⁻¹ ^ (r + a) := by
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg (inv_nonneg.mpr (le_of_lt hRpos)) _)
          exact mul_le_mul_of_nonneg_right hNr_ub (Nat.cast_nonneg _)
        refine le_trans hmul1 ?_
        have hmul2 := mul_le_mul_of_nonneg_left hratio_ge hterm_nn
        rw [mul_one] at hmul2
        refine le_trans hmul2 (le_of_eq ?_)
        rw [mul_pow, mul_pow, pow_add R⁻¹ r a, div_eq_mul_inv]
        have hRc1 : R⁻¹ ^ r * R ^ r = 1 := by rw [← mul_pow, inv_mul_cancel₀ (ne_of_gt hRpos), one_pow]
        have hRc2 : R⁻¹ ^ a * R ^ a = 1 := by rw [← mul_pow, inv_mul_cancel₀ (ne_of_gt hRpos), one_pow]
        calc
          (Nat.choose (t₁ + r - 1) r : ℝ) * (Nat.choose (t₁ + a - 1) a : ℝ) * (R⁻¹ ^ r * R⁻¹ ^ a) *
              (x ^ r * R ^ r * (y ^ a * R ^ a) * ((x * R) ^ t₁ * (y * R) ^ (m + 1 - t₁))⁻¹)
            = ((x * R) ^ t₁ * (y * R) ^ (m + 1 - t₁))⁻¹ *
                ((Nat.choose (t₁ + r - 1) r : ℝ) * x ^ r * ((Nat.choose (t₁ + a - 1) a : ℝ) * y ^ a)) *
                (R⁻¹ ^ r * R ^ r) * (R⁻¹ ^ a * R ^ a) := by ring
          _ = ((x * R) ^ t₁ * (y * R) ^ (m + 1 - t₁))⁻¹ *
                ((Nat.choose (t₁ + r - 1) r : ℝ) * x ^ r * ((Nat.choose (t₁ + a - 1) a : ℝ) * y ^ a)) := by
              rw [hRc1, hRc2, mul_one, mul_one]
      · rw [if_neg hra]
        positivity
    -- Strictly increase LHS sum by adding the `r = 0` term (`= 1 > 0`)
    have hsum_r_lt :
        (∑ r ∈ Finset.Icc 1 t₁, (Nat.choose (t₁ + r - 1) r : ℝ) * x ^ r) < (1 - x)⁻¹ ^ t₁ := by
      have hfull := sum_negBinom_le t₁ t₁ ht (le_of_lt hxpos) (lt_of_le_of_lt hxy hy1)
      have hsplit :
          (∑ r ∈ Finset.range (t₁ + 1), (Nat.choose (t₁ + r - 1) r : ℝ) * x ^ r) =
            1 + ∑ r ∈ Finset.Icc 1 t₁, (Nat.choose (t₁ + r - 1) r : ℝ) * x ^ r := by
        rw [Finset.sum_range_succ']
        simp only [add_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one]
        rw [add_comm]
        congr 1
        refine Finset.sum_nbij (fun r => r + 1) ?_ ?_ ?_ ?_
        · intro r hr; exact Finset.mem_Icc.mpr ⟨Nat.succ_pos r, Nat.succ_le_of_lt (Finset.mem_range.mp hr)⟩
        · intro _ _ _ _ h; dsimp only at h; omega
        · intro r hr
          refine ⟨r - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega), ?_⟩
          dsimp only; have := Finset.mem_Icc.mp hr; omega
        · intro _ _; rfl
      linarith
    have hsum_a_pos : 0 < ∑ a ∈ Finset.range (m + 1), (Nat.choose (t₁ + a - 1) a : ℝ) * y ^ a := by
      have h0 := Finset.single_le_sum (f := fun a => (Nat.choose (t₁ + a - 1) a : ℝ) * y ^ a)
        (fun a _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (le_of_lt hypos) a))
        (Finset.mem_range.mpr (Nat.succ_pos m))
      simp only [add_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one] at h0
      linarith
    have hsum_a_le :
        (∑ a ∈ Finset.range (m + 1), (Nat.choose (t₁ + a - 1) a : ℝ) * y ^ a) ≤ (1 - y)⁻¹ ^ t₁ :=
      sum_negBinom_le t₁ m ht (le_of_lt hypos) hy1
    have hstrict :
        1 < ((x * R) ^ t₁ * (y * R) ^ (m + 1 - t₁))⁻¹ * ((1 - x)⁻¹ ^ t₁ * (1 - y)⁻¹ ^ t₁) := by
      refine lt_of_le_of_lt htilt ?_
      apply mul_lt_mul_of_pos_left _ (inv_pos.mpr hdenom_pos)
      calc
        (∑ r ∈ Finset.Icc 1 t₁, (Nat.choose (t₁ + r - 1) r : ℝ) * x ^ r) *
            (∑ a ∈ Finset.range (m + 1), (Nat.choose (t₁ + a - 1) a : ℝ) * y ^ a)
          < (1 - x)⁻¹ ^ t₁ *
            (∑ a ∈ Finset.range (m + 1), (Nat.choose (t₁ + a - 1) a : ℝ) * y ^ a) :=
              mul_lt_mul_of_pos_right hsum_r_lt hsum_a_pos
        _ ≤ (1 - x)⁻¹ ^ t₁ * (1 - y)⁻¹ ^ t₁ :=
              mul_le_mul_of_nonneg_left hsum_a_le (pow_nonneg (inv_nonneg.mpr (le_of_lt h1mx)) _)
    -- Simplify the RHS: equals `(y * R)⁻¹ * ((x * R * (1 - x)) * ((y * R)^(α - 1) * (1 - y)))⁻¹ ^ t₁`
    have hYpow : (y * R) ^ (m + 1 - t₁) = (y * R) * ((y * R) ^ (α - 1)) ^ t₁ := by
      have h1 : m + 1 - t₁ = 1 + (m - t₁) := by omega
      rw [h1, pow_add, pow_one]
      congr 1
      rw [← Real.rpow_natCast (y * R) (m - t₁), ← Real.rpow_natCast ((y * R) ^ (α - 1)) t₁,
          ← Real.rpow_mul (le_of_lt hYpos)]
      congr 1
      rw [Nat.cast_sub hm, hm_eq]
      ring
    rw [hYpow] at hstrict
    have hrhs_le :
        ((x * R) ^ t₁ * ((y * R) * ((y * R) ^ (α - 1)) ^ t₁))⁻¹ * ((1 - x)⁻¹ ^ t₁ * (1 - y)⁻¹ ^ t₁) ≤
          (y * R)⁻¹ := by
      have hrew :
          ((x * R) ^ t₁ * ((y * R) * ((y * R) ^ (α - 1)) ^ t₁))⁻¹ *
              ((1 - x)⁻¹ ^ t₁ * (1 - y)⁻¹ ^ t₁) =
            (y * R)⁻¹ * (((x * R * (1 - x)) * ((y * R) ^ (α - 1) * (1 - y))) ^ t₁)⁻¹ := by
        simp only [mul_inv, mul_pow, inv_pow]
        ring
      rw [hrew]
      have hpow_ge : 1 ≤ ((x * R * (1 - x)) * ((y * R) ^ (α - 1) * (1 - y))) ^ t₁ :=
        one_le_pow₀ hprod_ge
      have hinv_le : (((x * R * (1 - x)) * ((y * R) ^ (α - 1) * (1 - y))) ^ t₁)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ hpow_ge
      nlinarith [inv_pos.mpr hYpos]
    have hinv_lt : (y * R)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hY1
    linarith
  -- Now split into `1 ≤ α ≤ 2` vs `α > 2`
  by_contra hge
  push_neg at hge
  set R : ℝ := ‖z₀‖ / (δ : ℝ)
  have hR_ge : R_abs α ≤ R := (le_div_iff₀ hδpos).mpr hge
  unfold R_abs at hR_ge
  by_cases hα2 : α ≤ 2
  · rw [if_pos hα2] at hR_ge
    set x : ℝ := α / (α + 2)
    have hxpos : 0 < x := div_pos hαpos (by linarith)
    have hx1 : x < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have h1mx : 1 - x = 2 / (α + 2) := by dsimp [x]; field_simp; ring
    have hbase_pos : 0 < (α + 2) ^ (α + 2) / (4 * α ^ α) := by positivity
    have hX1 : 1 < x * R := by
      have hstep : 1 < x * ((α + 2) ^ (α + 2) / (4 * α ^ α)) ^ (1 / α) := by
        have hgt : 1 < ((α + 2) / 2) ^ (2 / α) :=
          Real.one_lt_rpow (by linarith) (div_pos two_pos hαpos)
        refine lt_of_lt_of_le hgt (le_of_eq ?_)
        have ha2 : 0 < α + 2 := by linarith
        rw [Real.div_rpow (le_of_lt (Real.rpow_pos_of_pos ha2 _)) (by positivity),
            Real.mul_rpow (by norm_num) (le_of_lt (Real.rpow_pos_of_pos hαpos _)),
            ← Real.rpow_mul (le_of_lt ha2), ← Real.rpow_mul (le_of_lt hαpos),
            mul_one_div_cancel (ne_of_gt hαpos), Real.rpow_one,
            show (α + 2) * (1 / α) = 1 + 2 / α by field_simp,
            Real.rpow_add ha2, Real.rpow_one,
            show (4 : ℝ) ^ (1 / α) = (2 : ℝ) ^ (2 / α) by
              rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
              congr 1; ring,
            Real.div_rpow (le_of_lt ha2) (by norm_num)]
        dsimp [x]
        field_simp [ne_of_gt ha2, ne_of_gt hαpos, ne_of_gt (Real.rpow_pos_of_pos two_pos (2 / α))]
      exact lt_of_lt_of_le hstep (mul_le_mul_of_nonneg_left hR_ge (le_of_lt hxpos))
    have hR1 : 1 < R := by nlinarith [hx1, hX1]
    have hprod_ge : 1 ≤ (x * R * (1 - x)) * ((x * R) ^ (α - 1) * (1 - x)) := by
      have hrew : (x * R * (1 - x)) * ((x * R) ^ (α - 1) * (1 - x)) =
          (x * R) ^ α * (1 - x) ^ 2 := by
        have h1 : (x * R) * (x * R) ^ (α - 1) = (x * R) ^ α := by
          calc (x * R) * (x * R) ^ (α - 1) = (x * R) ^ (1 : ℝ) * (x * R) ^ (α - 1) := by rw [Real.rpow_one]
            _ = (x * R) ^ (1 + (α - 1)) := (Real.rpow_add (lt_trans zero_lt_one hX1) 1 (α - 1)).symm
            _ = (x * R) ^ α := by ring_nf
        nlinarith [h1]
      rw [hrew, Real.mul_rpow (le_of_lt hxpos) (by linarith)]
      have hRpow : (α + 2) ^ (α + 2) / (4 * α ^ α) ≤ R ^ α := by
        have h1 := Real.rpow_le_rpow (le_of_lt (Real.rpow_pos_of_pos hbase_pos _)) hR_ge (le_of_lt hαpos)
        rwa [← Real.rpow_mul (le_of_lt hbase_pos), one_div_mul_cancel (ne_of_gt hαpos),
             Real.rpow_one] at h1
      have hfac : x ^ α * (1 - x) ^ 2 = (4 * α ^ α) / (α + 2) ^ (α + 2) := by
        rw [h1mx]
        dsimp [x]
        have ha2 : 0 < α + 2 := by linarith
        rw [Real.div_rpow (le_of_lt hαpos) (le_of_lt ha2), Real.rpow_add ha2,
            Real.rpow_two (α + 2)]
        field_simp [ne_of_gt ha2, ne_of_gt (Real.rpow_pos_of_pos ha2 α)]
        norm_num
      rw [mul_comm (x ^ α), mul_assoc, hfac]
      have hpos : 0 < (4 * α ^ α) / (α + 2) ^ (α + 2) := by positivity
      calc
        (1 : ℝ) = R ^ α * ((4 * α ^ α) / (α + 2) ^ (α + 2)) - (R ^ α - (α + 2) ^ (α + 2) / (4 * α ^ α)) * ((4 * α ^ α) / (α + 2) ^ (α + 2)) := by
          field_simp [ne_of_gt (Real.rpow_pos_of_pos hαpos α),
                      ne_of_gt (Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < α + 2) (α + 2))]
          ring
        _ ≤ R ^ α * ((4 * α ^ α) / (α + 2) ^ (α + 2)) := by nlinarith [hRpow, hpos]
    exact hcore x x hxpos (le_refl x) hx1 hR1 hX1 hprod_ge
  · rw [if_neg hα2] at hR_ge
    push_neg at hα2
    set x : ℝ := 1 / 2
    set y : ℝ := (α - 1) / α
    have hxpos : 0 < x := by norm_num
    have hxy : x ≤ y := by
      dsimp [x, y]
      rw [div_le_div_iff₀ two_pos hαpos]
      linarith
    have hy1 : y < 1 := (div_lt_one hαpos).mpr (by linarith)
    have h1mx : 1 - x = 1 / 2 := by norm_num [x]
    have h1my : 1 - y = 1 / α := by dsimp [y]; field_simp; ring
    have hαm1 : 0 < α - 1 := by linarith
    have hbase_pos : 0 < 4 * α ^ α / (α - 1) ^ (α - 1) := by positivity
    have hY1 : 1 < y * R := by
      have hstep : 1 < y * (4 * α ^ α / (α - 1) ^ (α - 1)) ^ (1 / α) := by
        have hgt : 1 < (4 * (α - 1)) ^ (1 / α) :=
          Real.one_lt_rpow (by linarith) (div_pos one_pos hαpos)
        refine lt_of_lt_of_le hgt (le_of_eq ?_)
        rw [Real.div_rpow (by positivity) (le_of_lt (Real.rpow_pos_of_pos hαm1 _)),
            Real.mul_rpow (by norm_num) (le_of_lt (Real.rpow_pos_of_pos hαpos _)),
            ← Real.rpow_mul (le_of_lt hαpos), mul_one_div_cancel (ne_of_gt hαpos),
            Real.rpow_one, ← Real.rpow_mul (le_of_lt hαm1),
            show (α - 1) * (1 / α) = 1 - 1 / α by field_simp,
            Real.rpow_sub hαm1, Real.rpow_one,
            Real.mul_rpow (by norm_num) (le_of_lt hαm1)]
        dsimp [y]
        field_simp [ne_of_gt hαpos, ne_of_gt hαm1, ne_of_gt (Real.rpow_pos_of_pos hαm1 (1 / α))]
      exact lt_of_lt_of_le hstep (mul_le_mul_of_nonneg_left hR_ge (by positivity))
    have hR1 : 1 < R := by nlinarith [hy1, hY1]
    have hprod_ge : 1 ≤ (x * R * (1 - x)) * ((y * R) ^ (α - 1) * (1 - y)) := by
      have hRpos : 0 < R := lt_trans zero_lt_one hR1
      have hrew : (x * R * (1 - x)) * ((y * R) ^ (α - 1) * (1 - y)) =
          R ^ α * (x * (1 - x) * y ^ (α - 1) * (1 - y)) := by
        rw [Real.mul_rpow (by positivity) (le_of_lt hRpos)]
        have h1 : R * R ^ (α - 1) = R ^ α := by
          calc R * R ^ (α - 1) = R ^ (1 : ℝ) * R ^ (α - 1) := by rw [Real.rpow_one]
            _ = R ^ (1 + (α - 1)) := (Real.rpow_add hRpos 1 (α - 1)).symm
            _ = R ^ α := by ring_nf
        calc
          (x * R * (1 - x)) * (y ^ (α - 1) * R ^ (α - 1) * (1 - y))
            = (R * R ^ (α - 1)) * (x * (1 - x) * y ^ (α - 1) * (1 - y)) := by ring
          _ = R ^ α * (x * (1 - x) * y ^ (α - 1) * (1 - y)) := by rw [h1]
      rw [hrew]
      have hRpow : 4 * α ^ α / (α - 1) ^ (α - 1) ≤ R ^ α := by
        have h1 := Real.rpow_le_rpow (le_of_lt (Real.rpow_pos_of_pos hbase_pos _)) hR_ge (le_of_lt hαpos)
        rwa [← Real.rpow_mul (le_of_lt hbase_pos), one_div_mul_cancel (ne_of_gt hαpos),
             Real.rpow_one] at h1
      have hfac : x * (1 - x) * y ^ (α - 1) * (1 - y) = (α - 1) ^ (α - 1) / (4 * α ^ α) := by
        rw [h1mx, h1my]
        dsimp [x, y]
        rw [Real.div_rpow (le_of_lt hαm1) (le_of_lt hαpos)]
        have h1 : α ^ (α - 1) * α = α ^ α := by
          calc α ^ (α - 1) * α = α ^ (α - 1) * α ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = α ^ ((α - 1) + 1) := (Real.rpow_add hαpos (α - 1) 1).symm
            _ = α ^ α := by ring_nf
        have hden : 4 * α ^ α = 4 * (α ^ (α - 1) * α) := by rw [h1]
        rw [hden]
        field_simp [ne_of_gt hαpos, ne_of_gt (Real.rpow_pos_of_pos hαpos (α - 1))]
        ring
      rw [hfac]
      have hpos : 0 < (α - 1) ^ (α - 1) / (4 * α ^ α) := by positivity
      calc
        (1 : ℝ) = (4 * α ^ α / (α - 1) ^ (α - 1)) * ((α - 1) ^ (α - 1) / (4 * α ^ α)) := by
          field_simp [ne_of_gt (Real.rpow_pos_of_pos hαpos α),
                      ne_of_gt (Real.rpow_pos_of_pos hαm1 (α - 1))]
        _ ≤ R ^ α * ((α - 1) ^ (α - 1) / (4 * α ^ α)) :=
          mul_le_mul_of_nonneg_right hRpow (le_of_lt hpos)
    exact hcore x y hxpos hxy hy1 hR1 hY1 hprod_ge

/-- Concrete evaluations and asymptotic limit `R_abs(α) → 1` as `α → ∞` (Theorem 2.3(a)). -/
theorem R_abs_values_and_limit :
    R_abs 1 = 27 / 4 ∧
    R_abs 2 = 4 ∧
    R_abs 3 = 3 ∧
    R_abs 6 < 2 ∧
    Filter.Tendsto R_abs Filter.atTop (nhds 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold R_abs; norm_num
  · unfold R_abs
    rw [if_pos (by norm_num : (2 : ℝ) ≤ 2)]
    rw [show (2 : ℝ) + 2 = 4 by norm_num, show (4 : ℝ) ^ (4 : ℝ) / (4 * (2 : ℝ) ^ (2 : ℝ)) = 16 by norm_num,
        show (16 : ℝ) = (4 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  · unfold R_abs
    rw [if_neg (by norm_num : ¬ (3 : ℝ) ≤ 2)]
    rw [show (3 : ℝ) - 1 = 2 by norm_num,
        show 4 * (3 : ℝ) ^ (3 : ℝ) / (2 : ℝ) ^ (2 : ℝ) = (3 : ℝ) ^ (3 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num)]
    norm_num
  · unfold R_abs
    rw [if_neg (by norm_num : ¬ (6 : ℝ) ≤ 2)]
    have hlt : (4 * (6 : ℝ) ^ (6 : ℝ) / (6 - 1 : ℝ) ^ (6 - 1 : ℝ)) < (2 : ℝ) ^ (6 : ℝ) := by
      rw [show (6 : ℝ) - 1 = 5 by norm_num]
      norm_num
    have h1 := Real.rpow_lt_rpow (by positivity) hlt (by norm_num : (0 : ℝ) < 1 / 6)
    rwa [← Real.rpow_mul (by norm_num), show (6 : ℝ) * (1 / 6) = 1 by norm_num, Real.rpow_one] at h1
  · -- Limit `R_abs α → 1` as `α → ∞`: for `α > 2`,
    -- `R_abs α = (α / (α - 1)) * (4 * (α - 1)) ^ (1 / α)`
    -- and `log(R_abs α) = log(α / (α - 1)) + log(4 * (α - 1)) / α → 0 + 0 = 0`.
    have hlog : Filter.Tendsto (fun α : ℝ => Real.log (R_abs α)) Filter.atTop (nhds 0) := by
      have heq : ∀ᶠ α : ℝ in Filter.atTop,
          Real.log (R_abs α) =
            Real.log (1 + 1 / (α - 1)) + Real.log (4 * (α - 1)) / α := by
        filter_upwards [Filter.eventually_gt_atTop (2 : ℝ)] with α hα
        have hαm1 : 0 < α - 1 := by linarith
        have hα0 : 0 < α := by linarith
        unfold R_abs
        rw [if_neg (not_le.mpr hα), Real.log_rpow (by positivity),
            Real.log_div (by positivity) (ne_of_gt (Real.rpow_pos_of_pos hαm1 _)),
            Real.log_mul (by norm_num) (ne_of_gt (Real.rpow_pos_of_pos hα0 _)),
            Real.log_rpow hα0, Real.log_rpow hαm1]
        have h1 : 1 + 1 / (α - 1) = α / (α - 1) := by field_simp [ne_of_gt hαm1]; ring
        rw [h1, Real.log_div (ne_of_gt hα0) (ne_of_gt hαm1),
            Real.log_mul (by norm_num) (ne_of_gt hαm1)]
        field_simp [ne_of_gt hα0]
        ring
      rw [Filter.tendsto_congr' heq]
      have ht1 : Filter.Tendsto (fun α : ℝ => Real.log (1 + 1 / (α - 1))) Filter.atTop (nhds 0) := by
        have hsub : Filter.Tendsto (fun α : ℝ => α - 1) Filter.atTop Filter.atTop := by
          simpa [sub_eq_add_neg] using Filter.tendsto_atTop_add_const_right Filter.atTop (-1 : ℝ) Filter.tendsto_id
        have hinv : Filter.Tendsto (fun α : ℝ => 1 / (α - 1)) Filter.atTop (nhds 0) := by
          simpa [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hsub
        have hadd : Filter.Tendsto (fun α : ℝ => 1 + 1 / (α - 1)) Filter.atTop (nhds 1) := by
          simpa [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
        simpa [Function.comp_def, Real.log_one] using (Real.continuousAt_log one_ne_zero).tendsto.comp hadd
      have ht2 : Filter.Tendsto (fun α : ℝ => Real.log (4 * (α - 1)) / α) Filter.atTop (nhds 0) := by
        have h4 : Filter.Tendsto (fun α : ℝ => 4 * (α - 1)) Filter.atTop Filter.atTop := by
          have hsub : Filter.Tendsto (fun α : ℝ => α - 1) Filter.atTop Filter.atTop := by
            simpa [sub_eq_add_neg] using Filter.tendsto_atTop_add_const_right Filter.atTop (-1 : ℝ) Filter.tendsto_id
          exact Filter.Tendsto.const_mul_atTop (by norm_num) hsub
        have hlogx : Filter.Tendsto (fun x : ℝ => Real.log x / x) Filter.atTop (nhds 0) := by
          simpa [pow_one, one_mul, add_zero] using
            Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 1 one_ne_zero
        have hcomp := hlogx.comp h4
        have hrat : Filter.Tendsto (fun α : ℝ => (4 * (α - 1)) / α) Filter.atTop (nhds 4) := by
          have heq2 : ∀ᶠ α : ℝ in Filter.atTop, (4 * (α - 1)) / α = 4 - 4 * α⁻¹ := by
            filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with α hα
            field_simp [ne_of_gt hα]
          rw [Filter.tendsto_congr' heq2]
          have hsub : Filter.Tendsto (fun α : ℝ => (4 : ℝ) - 4 * α⁻¹) Filter.atTop (nhds (4 - 4 * 0)) :=
            tendsto_const_nhds.sub (tendsto_inv_atTop_zero.const_mul 4)
          simpa using hsub
        have hmul := hcomp.mul hrat
        simp only [zero_mul] at hmul
        refine hmul.congr' ?_
        filter_upwards [Filter.eventually_gt_atTop (2 : ℝ)] with α hα
        dsimp only [Function.comp_apply]
        have hne : 4 * (α - 1) ≠ 0 := by linarith
        have hne2 : α - 1 ≠ 0 := by linarith
        field_simp [hne, hne2]
      simpa [add_zero] using ht1.add ht2
    have hexp := (Real.continuous_exp.tendsto 0).comp hlog
    rw [Real.exp_zero] at hexp
    refine hexp.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (2 : ℝ)] with α hα
    dsimp only [Function.comp_apply]
    apply Real.exp_log
    unfold R_abs
    rw [if_neg (not_le.mpr hα)]
    have hαm1 : 0 < α - 1 := by linarith
    have hα0 : 0 < α := by linarith
    positivity

/-! ### Part (b): Sharpened norm-bundle confinement (`R_sharp`) -/

private lemma y_star_bounds {α : ℝ} (hα : 0 < α) :
    0 < y_star α ∧ y_star α < 1 := by
  unfold y_star
  have hsq : 1 < Real.sqrt (1 + α ^ 2) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (1 + α ^ 2) := Real.sqrt_lt_sqrt zero_le_one (by linarith [pow_pos hα 2])
  have hlt : Real.sqrt (1 + α ^ 2) < 1 + α := by
    have h1 : 1 + α ^ 2 < (1 + α) ^ 2 := by nlinarith
    have h2 := Real.sqrt_lt_sqrt (by positivity) h1
    rwa [Real.sqrt_sq (by positivity)] at h2
  exact ⟨div_pos (by linarith) hα, (div_lt_one hα).mpr (by linarith)⟩

/-- For any `y ∈ (0, 1)`, under the sharpened Chern cap `N_r ≤ C(t₁, r) δ^r`, every complex root
`z₀` of `P_F` satisfies `‖z₀‖ < ((1 + y) / ((1 - y) * y^α))^{1/α} * δ`. -/
theorem finite_m_pringsheim_sharp_of_y (t₁ m δ : ℕ) (ht : 1 ≤ t₁) (hm : t₁ ≤ m) (hδ : 1 ≤ δ)
    (N M : ℕ → ℤ) (hN0 : N 0 = 1) (hM0 : M 0 = 1) (hdual : DualChernRel t₁ δ N M)
    (hN_nn : ∀ r ≤ t₁, 0 ≤ N r) (hM_nn : ∀ r ≤ t₁, 0 ≤ M r)
    (hSF_nn : ∀ k ≤ m, 0 ≤ segreCoeff t₁ N k) (hSG_nn : ∀ k ≤ m, 0 ≤ segreCoeff t₁ M k)
    (hN_binom : ∀ r ≤ t₁, N r ≤ (Nat.choose t₁ r : ℤ) * (δ : ℤ) ^ r)
    {z₀ : ℂ} (hroot : Polynomial.eval z₀ ((revChernPoly t₁ N).map (Int.castRingHom ℂ)) = 0)
    {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    let α : ℝ := (m : ℝ) / (t₁ : ℝ)
    ‖z₀‖ < ((1 + y) / ((1 - y) * y ^ α)) ^ (1 / α) * (δ : ℝ) := by
  intro α
  have htpos : (0 : ℝ) < (t₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hδpos : (0 : ℝ) < (δ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hα1 : 1 ≤ α := (one_le_div htpos).mpr (Nat.cast_le.mpr hm)
  have hαpos : 0 < α := lt_of_lt_of_le zero_lt_one hα1
  have h1my : 0 < 1 - y := by linarith
  have hbase_pos : 0 < (1 + y) / ((1 - y) * y ^ α) := by positivity
  by_contra hge
  push_neg at hge
  set R : ℝ := ‖z₀‖ / (δ : ℝ)
  have hR_ge : ((1 + y) / ((1 - y) * y ^ α)) ^ (1 / α) ≤ R := (le_div_iff₀ hδpos).mpr hge
  have hY1 : 1 < y * R := by
    have hstep : 1 < y * ((1 + y) / ((1 - y) * y ^ α)) ^ (1 / α) := by
      have hgt : 1 < ((1 + y) / (1 - y)) ^ (1 / α) :=
        Real.one_lt_rpow ((one_lt_div h1my).mpr (by linarith)) (div_pos one_pos hαpos)
      refine lt_of_lt_of_le hgt (le_of_eq ?_)
      have h1py : 0 < 1 + y := by linarith
      rw [Real.div_rpow (le_of_lt h1py) (le_of_lt h1my),
          Real.div_rpow (le_of_lt h1py) (by positivity),
          Real.mul_rpow (le_of_lt h1my) (le_of_lt (Real.rpow_pos_of_pos hy0 α)),
          ← Real.rpow_mul (le_of_lt hy0), mul_one_div_cancel (ne_of_gt hαpos), Real.rpow_one]
      field_simp [ne_of_gt hy0, ne_of_gt (Real.rpow_pos_of_pos h1my (1 / α))]
    exact lt_of_lt_of_le hstep (mul_le_mul_of_nonneg_left hR_ge (le_of_lt hy0))
  have hR1 : 1 < R := by nlinarith [hy1, hY1]
  have hRpos : 0 < R := lt_trans zero_lt_one hR1
  have hYpos : 0 < y * R := lt_trans zero_lt_one hY1
  have hms := master_sum_ineq t₁ m δ ht hm hδ N M hN0 hM0 hdual hN_nn hM_nn hSF_nn hSG_nn hroot
    ((one_lt_div hδpos).mp hR1)
  dsimp only at hms
  -- Tilt by `(y * R)^(r + a - (m + 1)) ≥ 1`
  have htilt :
      1 ≤ ((y * R) ^ (m + 1))⁻¹ *
        ((∑ r ∈ Finset.Icc 1 t₁, (Nat.choose t₁ r : ℝ) * y ^ r) *
         (∑ a ∈ Finset.range (m + 1), (Nat.choose (t₁ + a - 1) a : ℝ) * y ^ a)) := by
    refine le_trans hms ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_le_sum; intro r hr
    have hrb := Finset.mem_Icc.mp hr
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum; intro a _
    by_cases hra : m + 1 ≤ r + a
    · rw [if_pos hra]
      have hNr_ub : (N r : ℝ) / (δ : ℝ) ^ r ≤ (Nat.choose t₁ r : ℝ) := by
        rw [div_le_iff₀ (pow_pos hδpos r)]
        exact_mod_cast hN_binom r hrb.2
      have hpow_ge : 1 ≤ (y * R) ^ (r + a) / (y * R) ^ (m + 1) := by
        rw [one_le_div (pow_pos hYpos _)]
        exact pow_le_pow_right₀ (le_of_lt hY1) hra
      have hterm_nn : 0 ≤ (Nat.choose t₁ r : ℝ) * (Nat.choose (t₁ + a - 1) a : ℝ) * R⁻¹ ^ (r + a) := by
        positivity
      have h1 :
          ((N r : ℝ) / (δ : ℝ) ^ r) * (Nat.choose (t₁ + a - 1) a : ℝ) * R⁻¹ ^ (r + a) ≤
            (Nat.choose t₁ r : ℝ) * (Nat.choose (t₁ + a - 1) a : ℝ) * R⁻¹ ^ (r + a) := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg (inv_nonneg.mpr (le_of_lt hRpos)) _)
        exact mul_le_mul_of_nonneg_right hNr_ub (Nat.cast_nonneg _)
      refine le_trans h1 ?_
      have h2 := mul_le_mul_of_nonneg_left hpow_ge hterm_nn
      rw [mul_one] at h2
      refine le_trans h2 (le_of_eq ?_)
      rw [mul_pow, div_eq_mul_inv]
      have hRc : R⁻¹ ^ (r + a) * R ^ (r + a) = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ (ne_of_gt hRpos), one_pow]
      rw [pow_add y r a]
      calc
        (Nat.choose t₁ r : ℝ) * (Nat.choose (t₁ + a - 1) a : ℝ) * R⁻¹ ^ (r + a) *
            (y ^ r * y ^ a * R ^ (r + a) * ((y * R) ^ (m + 1))⁻¹)
          = ((y * R) ^ (m + 1))⁻¹ *
              ((Nat.choose t₁ r : ℝ) * y ^ r * ((Nat.choose (t₁ + a - 1) a : ℝ) * y ^ a)) *
              (R⁻¹ ^ (r + a) * R ^ (r + a)) := by ring
        _ = ((y * R) ^ (m + 1))⁻¹ *
              ((Nat.choose t₁ r : ℝ) * y ^ r * ((Nat.choose (t₁ + a - 1) a : ℝ) * y ^ a)) := by
            rw [hRc, mul_one]
    · rw [if_neg hra]; positivity
  -- Strictly bound `∑_{r=1}^{t₁} C(t₁, r) y^r < (1 + y)^{t₁}`
  have hbin_lt : (∑ r ∈ Finset.Icc 1 t₁, (Nat.choose t₁ r : ℝ) * y ^ r) < (1 + y) ^ t₁ := by
    have hbin : (1 + y) ^ t₁ = ∑ r ∈ Finset.range (t₁ + 1), (Nat.choose t₁ r : ℝ) * y ^ r := by
      rw [add_comm, add_pow]
      apply Finset.sum_congr rfl; intro r _
      simp [mul_comm]
    rw [hbin, Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one]
    have heq : (∑ r ∈ Finset.range t₁, (Nat.choose t₁ (r + 1) : ℝ) * y ^ (r + 1)) =
        ∑ r ∈ Finset.Icc 1 t₁, (Nat.choose t₁ r : ℝ) * y ^ r := by
      refine Finset.sum_nbij (fun r => r + 1) ?_ ?_ ?_ ?_
      · intro r hr; exact Finset.mem_Icc.mpr ⟨Nat.succ_pos r, Nat.succ_le_of_lt (Finset.mem_range.mp hr)⟩
      · intro _ _ _ _ h; dsimp only at h; omega
      · intro r hr
        refine ⟨r - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega), ?_⟩
        dsimp only; have := Finset.mem_Icc.mp hr; omega
      · intro _ _; rfl
    linarith
  have hsum_a_pos : 0 < ∑ a ∈ Finset.range (m + 1), (Nat.choose (t₁ + a - 1) a : ℝ) * y ^ a := by
    have h0 := Finset.single_le_sum (f := fun a => (Nat.choose (t₁ + a - 1) a : ℝ) * y ^ a)
      (fun a _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (le_of_lt hy0) a))
      (Finset.mem_range.mpr (Nat.succ_pos m))
    simp only [add_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one] at h0
    linarith
  have hsum_a_le := sum_negBinom_le t₁ m ht (le_of_lt hy0) hy1
  have hstrict : 1 < ((y * R) ^ (m + 1))⁻¹ * ((1 + y) ^ t₁ * (1 - y)⁻¹ ^ t₁) := by
    refine lt_of_le_of_lt htilt ?_
    apply mul_lt_mul_of_pos_left _ (inv_pos.mpr (pow_pos hYpos _))
    calc
      (∑ r ∈ Finset.Icc 1 t₁, (Nat.choose t₁ r : ℝ) * y ^ r) *
          (∑ a ∈ Finset.range (m + 1), (Nat.choose (t₁ + a - 1) a : ℝ) * y ^ a)
        < (1 + y) ^ t₁ *
          (∑ a ∈ Finset.range (m + 1), (Nat.choose (t₁ + a - 1) a : ℝ) * y ^ a) :=
            mul_lt_mul_of_pos_right hbin_lt hsum_a_pos
      _ ≤ (1 + y) ^ t₁ * (1 - y)⁻¹ ^ t₁ :=
            mul_le_mul_of_nonneg_left hsum_a_le (pow_nonneg (by linarith) _)
  -- Rewrite RHS as `(y * R)⁻¹ * ((1 + y) / ((1 - y) * y^α * R^α)) ^ t₁`
  have hYpow : (y * R) ^ (m + 1) = (y * R) * (y ^ α * R ^ α) ^ t₁ := by
    rw [pow_succ', ← Real.mul_rpow (le_of_lt hy0) (le_of_lt hRpos),
        ← Real.rpow_natCast ((y * R) ^ α) t₁, ← Real.rpow_mul (le_of_lt hYpos),
        div_mul_cancel₀ _ (ne_of_gt htpos), Real.rpow_natCast]
  rw [hYpow] at hstrict
  have hRpow : (1 + y) / ((1 - y) * y ^ α) ≤ R ^ α := by
    have h1 := Real.rpow_le_rpow (le_of_lt (Real.rpow_pos_of_pos hbase_pos _)) hR_ge (le_of_lt hαpos)
    rwa [← Real.rpow_mul (le_of_lt hbase_pos), one_div_mul_cancel (ne_of_gt hαpos), Real.rpow_one] at h1
  have hfrac_le : (1 + y) / ((1 - y) * y ^ α * R ^ α) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have h1 := (div_le_iff₀ (by positivity : 0 < (1 - y) * y ^ α)).mp hRpow
    nlinarith
  have hrhs_le :
      ((y * R) * (y ^ α * R ^ α) ^ t₁)⁻¹ * ((1 + y) ^ t₁ * (1 - y)⁻¹ ^ t₁) ≤ (y * R)⁻¹ := by
    have hrew :
        ((y * R) * (y ^ α * R ^ α) ^ t₁)⁻¹ * ((1 + y) ^ t₁ * (1 - y)⁻¹ ^ t₁) =
          (y * R)⁻¹ * ((1 + y) / ((1 - y) * y ^ α * R ^ α)) ^ t₁ := by
      simp only [div_eq_mul_inv, mul_inv, mul_pow, inv_pow]
      ring
    rw [hrew]
    have hpow_le : ((1 + y) / ((1 - y) * y ^ α * R ^ α)) ^ t₁ ≤ 1 :=
      pow_le_one₀ (by positivity) hfrac_le
    nlinarith [inv_pos.mpr hYpos]
  have hinv_lt : (y * R)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hY1
  linarith

/-- **Theorem 2.3(b) (`thm:finite-m-pringsheim`, sharpened norm-bundle confinement):**
Under `N_r ≤ C(t₁, r) δ^r`, every complex root `z₀` of `P_F(z) = 0` satisfies
`‖z₀‖ < R_sharp (m / t₁) * δ`. -/
theorem finite_m_pringsheim_sharp (t₁ m δ : ℕ) (ht : 1 ≤ t₁) (hm : t₁ ≤ m) (hδ : 1 ≤ δ)
    (N M : ℕ → ℤ) (hN0 : N 0 = 1) (hM0 : M 0 = 1) (hdual : DualChernRel t₁ δ N M)
    (hN_nn : ∀ r ≤ t₁, 0 ≤ N r) (hM_nn : ∀ r ≤ t₁, 0 ≤ M r)
    (hSF_nn : ∀ k ≤ m, 0 ≤ segreCoeff t₁ N k) (hSG_nn : ∀ k ≤ m, 0 ≤ segreCoeff t₁ M k)
    (hN_binom : ∀ r ≤ t₁, N r ≤ (Nat.choose t₁ r : ℤ) * (δ : ℤ) ^ r)
    {z₀ : ℂ} (hroot : Polynomial.eval z₀ ((revChernPoly t₁ N).map (Int.castRingHom ℂ)) = 0) :
    ‖z₀‖ < R_sharp ((m : ℝ) / (t₁ : ℝ)) * (δ : ℝ) := by
  have hαpos : 0 < (m : ℝ) / (t₁ : ℝ) := div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
  have hy := y_star_bounds hαpos
  exact finite_m_pringsheim_sharp_of_y t₁ m δ ht hm hδ N M hN0 hM0 hdual hN_nn hM_nn hSF_nn hSG_nn
    hN_binom hroot hy.1 hy.2

/-- Optimality of `y*(α)` on `(0, 1)`: `R_sharp α ≤ ((1 + y) / ((1 - y) * y^α))^(1/α)` for every `y ∈ (0, 1)`. -/
private lemma R_sharp_le_of_y {α y : ℝ} (hα : 0 < α) (hy0 : 0 < y) (hy1 : y < 1) :
    R_sharp α ≤ ((1 + y) / ((1 - y) * y ^ α)) ^ (1 / α) := by
  unfold R_sharp
  have hy_s := y_star_bounds hα
  have hy_s_pos : 0 < y_star α := hy_s.1
  have h1my_s : 0 < 1 - y_star α := by linarith [hy_s.2]
  have h1py_s : 0 < 1 + y_star α := by linarith [hy_s.1]
  have hys_pow_pos : 0 < y_star α ^ α := Real.rpow_pos_of_pos hy_s_pos α
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  let f : ℝ → ℝ := fun t => Real.log (1 + t) - Real.log (1 - t) - α * Real.log t
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt f ((2 * t - α * (1 - t ^ 2)) / ((1 - t ^ 2) * t)) t := by
    intro t ⟨ht0, ht1⟩
    have h1 : HasDerivAt (fun s => Real.log (1 + s)) (1 / (1 + t)) t := by
      have hlin : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by
        simpa using (hasDerivAt_id t).const_add (1 : ℝ)
      exact hlin.log (by linarith)
    have h2 : HasDerivAt (fun s => Real.log (1 - s)) (-1 / (1 - t)) t := by
      have hlin : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      exact hlin.log (by linarith)
    have h3 : HasDerivAt (fun s => α * Real.log s) (α / t) t := by
      have := (Real.hasDerivAt_log (ne_of_gt ht0)).const_mul α
      rwa [← div_eq_mul_inv] at this
    have h := (h1.sub h2).sub h3
    convert h using 1
    have hne1 : 1 + t ≠ 0 := by linarith
    have hne2 : 1 - t ≠ 0 := by linarith
    have hne3 : t ≠ 0 := ne_of_gt ht0
    have hne4 : 1 - t ^ 2 ≠ 0 := by nlinarith
    field_simp [hne1, hne2, hne3, hne4]
    ring
  have hquad : ∀ t : ℝ, 2 * t - α * (1 - t ^ 2) =
      α * (t - y_star α) * (t + (Real.sqrt (1 + α ^ 2) + 1) / α) := by
    intro t
    unfold y_star
    have hsq : Real.sqrt (1 + α ^ 2) ^ 2 = 1 + α ^ 2 := Real.sq_sqrt (by positivity)
    field_simp [ne_of_gt hα]
    nlinarith [hsq]
  have hf_le : f (y_star α) ≤ f y := by
    by_cases hle : y_star α ≤ y
    · by_cases heq : y_star α = y
      · rw [heq]
      · have hlt : y_star α < y := lt_of_le_of_ne hle heq
        have hcont : ContinuousOn f (Set.Icc (y_star α) y) := fun t ht =>
          (hderiv t ⟨lt_of_lt_of_le hy_s.1 ht.1, lt_of_le_of_lt ht.2 hy1⟩).continuousAt.continuousWithinAt
        obtain ⟨c, ⟨hc1, hc2⟩, hmv⟩ := exists_hasDerivAt_eq_slope f _ hlt hcont
          (fun t ht => hderiv t ⟨lt_trans hy_s.1 ht.1, lt_trans ht.2 hy1⟩)
        have hnum_pos : 0 < 2 * c - α * (1 - c ^ 2) := by
          rw [hquad c]
          have h1 : 0 < c - y_star α := by linarith
          have h2 : 0 < c + (Real.sqrt (1 + α ^ 2) + 1) / α := by
            have : 0 < c := lt_trans hy_s.1 hc1
            positivity
          positivity
        have hden_pos : 0 < (1 - c ^ 2) * c := by
          have hc0 : 0 < c := lt_trans hy_s.1 hc1
          have hc_lt1 : c < 1 := lt_trans hc2 hy1
          have : 0 < 1 - c ^ 2 := by nlinarith
          exact mul_pos this hc0
        have hslope_pos : 0 < (f y - f (y_star α)) / (y - y_star α) := by
          rw [← hmv]; exact div_pos hnum_pos hden_pos
        have := (div_pos_iff_of_pos_right (by linarith : 0 < y - y_star α)).mp hslope_pos
        linarith
    · push_neg at hle
      have hcont : ContinuousOn f (Set.Icc y (y_star α)) := fun t ht =>
        (hderiv t ⟨lt_of_lt_of_le hy0 ht.1, lt_of_le_of_lt ht.2 hy_s.2⟩).continuousAt.continuousWithinAt
      obtain ⟨c, ⟨hc1, hc2⟩, hmv⟩ := exists_hasDerivAt_eq_slope f _ hle hcont
        (fun t ht => hderiv t ⟨lt_trans hy0 ht.1, lt_trans ht.2 hy_s.2⟩)
      have hnum_neg : 2 * c - α * (1 - c ^ 2) < 0 := by
        rw [hquad c]
        have h1 : c - y_star α < 0 := by linarith
        have h2 : 0 < c + (Real.sqrt (1 + α ^ 2) + 1) / α := by
          have : 0 < c := lt_trans hy0 hc1
          positivity
        nlinarith [mul_neg_of_pos_of_neg hα h1]
      have hden_pos : 0 < (1 - c ^ 2) * c := by
        have hc0 : 0 < c := lt_trans hy0 hc1
        have hc_lt1 : c < 1 := lt_trans hc2 hy_s.2
        have : 0 < 1 - c ^ 2 := by nlinarith
        exact mul_pos this hc0
      have hslope_neg : (f (y_star α) - f y) / (y_star α - y) < 0 := by
        rw [← hmv]; exact div_neg_of_neg_of_pos hnum_neg hden_pos
      have := (div_neg_iff.mp hslope_neg).resolve_left (by intro h; linarith)
      linarith
  -- Exponentiate `f (y_star α) ≤ f y`
  have hlog_eq : ∀ t : ℝ, 0 < t → t < 1 →
      Real.log ((1 + t) / ((1 - t) * t ^ α)) = f t := by
    intro t ht0 ht1
    rw [Real.log_div (by linarith) (by positivity),
        Real.log_mul (by linarith) (ne_of_gt (Real.rpow_pos_of_pos ht0 α)),
        Real.log_rpow ht0]
    dsimp [f]; ring
  rw [← hlog_eq (y_star α) hy_s.1 hy_s.2, ← hlog_eq y hy0 hy1] at hf_le
  have h1my : 0 < 1 - y := by linarith
  have h1py : 0 < 1 + y := by linarith
  exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hf_le

/-- Concrete evaluations and bounds for `R_sharp` (Theorem 2.3(b)). -/
theorem R_sharp_values :
    R_sharp 1 = 3 + 2 * Real.sqrt 2 ∧
    R_sharp 1 < 6 ∧
    R_sharp 2 < 10 / 3 ∧
    R_sharp (5 / 2) < 3 ∧
    R_sharp 3 < 3 ∧
    R_sharp 5 < 2 := by
  have h1_eq : R_sharp 1 = 3 + 2 * Real.sqrt 2 := by
    unfold R_sharp y_star
    rw [div_one, Real.rpow_one, show (1 : ℝ) / 1 = 1 by norm_num, Real.rpow_one]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h1 : 1 + (1 : ℝ) ^ 2 = 2 := by norm_num
    rw [h1]
    have hden : (1 - (Real.sqrt 2 - 1)) * (Real.sqrt 2 - 1) ≠ 0 := by
      have hlt : 1 < Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
      have hlt2 : Real.sqrt 2 < 2 := by
        rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      nlinarith
    have hden1 : (1 - (Real.sqrt 2 - 1)) ≠ 0 := fun h0 => hden (by rw [h0, zero_mul])
    have hden2 : (Real.sqrt 2 - 1) ≠ 0 := fun h0 => hden (by rw [h0, mul_zero])
    rw [div_eq_iff hden]
    ring_nf
    rw [show Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 by ring, hsq2]
    ring
  have h1_lt : R_sharp 1 < 6 := by
    rw [h1_eq]
    have hsq : Real.sqrt 2 < 3 / 2 := by
      have h := Real.sqrt_lt_sqrt (by norm_num) (show (2 : ℝ) < (3 / 2) ^ 2 by norm_num)
      rwa [Real.sqrt_sq (by norm_num)] at h
    linarith
  have h2_lt : R_sharp 2 < 10 / 3 := by
    refine lt_of_le_of_lt (R_sharp_le_of_y (α := 2) (y := 5 / 8) (by norm_num) (by norm_num) (by norm_num)) ?_
    have hbase : (1 + (5 / 8 : ℝ)) / ((1 - 5 / 8) * (5 / 8 : ℝ) ^ (2 : ℝ)) < (10 / 3 : ℝ) ^ (2 : ℝ) := by
      rw [Real.rpow_two, Real.rpow_two]; norm_num
    have hnn : (0 : ℝ) ≤ (1 + (5 / 8 : ℝ)) / ((1 - 5 / 8) * (5 / 8 : ℝ) ^ (2 : ℝ)) := by
      rw [Real.rpow_two]; norm_num
    have h := Real.rpow_lt_rpow hnn hbase (by norm_num : (0 : ℝ) < 1 / 2)
    rwa [← Real.rpow_mul (by norm_num), show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one] at h
  have h52_lt : R_sharp (5 / 2) < 3 := by
    refine lt_of_le_of_lt (R_sharp_le_of_y (α := 5 / 2) (y := 2 / 3) (by norm_num) (by norm_num) (by norm_num)) ?_
    -- Show `5 / (2/3)^(5/2) < 3^(5/2)` iff `5 < 2^(5/2)` iff `25 < 32`!
    have h25 : (5 : ℝ) < (2 : ℝ) ^ (5 / 2 : ℝ) := by
      have hsq : (25 : ℝ) < ((2 : ℝ) ^ (5 / 2 : ℝ)) ^ (2 : ℝ) := by
        rw [← Real.rpow_mul (by norm_num)]
        norm_num
      have h := Real.rpow_lt_rpow (by norm_num) hsq (by norm_num : (0 : ℝ) < 1 / 2)
      rw [← Real.rpow_mul (by positivity), show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one] at h
      have h25eq : (25 : ℝ) ^ (1 / 2 : ℝ) = 5 := by
        rw [show (25 : ℝ) = (5 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
      linarith
    have hbase : (1 + (2 / 3 : ℝ)) / ((1 - 2 / 3) * (2 / 3 : ℝ) ^ (5 / 2 : ℝ)) < (3 : ℝ) ^ (5 / 2 : ℝ) := by
      rw [show (1 + (2 / 3 : ℝ)) / ((1 - 2 / 3) * (2 / 3 : ℝ) ^ (5 / 2 : ℝ)) =
            5 / (2 / 3 : ℝ) ^ (5 / 2 : ℝ) by ring,
          div_lt_iff₀ (by positivity), ← Real.mul_rpow (by norm_num) (by norm_num),
          show (3 : ℝ) * (2 / 3) = 2 by norm_num]
      exact h25
    have h := Real.rpow_lt_rpow (by positivity) hbase (by norm_num : (0 : ℝ) < 1 / (5 / 2))
    rwa [← Real.rpow_mul (by norm_num), show (5 / 2 : ℝ) * (1 / (5 / 2)) = 1 by norm_num,
         Real.rpow_one] at h
  have h3_lt : R_sharp 3 < 3 := by
    refine lt_of_le_of_lt (R_sharp_le_of_y (α := 3) (y := 2 / 3) (by norm_num) (by norm_num) (by norm_num)) ?_
    have hbase : (1 + (2 / 3 : ℝ)) / ((1 - 2 / 3) * (2 / 3 : ℝ) ^ (3 : ℝ)) < (3 : ℝ) ^ (3 : ℝ) := by
      norm_num
    have h := Real.rpow_lt_rpow (by positivity) hbase (by norm_num : (0 : ℝ) < 1 / 3)
    rwa [← Real.rpow_mul (by norm_num), show (3 : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one] at h
  have h5_lt : R_sharp 5 < 2 := by
    refine lt_of_le_of_lt (R_sharp_le_of_y (α := 5) (y := 4 / 5) (by norm_num) (by norm_num) (by norm_num)) ?_
    have hbase : (1 + (4 / 5 : ℝ)) / ((1 - 4 / 5) * (4 / 5 : ℝ) ^ (5 : ℝ)) < (2 : ℝ) ^ (5 : ℝ) := by
      norm_num
    have h := Real.rpow_lt_rpow (by positivity) hbase (by norm_num : (0 : ℝ) < 1 / 5)
    rwa [← Real.rpow_mul (by norm_num), show (5 : ℝ) * (1 / 5) = 1 by norm_num, Real.rpow_one] at h
  exact ⟨h1_eq, h1_lt, h2_lt, h52_lt, h3_lt, h5_lt⟩

/-! ### Part (c): Exact low-rank confinement (`t₁ ∈ {1, 2, 3}`) -/

/-- From `DualChernRel t₁ δ N M`, `P_F(z) = ∑_{r=0}^{t₁} M_r (z - δ)^{t₁ - r}` in `ℤ[z]`. -/
private lemma revChernPoly_eq_dual_shift (t₁ δ : ℕ) (N M : ℕ → ℤ)
    (hdual : DualChernRel t₁ δ N M) :
    revChernPoly t₁ N =
      ∑ r ∈ Finset.range (t₁ + 1),
        Polynomial.C (M r) * (Polynomial.X - Polynomial.C (δ : ℤ)) ^ (t₁ - r) := by
  -- Evaluate both sides over `ℚ` at all nonzero `z` via `t = 1 / z` (homogeneous degree `t₁`)
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  apply Polynomial.funext
  intro z
  by_cases hz : z = 0
  · subst hz
    -- At `z = 0`, LHS is `(-1)^{t₁} N_{t₁}`, RHS is `∑ M_r (-δ)^{t₁ - r}`;
    -- matches `coeff t₁` of `DualChernRel t₁ δ N M`!
    have hc := congrArg (fun p => p.coeff t₁) hdual
    have hL : (chernPolyNeg t₁ N).coeff t₁ = (-1 : ℤ) ^ t₁ * N t₁ := by
      unfold chernPolyNeg
      rw [poly_coeff_sum, Finset.sum_eq_single t₁]
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
      · intro r _ hrt; rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hrt.symm, mul_zero]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self t₁)) h
    have hR : (∑ r ∈ Finset.range (t₁ + 1),
          Polynomial.C (M r) * Polynomial.X ^ r *
            (1 - Polynomial.C (δ : ℤ) * Polynomial.X) ^ (t₁ - r)).coeff t₁ =
        ∑ r ∈ Finset.range (t₁ + 1), M r * (-(δ : ℤ)) ^ (t₁ - r) := by
      rw [poly_coeff_sum]
      apply Finset.sum_congr rfl
      intro r hr
      have hrt : r ≤ t₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [mul_assoc, Polynomial.coeff_C_mul, mul_comm (Polynomial.X ^ r), Polynomial.coeff_mul_X_pow',
          if_pos hrt]
      congr 1
      have hlead : ∀ k : ℕ, ((1 - Polynomial.C (δ : ℤ) * Polynomial.X) ^ k).coeff k = (-(δ : ℤ)) ^ k := by
        intro k
        rw [sub_eq_add_neg, add_pow, poly_coeff_sum, Finset.sum_eq_single 0]
        · rw [one_pow, one_mul, tsub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
              show -(Polynomial.C (δ : ℤ) * Polynomial.X) = Polynomial.C (-(δ : ℤ)) * Polynomial.X by
                simp,
              mul_pow, ← map_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
        · intro j hj hj0
          have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hne : k ≠ k - j := by omega
          rw [one_pow, one_mul,
              show -(Polynomial.C (δ : ℤ) * Polynomial.X) = Polynomial.C (-(δ : ℤ)) * Polynomial.X by
                simp,
              mul_pow, ← map_pow,
              show (Nat.choose k j : Polynomial ℤ) = Polynomial.C (Nat.choose k j : ℤ) by simp,
              show Polynomial.C ((-(δ : ℤ)) ^ (k - j)) * Polynomial.X ^ (k - j) *
                  Polynomial.C (Nat.choose k j : ℤ) =
                Polynomial.C ((-(δ : ℤ)) ^ (k - j) * (Nat.choose k j : ℤ)) * Polynomial.X ^ (k - j) by
                  rw [map_mul]; ring,
              Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hne, mul_zero]
        · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) h
      exact hlead (t₁ - r)
    rw [hL, hR] at hc
    have hL_eval : Polynomial.eval (0 : ℚ) ((revChernPoly t₁ N).map (Int.castRingHom ℚ)) =
        (((-1 : ℤ) ^ t₁ * N t₁ : ℤ) : ℚ) := by
      unfold revChernPoly
      simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_X, poly_eval_sum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      rw [Finset.sum_eq_single t₁]
      · simp
      · intro r hr hrt
        have hpos : t₁ - r ≠ 0 := by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr); omega
        rw [zero_pow hpos, mul_zero]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self t₁)) h
    rw [hL_eval, hc]
    simp [poly_eval_sum]
  · -- Nonzero `z`: evaluate `DualChernRel` at `z⁻¹` and multiply by `z ^ t₁`
    have hev := congrArg (fun p => Polynomial.eval z⁻¹ (p.map (Int.castRingHom ℚ))) hdual
    have hmul := congrArg (z ^ t₁ * ·) hev
    have hL_eq :
        z ^ t₁ * Polynomial.eval z⁻¹ ((chernPolyNeg t₁ N).map (Int.castRingHom ℚ)) =
          Polynomial.eval z ((revChernPoly t₁ N).map (Int.castRingHom ℚ)) := by
      unfold chernPolyNeg revChernPoly
      simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_X, poly_eval_sum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      have hrt : r ≤ t₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hsplit : z ^ t₁ = z ^ (t₁ - r) * z ^ r := by rw [← pow_add, Nat.sub_add_cancel hrt]
      have hcancel : z ^ r * (z⁻¹) ^ r = 1 := by rw [← mul_pow, mul_inv_cancel₀ hz, one_pow]
      rw [hsplit]
      calc
        z ^ (t₁ - r) * z ^ r * (((-1 : ℤ) ^ r * N r : ℤ) * (z⁻¹) ^ r)
          = (((-1 : ℤ) ^ r * N r : ℤ) : ℚ) * z ^ (t₁ - r) * (z ^ r * (z⁻¹) ^ r) := by ring
        _ = (((-1 : ℤ) ^ r * N r : ℤ) : ℚ) * z ^ (t₁ - r) := by rw [hcancel, mul_one]
    have hR_eq :
        z ^ t₁ * Polynomial.eval z⁻¹
            ((∑ r ∈ Finset.range (t₁ + 1),
              Polynomial.C (M r) * Polynomial.X ^ r *
                (1 - Polynomial.C (δ : ℤ) * Polynomial.X) ^ (t₁ - r)).map (Int.castRingHom ℚ)) =
          Polynomial.eval z
            ((∑ r ∈ Finset.range (t₁ + 1),
              Polynomial.C (M r) * (Polynomial.X - Polynomial.C (δ : ℤ)) ^ (t₁ - r)).map
                (Int.castRingHom ℚ)) := by
      simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_sub, Polynomial.map_one, Int.coe_castRingHom,
        Int.cast_natCast, poly_eval_sum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one,
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      have hrt : r ≤ t₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hsplit : z ^ t₁ = z ^ r * z ^ (t₁ - r) := by rw [← pow_add, Nat.add_sub_cancel' hrt]
      rw [hsplit, show z ^ r * z ^ (t₁ - r) * ((M r : ℚ) * (z⁻¹) ^ r * (1 - (δ : ℚ) * z⁻¹) ^ (t₁ - r)) =
          (M r : ℚ) * (z ^ r * (z⁻¹) ^ r) * (z * (1 - (δ : ℚ) * z⁻¹)) ^ (t₁ - r) by
        rw [mul_pow]; ring]
      rw [← mul_pow, mul_inv_cancel₀ hz, one_pow, mul_one, mul_sub, mul_one, mul_comm (δ : ℚ),
          ← mul_assoc, mul_inv_cancel₀ hz, one_mul]
    rw [← hL_eq, hmul, hR_eq]

/-- Every real root of `P_F` lies in `[0, δ]` (Theorem 2.3(c) opening). -/
theorem real_root_mem_Icc (t₁ δ : ℕ) (N M : ℕ → ℤ)
    (hN0 : N 0 = 1) (hM0 : M 0 = 1) (hdual : DualChernRel t₁ δ N M)
    (hN_nn : ∀ r ≤ t₁, 0 ≤ N r) (hM_nn : ∀ r ≤ t₁, 0 ≤ M r)
    {x : ℝ} (hroot : Polynomial.eval x ((revChernPoly t₁ N).map (Int.castRingHom ℝ)) = 0) :
    0 ≤ x ∧ x ≤ (δ : ℝ) := by
  constructor
  · by_contra hx
    push_neg at hx
    have hpos : 0 < (-1 : ℝ) ^ t₁ * Polynomial.eval x ((revChernPoly t₁ N).map (Int.castRingHom ℝ)) := by
      unfold revChernPoly
      simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_X, poly_eval_sum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Finset.mul_sum]
      have hterm : ∀ r ∈ Finset.range (t₁ + 1),
          (-1 : ℝ) ^ t₁ * (((-1 : ℤ) ^ r * N r : ℤ) : ℝ) * x ^ (t₁ - r) =
            (N r : ℝ) * (-x) ^ (t₁ - r) := by
        intro r hr
        have hrt : r ≤ t₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
            show (-x) ^ (t₁ - r) = (-1 : ℝ) ^ (t₁ - r) * x ^ (t₁ - r) by
              rw [← mul_pow]; simp]
        have hsign : (-1 : ℝ) ^ t₁ * (-1 : ℝ) ^ r = (-1 : ℝ) ^ (t₁ - r) := by
          rw [← pow_add]
          have h2 : t₁ + r = (t₁ - r) + 2 * r := by omega
          rw [h2, pow_add, pow_mul]; norm_num
        calc
          (-1 : ℝ) ^ t₁ * ((-1 : ℝ) ^ r * (N r : ℝ)) * x ^ (t₁ - r)
            = ((-1 : ℝ) ^ t₁ * (-1 : ℝ) ^ r) * (N r : ℝ) * x ^ (t₁ - r) := by ring
          _ = (N r : ℝ) * ((-1 : ℝ) ^ (t₁ - r) * x ^ (t₁ - r)) := by rw [hsign]; ring
      have hsum_eq :
          (∑ r ∈ Finset.range (t₁ + 1),
            (-1 : ℝ) ^ t₁ * ((Int.castRingHom ℝ ((-1 : ℤ) ^ r * N r)) * x ^ (t₁ - r))) =
          ∑ r ∈ Finset.range (t₁ + 1), (N r : ℝ) * (-x) ^ (t₁ - r) := by
        apply Finset.sum_congr rfl
        intro r hr
        rw [Int.coe_castRingHom, ← mul_assoc]
        exact hterm r hr
      rw [hsum_eq]
      have h0le := Finset.single_le_sum (f := fun r => (N r : ℝ) * (-x) ^ (t₁ - r))
        (fun r hr => mul_nonneg (by exact_mod_cast hN_nn r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)))
          (pow_nonneg (by linarith) _))
        (Finset.mem_range.mpr (Nat.succ_pos t₁))
      simp only [hN0, Int.cast_one, one_mul, tsub_zero] at h0le
      exact lt_of_lt_of_le (pow_pos (by linarith) t₁) h0le
    rw [hroot, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  · by_contra hx
    push_neg at hx
    have hshift := congrArg (fun p => Polynomial.eval x (p.map (Int.castRingHom ℝ)))
      (revChernPoly_eq_dual_shift t₁ δ N M hdual)
    rw [hroot] at hshift
    simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_sub, Polynomial.map_X, Int.coe_castRingHom, Int.cast_natCast,
      poly_eval_sum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_X] at hshift
    have h0le := Finset.single_le_sum (f := fun r => (M r : ℝ) * (x - (δ : ℝ)) ^ (t₁ - r))
      (fun r hr => mul_nonneg (by exact_mod_cast hM_nn r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)))
        (pow_nonneg (by linarith) _))
      (Finset.mem_range.mpr (Nat.succ_pos t₁))
    simp only [hM0, Int.cast_one, one_mul, tsub_zero] at h0le
    have hpos : 0 < (x - (δ : ℝ)) ^ t₁ := pow_pos (by linarith) t₁
    linarith

private lemma segreCoeff_two (t₁ : ℕ) (ht : 2 ≤ t₁) (c : ℕ → ℤ) (hc0 : c 0 = 1) :
    segreCoeff t₁ c 2 = c 1 ^ 2 - c 2 := by
  have hc1 := congrArg (PowerSeries.coeff 1) (chernSeriesNeg_mul_segreSeries t₁ c hc0)
  have hc2 := congrArg (PowerSeries.coeff 2) (chernSeriesNeg_mul_segreSeries t₁ c hc0)
  have hcc : ∀ r ≤ t₁, PowerSeries.coeff r (chernSeriesNeg t₁ c) = (-1 : ℤ) ^ r * c r := by
    intro r hr
    unfold chernSeriesNeg
    rw [map_sum, Finset.sum_eq_single r]
    · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_self, mul_one]
    · intro s _ hs; rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, if_neg hs.symm, mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)) h
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, if_neg one_ne_zero,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i (chernSeriesNeg t₁ c) * PowerSeries.coeff j (segreSeries t₁ c)),
      Finset.sum_range_succ, Finset.sum_range_one] at hc1
  simp only [hcc 0 (by omega), hcc 1 (by omega), hc0, pow_zero, pow_one, one_mul, neg_one_mul] at hc1
  have hS0 : segreCoeff t₁ c 0 = 1 := segreCoeff_zero t₁ c hc0
  change segreCoeff t₁ c 1 + -c 1 * segreCoeff t₁ c 0 = 0 at hc1
  rw [hS0, mul_one] at hc1
  have hS1 : segreCoeff t₁ c 1 = c 1 := by linarith
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, if_neg (by decide : (2 : ℕ) ≠ 0),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i (chernSeriesNeg t₁ c) * PowerSeries.coeff j (segreSeries t₁ c)),
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hc2
  simp only [hcc 0 (by omega), hcc 1 (by omega), hcc 2 ht, hc0, pow_zero, pow_one, one_mul,
    neg_one_mul] at hc2
  change segreCoeff t₁ c 2 + -c 1 * segreCoeff t₁ c 1 + (-1 : ℤ) ^ 2 * c 2 * segreCoeff t₁ c 0 = 0 at hc2
  rw [hS0, hS1, mul_one] at hc2
  nlinarith

/-- **Theorem 2.3(c) (`thm:finite-m-pringsheim`, exact low-rank confinement, `t₁ = 1`):**
For any `δ : ℕ`, integer Chern sequences `N, M : ℕ → ℤ` with `N 0 = 1`, `M 0 = 1`,
`DualChernRel 1 δ N M`, and `0 ≤ N r, M r` for `r ≤ 1`, every complex root `z₀ : ℂ` of
`revChernPoly 1 N` satisfies `‖z₀‖ ≤ δ`. -/
theorem low_rank_exact_confinement_t1 (δ : ℕ) (N M : ℕ → ℤ)
    (hN0 : N 0 = 1) (hM0 : M 0 = 1) (hdual : DualChernRel 1 δ N M)
    (hN_nn : ∀ r ≤ 1, 0 ≤ N r) (hM_nn : ∀ r ≤ 1, 0 ≤ M r)
    {z₀ : ℂ} (hroot : Polynomial.eval z₀ ((revChernPoly 1 N).map (Int.castRingHom ℂ)) = 0) :
    ‖z₀‖ ≤ (δ : ℝ) := by
  have heval : z₀ - (N 1 : ℂ) = 0 := by
    unfold revChernPoly at hroot
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hN0, pow_zero, pow_one,
      tsub_zero, tsub_self, one_mul, neg_one_mul, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X, Polynomial.map_one, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one,
      Int.coe_castRingHom, Int.cast_one, Int.cast_neg] at hroot
    linear_combination hroot
  have hz : z₀ = (N 1 : ℂ) := sub_eq_zero.mp heval
  have hreal : Polynomial.eval (N 1 : ℝ) ((revChernPoly 1 N).map (Int.castRingHom ℝ)) = 0 := by
    unfold revChernPoly
    simp [Finset.sum_range_succ, hN0]
  have hIcc := real_root_mem_Icc 1 δ N M hN0 hM0 hdual hN_nn hM_nn hreal
  rw [hz, Complex.norm_intCast, abs_of_nonneg hIcc.1]
  exact hIcc.2

/-- **Theorem 2.3(c) (`thm:finite-m-pringsheim`, exact low-rank confinement, `t₁ = 2`):**
For any `δ : ℕ`, integer Chern sequences `N, M : ℕ → ℤ` with `N 0 = 1`, `M 0 = 1`,
`DualChernRel 2 δ N M`, `0 ≤ N r, M r` for `r ≤ 2`, and `0 ≤ segreCoeff 2 N 2`,
`0 ≤ segreCoeff 2 M 2`, every complex root `z₀ : ℂ` of `revChernPoly 2 N` satisfies `‖z₀‖ ≤ δ`. -/
theorem low_rank_exact_confinement_t2 (δ : ℕ) (N M : ℕ → ℤ)
    (hN0 : N 0 = 1) (hM0 : M 0 = 1) (hdual : DualChernRel 2 δ N M)
    (hN_nn : ∀ r ≤ 2, 0 ≤ N r) (hM_nn : ∀ r ≤ 2, 0 ≤ M r)
    (hSF2 : 0 ≤ segreCoeff 2 N 2) (hSG2 : 0 ≤ segreCoeff 2 M 2)
    {z₀ : ℂ} (hroot : Polynomial.eval z₀ ((revChernPoly 2 N).map (Int.castRingHom ℂ)) = 0) :
    ‖z₀‖ ≤ (δ : ℝ) := by
  by_cases him : z₀.im = 0
  · have hz : z₀ = (z₀.re : ℂ) := Complex.ext rfl (by simp [him])
    have hreal : Polynomial.eval z₀.re ((revChernPoly 2 N).map (Int.castRingHom ℝ)) = 0 := by
      have h1 : (((Polynomial.eval z₀.re ((revChernPoly 2 N).map (Int.castRingHom ℝ))) : ℝ) : ℂ) = 0 := by
        rw [hz] at hroot
        rw [← hroot]
        unfold revChernPoly
        simp [Finset.sum_range_succ]
      exact Complex.ofReal_eq_zero.mp h1
    have hIcc := real_root_mem_Icc 2 δ N M hN0 hM0 hdual hN_nn hM_nn hreal
    rw [hz, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hIcc.1]
    exact hIcc.2
  · have hpoly : z₀ ^ 2 - (N 1 : ℂ) * z₀ + (N 2 : ℂ) = 0 := by
      unfold revChernPoly at hroot
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hN0,
        Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Int.coe_castRingHom] at hroot
      push_cast at hroot
      linear_combination hroot
    set c : ℝ := z₀.re
    set s : ℝ := z₀.im
    set r : ℝ := ‖z₀‖ ^ 2
    have hr : r = c ^ 2 + s ^ 2 := by
      dsimp [r, c, s]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have him_eq := congrArg Complex.im hpoly
    have hre_eq := congrArg Complex.re hpoly
    simp only [Complex.zero_im, Complex.zero_re, Complex.add_im, Complex.add_re, Complex.sub_im,
      Complex.sub_re, Complex.mul_im, Complex.mul_re, sq, Complex.intCast_re, Complex.intCast_im,
      zero_mul, mul_zero, sub_zero, add_zero] at him_eq hre_eq
    have hN1 : (N 1 : ℝ) = 2 * c := by
      have : s * (2 * c - (N 1 : ℝ)) = 0 := by dsimp [c, s]; linarith [him_eq]
      rcases mul_eq_zero.mp this with hs0 | h
      · exact absurd hs0 him
      · linarith
    have hN2 : (N 2 : ℝ) = r := by
      have hc_eq : z₀.re = c := rfl
      have hs_eq : z₀.im = s := rfl
      rw [hc_eq, hs_eq] at hre_eq
      linear_combination hre_eq + c * hN1 - hr
    have hM12 : M 1 = 2 * (δ : ℤ) - N 1 ∧ M 2 = (δ : ℤ) ^ 2 - (δ : ℤ) * N 1 + N 2 := by
      have hshift := revChernPoly_eq_dual_shift 2 δ N M hdual
      have hev_d := congrArg (Polynomial.eval (δ : ℤ)) hshift
      have hev_d1 := congrArg (Polynomial.eval ((δ : ℤ) + 1)) hshift
      unfold revChernPoly at hev_d hev_d1
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hN0, hM0,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_sub] at hev_d hev_d1
      ring_nf at hev_d hev_d1
      constructor <;> linarith
    have hMrel : (M 1 : ℝ) = 2 * (δ : ℝ) - (N 1 : ℝ) ∧
        (M 2 : ℝ) = (δ : ℝ) ^ 2 - (δ : ℝ) * (N 1 : ℝ) + (N 2 : ℝ) :=
      ⟨by exact_mod_cast hM12.1, by exact_mod_cast hM12.2⟩
    have hS2F : (0 : ℝ) ≤ (N 1 : ℝ) ^ 2 - (N 2 : ℝ) := by
      have := segreCoeff_two 2 (le_refl 2) N hN0
      exact_mod_cast (by linarith : (0 : ℤ) ≤ N 1 ^ 2 - N 2)
    have hS2G : (0 : ℝ) ≤ (M 1 : ℝ) ^ 2 - (M 2 : ℝ) := by
      have := segreCoeff_two 2 (le_refl 2) M hM0
      exact_mod_cast (by linarith : (0 : ℤ) ≤ M 1 ^ 2 - M 2)
    have hN1_nn : (0 : ℝ) ≤ (N 1 : ℝ) := by exact_mod_cast hN_nn 1 (by omega)
    have hM1_nn : (0 : ℝ) ≤ (M 1 : ℝ) := by exact_mod_cast hM_nn 1 (by omega)
    have hle : r ≤ (δ : ℝ) ^ 2 := by
      by_cases hc : 2 * c ≤ (δ : ℝ)
      · nlinarith [hS2F, hN1, hN2, hN1_nn]
      · nlinarith [hS2G, hMrel.1, hMrel.2, hN1, hN2, hM1_nn]
    nlinarith [norm_nonneg z₀, Nat.cast_nonneg (α := ℝ) δ]

/-- **Theorem 2.3(c) (`thm:finite-m-pringsheim`, exact low-rank confinement, `t₁ = 3`):**
For any `δ : ℕ` with `1 ≤ δ`, integer Chern sequences `N, M : ℕ → ℤ` with `N 0 = 1`, `M 0 = 1`,
`DualChernRel 3 δ N M`, `0 ≤ N r, M r` for `r ≤ 3`, and `0 ≤ segreCoeff 3 N 2`,
`0 ≤ segreCoeff 3 M 2`, every complex root `z₀ : ℂ` of `revChernPoly 3 N` satisfies
`‖z₀‖ ≤ √3 * δ < 2 * δ`. -/
theorem low_rank_exact_confinement_t3 (δ : ℕ) (hδ : 1 ≤ δ) (N M : ℕ → ℤ)
    (hN0 : N 0 = 1) (hM0 : M 0 = 1) (hdual : DualChernRel 3 δ N M)
    (hN_nn : ∀ r ≤ 3, 0 ≤ N r) (hM_nn : ∀ r ≤ 3, 0 ≤ M r)
    (hSF2 : 0 ≤ segreCoeff 3 N 2) (hSG2 : 0 ≤ segreCoeff 3 M 2)
    {z₀ : ℂ} (hroot : Polynomial.eval z₀ ((revChernPoly 3 N).map (Int.castRingHom ℂ)) = 0) :
    ‖z₀‖ ≤ Real.sqrt 3 * (δ : ℝ) ∧ Real.sqrt 3 * (δ : ℝ) < 2 * (δ : ℝ) := by
  have hδpos : (0 : ℝ) < (δ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlt2 : Real.sqrt 3 * (δ : ℝ) < 2 * (δ : ℝ) := by
    have hsq3 : Real.sqrt 3 < 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact mul_lt_mul_of_pos_right hsq3 hδpos
  refine ⟨?_, hlt2⟩
  by_cases him : z₀.im = 0
  · have hz : z₀ = (z₀.re : ℂ) := Complex.ext rfl (by simp [him])
    have hreal : Polynomial.eval z₀.re ((revChernPoly 3 N).map (Int.castRingHom ℝ)) = 0 := by
      have h1 : (((Polynomial.eval z₀.re ((revChernPoly 3 N).map (Int.castRingHom ℝ))) : ℝ) : ℂ) = 0 := by
        rw [hz] at hroot
        rw [← hroot]
        unfold revChernPoly; simp [Finset.sum_range_succ]
      exact Complex.ofReal_eq_zero.mp h1
    have hIcc := real_root_mem_Icc 3 δ N M hN0 hM0 hdual hN_nn hM_nn hreal
    rw [hz, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hIcc.1]
    have h1 : (1 : ℝ) ≤ Real.sqrt 3 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    nlinarith [hIcc.2]
  · have hpoly : z₀ ^ 3 - (N 1 : ℂ) * z₀ ^ 2 + (N 2 : ℂ) * z₀ - (N 3 : ℂ) = 0 := by
      unfold revChernPoly at hroot
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hN0,
        Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Int.coe_castRingHom] at hroot
      push_cast at hroot
      linear_combination hroot
    set c : ℝ := z₀.re
    set s : ℝ := z₀.im
    set r : ℝ := ‖z₀‖ ^ 2
    set x : ℝ := (N 1 : ℝ) - 2 * c
    have hr : r = c ^ 2 + s ^ 2 := by
      dsimp [r, c, s]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have him_eq := congrArg Complex.im hpoly
    have hre_eq := congrArg Complex.re hpoly
    simp only [Complex.zero_im, Complex.zero_re, Complex.add_im, Complex.add_re, Complex.sub_im,
      Complex.sub_re, Complex.mul_im, Complex.mul_re, pow_succ, pow_one, pow_zero,
      Complex.intCast_re, Complex.intCast_im, zero_mul, mul_zero, sub_zero, add_zero, one_mul] at him_eq hre_eq
    have hc_eq : z₀.re = c := rfl
    have hs_eq : z₀.im = s := rfl
    rw [hc_eq, hs_eq] at him_eq hre_eq
    have hN1_eq : (N 1 : ℝ) = x + 2 * c := by dsimp [x]; ring
    have hN2 : (N 2 : ℝ) = r + 2 * x * c := by
      have : s * ((N 2 : ℝ) - (r + 2 * x * c)) = 0 := by
        linear_combination him_eq + 2 * c * s * hN1_eq - s * hr
      rcases mul_eq_zero.mp this with hs0 | h
      · exact absurd hs0 him
      · linarith
    have hN3 : (N 3 : ℝ) = x * r := by
      linear_combination -hre_eq - (c ^ 2 - s ^ 2) * hN1_eq + c * hN2 + (c - x) * hr
    have hx_root : Polynomial.eval x ((revChernPoly 3 N).map (Int.castRingHom ℝ)) = 0 := by
      unfold revChernPoly
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hN0,
        Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Int.coe_castRingHom]
      push_cast
      linear_combination -x ^ 2 * hN1_eq + x * hN2 - hN3
    have hxIcc := real_root_mem_Icc 3 δ N M hN0 hM0 hdual hN_nn hM_nn hx_root
    have hM12 : M 1 = 3 * (δ : ℤ) - N 1 ∧ M 2 = 3 * (δ : ℤ) ^ 2 - 2 * (δ : ℤ) * N 1 + N 2 := by
      have hshift := revChernPoly_eq_dual_shift 3 δ N M hdual
      have hev0 := congrArg (Polynomial.eval (δ : ℤ)) hshift
      have hev1 := congrArg (Polynomial.eval ((δ : ℤ) + 1)) hshift
      have hev2 := congrArg (Polynomial.eval ((δ : ℤ) - 1)) hshift
      unfold revChernPoly at hev0 hev1 hev2
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hN0, hM0,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_sub] at hev0 hev1 hev2
      ring_nf at hev0 hev1 hev2
      constructor <;> linarith
    have hM1 : (M 1 : ℝ) = 3 * (δ : ℝ) - (x + 2 * c) := by
      have : (M 1 : ℝ) = 3 * (δ : ℝ) - (N 1 : ℝ) := by exact_mod_cast hM12.1
      dsimp [x] at *; linarith
    have hM2 : (M 2 : ℝ) = 3 * (δ : ℝ) ^ 2 - 2 * (δ : ℝ) * (x + 2 * c) + (r + 2 * x * c) := by
      have : (M 2 : ℝ) = 3 * (δ : ℝ) ^ 2 - 2 * (δ : ℝ) * (N 1 : ℝ) + (N 2 : ℝ) := by exact_mod_cast hM12.2
      dsimp [x] at *; linarith [hN2]
    have hS2F : (0 : ℝ) ≤ (x + 2 * c) ^ 2 - (r + 2 * x * c) := by
      have := segreCoeff_two 3 (by omega) N hN0
      have h1 : (0 : ℝ) ≤ (N 1 : ℝ) ^ 2 - (N 2 : ℝ) := by exact_mod_cast (by linarith : (0 : ℤ) ≤ N 1 ^ 2 - N 2)
      dsimp [x] at *; nlinarith [h1, hN2]
    have hS2G : (0 : ℝ) ≤ (M 1 : ℝ) ^ 2 - (M 2 : ℝ) := by
      have := segreCoeff_two 3 (by omega) M hM0
      exact_mod_cast (by linarith : (0 : ℤ) ≤ M 1 ^ 2 - M 2)
    have hN1_nn : (0 : ℝ) ≤ x + 2 * c := by
      have : (0 : ℝ) ≤ (N 1 : ℝ) := by exact_mod_cast hN_nn 1 (by omega)
      dsimp [x] at *; linarith
    have hM1_nn : (0 : ℝ) ≤ 3 * (δ : ℝ) - x - 2 * c := by
      have : (0 : ℝ) ≤ (M 1 : ℝ) := by exact_mod_cast hM_nn 1 (by omega)
      linarith [hM1]
    have hr_le : r ≤ 3 * (δ : ℝ) ^ 2 := by
      by_cases hc : 2 * c ≤ (δ : ℝ)
      · nlinarith [hS2F, hN1_nn, hxIcc.1, hxIcc.2]
      · nlinarith [hS2G, hM1, hM2, hM1_nn, hxIcc.1, hxIcc.2]
    have hsq3 : (Real.sqrt 3 * (δ : ℝ)) ^ 2 = 3 * (δ : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
    have hnonneg : 0 ≤ Real.sqrt 3 * (δ : ℝ) := by positivity
    have hr_eq : ‖z₀‖ ^ 2 = r := rfl
    nlinarith [norm_nonneg z₀, hr_le, hr_eq, hsq3, hnonneg]

/-! ### Part (d): Universal `B`-independent odd-degree thresholds -/

/-- Relationship `P_rec(u) = (-1)^{t₁} P_F(-u - 1)` over `ℂ`. -/
theorem recChernPoly_eval_eq (t₁ : ℕ) (N : ℕ → ℤ) (u : ℂ) :
    Polynomial.eval u ((recChernPoly t₁ N).map (Int.castRingHom ℂ)) =
      (-1 : ℂ) ^ t₁ * Polynomial.eval (-u - 1) ((revChernPoly t₁ N).map (Int.castRingHom ℂ)) := by
  unfold recChernPoly revChernPoly
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_add, Polynomial.map_one, Polynomial.map_X, poly_eval_sum,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_X, Finset.mul_sum, Int.coe_castRingHom]
  apply Finset.sum_congr rfl
  intro r hr
  have hrt : r ≤ t₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      show (-u - 1) ^ (t₁ - r) = (-1 : ℂ) ^ (t₁ - r) * (u + 1) ^ (t₁ - r) by
        rw [← mul_pow]; congr 1; ring]
  have hsign : (-1 : ℂ) ^ t₁ * (-1 : ℂ) ^ r * (-1 : ℂ) ^ (t₁ - r) = 1 := by
    rw [← pow_add, ← pow_add, show t₁ + r + (t₁ - r) = 2 * t₁ by omega, pow_mul]
    norm_num
  calc
    (N r : ℂ) * (u + 1) ^ (t₁ - r)
      = ((-1 : ℂ) ^ t₁ * (-1 : ℂ) ^ r * (-1 : ℂ) ^ (t₁ - r)) * ((N r : ℂ) * (u + 1) ^ (t₁ - r)) := by
        rw [hsign, one_mul]
    _ = (-1 : ℂ) ^ t₁ * ((-1 : ℂ) ^ r * (N r : ℂ) * ((-1 : ℂ) ^ (t₁ - r) * (u + 1) ^ (t₁ - r))) := by
        ring

/-- Monotonicity of `R_abs` on `[1, ∞)` (helper for `m ≥ α₀ * t₁`). -/
private lemma R_abs_antitone_from {α₀ α : ℝ} (hα0 : 1 ≤ α₀) (hle : α₀ ≤ α) :
    R_abs α ≤ R_abs α₀ := by
  -- Use `log(R_abs)` derivative on `(1, 2)` and `(2, ∞)`!
  -- On `[1, 2]`: `log(R_abs t) = (1 + 2/t) log(t+2) - log(4)/t - log t`, derivative is
  -- `(-2 log(t+2) + log 4) / t^2 < 0` since `t + 2 ≥ 3 > 2` so `2 log(t+2) > log 4`!
  -- On `[2, ∞)`: `log(R_abs t) = (log 4 + t log t - (t - 1) log(t - 1)) / t`, derivative is
  -- `(-log 4 - log(t - 1)) / t^2 < 0` since `t - 1 ≥ 1` so `log(t - 1) ≥ 0` and `log 4 > 0`!
  -- Continuous at `t = 2` since both branches give `4` (`log 4`)!
  let g₁ : ℝ → ℝ := fun t => (1 + 2 / t) * Real.log (t + 2) - Real.log 4 / t - Real.log t
  let g₂ : ℝ → ℝ := fun t => Real.log 4 / t + Real.log t - (1 - 1 / t) * Real.log (t - 1)
  have hg1_eq : ∀ t : ℝ, 1 ≤ t → t ≤ 2 → Real.log (R_abs t) = g₁ t := by
    intro t ht1 ht2
    unfold R_abs
    rw [if_pos ht2, Real.log_rpow (by positivity),
        Real.log_div (by positivity) (by positivity),
        Real.log_mul (by norm_num) (ne_of_gt (Real.rpow_pos_of_pos (by linarith) _)),
        Real.log_rpow (by linarith), Real.log_rpow (by linarith)]
    dsimp [g₁]; field_simp [ne_of_gt (by linarith : (0 : ℝ) < t)]; ring
  have hg2_eq : ∀ t : ℝ, 2 < t → Real.log (R_abs t) = g₂ t := by
    intro t ht2
    have ht0 : 0 < t := by linarith
    have htm1 : 0 < t - 1 := by linarith
    unfold R_abs
    rw [if_neg (not_le.mpr ht2), Real.log_rpow (by positivity),
        Real.log_div (by positivity) (ne_of_gt (Real.rpow_pos_of_pos htm1 _)),
        Real.log_mul (by norm_num) (ne_of_gt (Real.rpow_pos_of_pos ht0 _)),
        Real.log_rpow ht0, Real.log_rpow htm1]
    dsimp [g₂]; field_simp [ne_of_gt ht0]
  have hg2_at2 : g₂ 2 = g₁ 2 := by
    dsimp [g₁, g₂]
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.log_one, show (2 : ℝ) + 2 = 4 by norm_num, h4]
    ring
  have hg1_anti : ∀ a b : ℝ, 1 ≤ a → a ≤ b → b ≤ 2 → g₁ b ≤ g₁ a := by
    intro a b ha hab hb
    by_cases heq : a = b
    · rw [heq]
    · have hlt : a < b := lt_of_le_of_ne hab heq
      have hderiv : ∀ t ∈ Set.Icc a b,
          HasDerivAt g₁ ((-2 * Real.log (t + 2) + Real.log 4) / t ^ 2) t := by
        intro t ⟨hta, htb⟩
        have ht0 : 0 < t := by linarith
        have ht2 : 0 < t + 2 := by linarith
        have hd1 : HasDerivAt (fun s => 1 + 2 / s) (-2 / t ^ 2) t := by
          have := (hasDerivAt_inv (ne_of_gt ht0)).const_mul 2
          simpa [div_eq_mul_inv, neg_div] using this.const_add 1
        have hd2 : HasDerivAt (fun s => Real.log (s + 2)) (1 / (t + 2)) t := by
          simpa using ((hasDerivAt_id t).add_const 2).log (ne_of_gt ht2)
        have hd3 : HasDerivAt (fun s => Real.log 4 / s) (-Real.log 4 / t ^ 2) t := by
          simpa [div_eq_mul_inv, neg_div] using (hasDerivAt_inv (ne_of_gt ht0)).const_mul (Real.log 4)
        have hd4 : HasDerivAt Real.log (1 / t) t := by
          simpa [one_div] using Real.hasDerivAt_log (ne_of_gt ht0)
        convert ((hd1.mul hd2).sub hd3).sub hd4 using 1
        field_simp [ne_of_gt ht0, ne_of_gt ht2]; ring
      obtain ⟨c, ⟨hc1, hc2⟩, hmv⟩ := exists_hasDerivAt_eq_slope g₁ _ hlt
        (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
        (fun t ht => hderiv t ⟨le_of_lt ht.1, le_of_lt ht.2⟩)
      have hneg : (-2 * Real.log (c + 2) + Real.log 4) / c ^ 2 ≤ 0 := by
        apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg c)
        have h4 : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
        have hlt2 : Real.log 2 ≤ Real.log (c + 2) := Real.log_le_log two_pos (by linarith)
        linarith
      have : (g₁ b - g₁ a) / (b - a) ≤ 0 := by rw [← hmv]; exact hneg
      have := (div_nonpos_iff.mp this).resolve_left (by intro h; linarith)
      linarith
  have hg2_anti : ∀ a b : ℝ, 2 ≤ a → a ≤ b → g₂ b ≤ g₂ a := by
    intro a b ha hab
    by_cases heq : a = b
    · rw [heq]
    · have hlt : a < b := lt_of_le_of_ne hab heq
      have hderiv : ∀ t ∈ Set.Icc a b,
          HasDerivAt g₂ (-(Real.log 4 + Real.log (t - 1)) / t ^ 2) t := by
        intro t ⟨hta, _⟩
        have ht0 : 0 < t := by linarith
        have htm1 : 0 < t - 1 := by linarith
        have hd1 : HasDerivAt (fun s => Real.log 4 / s) (-Real.log 4 / t ^ 2) t := by
          simpa [div_eq_mul_inv, neg_div] using (hasDerivAt_inv (ne_of_gt ht0)).const_mul (Real.log 4)
        have hd2 : HasDerivAt Real.log (1 / t) t := by
          simpa [one_div] using Real.hasDerivAt_log (ne_of_gt ht0)
        have hd3 : HasDerivAt (fun s => 1 - 1 / s) (1 / t ^ 2) t := by
          simpa [one_div, sub_neg_eq_add] using (hasDerivAt_inv (ne_of_gt ht0)).const_sub 1
        have hd4 : HasDerivAt (fun s => Real.log (s - 1)) (1 / (t - 1)) t := by
          simpa using ((hasDerivAt_id t).sub_const 1).log (ne_of_gt htm1)
        convert (hd1.add hd2).sub (hd3.mul hd4) using 1
        field_simp [ne_of_gt ht0, ne_of_gt htm1]; ring
      obtain ⟨c, ⟨hc1, _⟩, hmv⟩ := exists_hasDerivAt_eq_slope g₂ _ hlt
        (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
        (fun t ht => hderiv t ⟨le_of_lt ht.1, le_of_lt ht.2⟩)
      have hneg : -(Real.log 4 + Real.log (c - 1)) / c ^ 2 ≤ 0 := by
        apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg c)
        have h1 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
        have h2 : 0 ≤ Real.log (c - 1) := Real.log_nonneg (by linarith)
        linarith
      have : (g₂ b - g₂ a) / (b - a) ≤ 0 := by rw [← hmv]; exact hneg
      have := (div_nonpos_iff.mp this).resolve_left (by intro h; linarith)
      linarith
  have hpos : ∀ t : ℝ, 1 ≤ t → 0 < R_abs t := by
    intro t ht
    unfold R_abs
    split_ifs with h
    · positivity
    · push_neg at h
      have : 0 < t - 1 := by linarith
      positivity
  rw [← Real.log_le_log_iff (hpos α (le_trans hα0 hle)) (hpos α₀ hα0)]
  by_cases h1 : α ≤ 2
  · rw [hg1_eq α (le_trans hα0 hle) h1, hg1_eq α₀ hα0 (le_trans hle h1)]
    exact hg1_anti α₀ α hα0 hle h1
  · push_neg at h1
    rw [hg2_eq α h1]
    by_cases h2 : α₀ ≤ 2
    · rw [hg1_eq α₀ hα0 h2]
      exact le_trans (hg2_anti 2 α (le_refl 2) (le_of_lt h1))
        (by rw [hg2_at2]; exact hg1_anti α₀ 2 hα0 h2 (le_refl 2))
    · push_neg at h2
      rw [hg2_eq α₀ h2]
      exact hg2_anti α₀ α (le_of_lt h2) hle

/-- Monotonicity of `R_sharp` on `(0, ∞)` (helper for `m ≥ α₀ * t₁`). -/
private lemma R_sharp_antitone_from {α₀ α : ℝ} (hα0 : 0 < α₀) (hle : α₀ ≤ α) :
    R_sharp α ≤ R_sharp α₀ := by
  have hα : 0 < α := lt_of_lt_of_le hα0 hle
  have hy0 := y_star_bounds hα0
  have h1 := R_sharp_le_of_y hα hy0.1 hy0.2
  refine le_trans h1 ?_
  unfold R_sharp
  -- Compare `((1 + y₀) / ((1 - y₀) * y₀^α))^(1/α) = ((1 + y₀)/(1 - y₀))^(1/α) * y₀⁻¹`
  have hrew : ∀ β : ℝ, 0 < β →
      ((1 + y_star α₀) / ((1 - y_star α₀) * y_star α₀ ^ β)) ^ (1 / β) =
        ((1 + y_star α₀) / (1 - y_star α₀)) ^ (1 / β) * (y_star α₀)⁻¹ := by
    intro β hβ
    have hy0_pos : 0 < y_star α₀ := hy0.1
    have h1my : 0 < 1 - y_star α₀ := by linarith [hy0.2]
    have h1py : 0 < 1 + y_star α₀ := by linarith [hy0.1]
    have hy0_pow : 0 < y_star α₀ ^ β := Real.rpow_pos_of_pos hy0_pos β
    rw [Real.div_rpow (le_of_lt h1py) (by positivity),
        Real.div_rpow (le_of_lt h1py) (le_of_lt h1my),
        Real.mul_rpow (le_of_lt h1my) (le_of_lt hy0_pow),
        ← Real.rpow_mul (le_of_lt hy0_pos), mul_one_div_cancel (ne_of_gt hβ), Real.rpow_one]
    field_simp [ne_of_gt hy0_pos, ne_of_gt (Real.rpow_pos_of_pos h1my (1 / β))]
  rw [hrew α hα, hrew α₀ hα0]
  apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (le_of_lt hy0.1))
  have hgt1 : 1 ≤ (1 + y_star α₀) / (1 - y_star α₀) := by
    rw [one_le_div (by linarith [hy0.2])]; linarith [hy0.1]
  exact Real.rpow_le_rpow_of_exponent_le hgt1 (one_div_le_one_div_of_le hα0 hle)

/-- **Theorem 2.3(d) (`thm:finite-m-pringsheim`, core odd-degree extraction):**
For any odd prime `p ≥ 3`, `d₀ ≥ 1`, `n = 2 d₀ - 1`, and `R ≥ 1`: if `u₀ = -1 - z₀` satisfies
`p * d₀ ≤ ‖u₀‖` and `‖z₀‖ < R * (p - 1)`, then `d₀ < R`, hence `d₀ ≤ ⌈R⌉₊ - 1` and
`n ≤ 2 * ⌈R⌉₊ - 3`. -/
theorem odd_degree_bound_of_radius (p d₀ : ℕ) (hp : 3 ≤ p) (hd₀ : 1 ≤ d₀)
    {R : ℝ} (hR : 1 ≤ R) {z₀ u₀ : ℂ} (hu : u₀ = -1 - z₀)
    (hlow : (p * d₀ : ℝ) ≤ ‖u₀‖) (hhigh : ‖z₀‖ < R * ((p - 1 : ℕ) : ℝ)) :
    (d₀ : ℝ) < R ∧ d₀ ≤ Nat.ceil R - 1 ∧ 2 * d₀ - 1 ≤ 2 * Nat.ceil R - 3 := by
  have hp_sub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have htri : ‖u₀‖ ≤ 1 + ‖z₀‖ := by
    rw [hu, show (-1 : ℂ) - z₀ = (-1 : ℂ) + (-z₀) by ring]
    calc
      ‖(-1 : ℂ) + (-z₀)‖ ≤ ‖(-1 : ℂ)‖ + ‖-z₀‖ := norm_add_le _ _
      _ = 1 + ‖z₀‖ := by simp
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpd_lt : (p : ℝ) * (d₀ : ℝ) < R * (p : ℝ) := by
    rw [hp_sub] at hhigh
    have : (p : ℝ) * (d₀ : ℝ) < 1 + R * ((p : ℝ) - 1) := by linarith
    nlinarith
  have hd_lt : (d₀ : ℝ) < R := by nlinarith
  have hd_le : d₀ ≤ Nat.ceil R - 1 := by
    have hlt_ceil : d₀ < Nat.ceil R := by
      by_contra h
      push_neg at h
      have h1 : R ≤ (Nat.ceil R : ℝ) := Nat.le_ceil R
      have h2 : (Nat.ceil R : ℝ) ≤ (d₀ : ℝ) := Nat.cast_le.mpr h
      linarith
    omega
  have hn_le : 2 * d₀ - 1 ≤ 2 * Nat.ceil R - 3 := by
    have hceil2 : 2 ≤ Nat.ceil R := by
      have : (1 : ℝ) < R := lt_of_le_of_lt (Nat.one_le_cast.mpr hd₀) hd_lt
      have : 1 < Nat.ceil R := Nat.lt_ceil.mpr (by simpa using this)
      omega
    omega
  exact ⟨hd_lt, hd_le, hn_le⟩

/-- **Theorem 2.3(d) (`thm:finite-m-pringsheim`, all concrete universal `B`-independent odd-degree thresholds):**
For any odd prime `p ≥ 3` (`δ = p - 1`), `d₀ ≥ 1`, `n = 2 d₀ - 1`, and a root `u₀` of `P_rec(u) = 0`
with `p * d₀ ≤ ‖u₀‖`, dual Segre positivity on `ℙ^m` yields every stated constant-degree bound:
- abstract (`DualChernRel`, `N_r, M_r, S_k ≥ 0`): `d₀ ≤ 6, n ≤ 11` (`m ≥ t₁`); `d₀ ≤ 3, n ≤ 5`
  (`m ≥ 2 t₁`); `d₀ ≤ 2, n ≤ 3` (`m ≥ 3 t₁`); `d₀ = 1, n = 1` (`m ≥ 6 t₁`);
- sharpened (`N_r ≤ C(t₁, r) (p - 1)^r`): `d₀ ≤ 5, n ≤ 9` (`m ≥ t₁`); `d₀ ≤ 3, n ≤ 5`
  (`m ≥ 2 t₁`); `d₀ ≤ 2, n ≤ 3` (`2 m ≥ 5 t₁`); `d₀ = 1, n = 1` (`m ≥ 5 t₁`);
- low rank (`t₁ ∈ {1, 2, 3}`, `m ≥ t₁`): `d₀ = 1, n = 1`. -/
theorem universal_odd_degree_thresholds (p t₁ m d₀ : ℕ)
    (hp : 3 ≤ p) (ht : 1 ≤ t₁) (hm : t₁ ≤ m) (hd₀ : 1 ≤ d₀)
    (N M : ℕ → ℤ) (hN0 : N 0 = 1) (hM0 : M 0 = 1) (hdual : DualChernRel t₁ (p - 1) N M)
    (hN_nn : ∀ r ≤ t₁, 0 ≤ N r) (hM_nn : ∀ r ≤ t₁, 0 ≤ M r)
    (hSF_nn : ∀ k ≤ m, 0 ≤ segreCoeff t₁ N k) (hSG_nn : ∀ k ≤ m, 0 ≤ segreCoeff t₁ M k)
    {u₀ : ℂ} (hroot : Polynomial.eval u₀ ((recChernPoly t₁ N).map (Int.castRingHom ℂ)) = 0)
    (hlow : (p * d₀ : ℝ) ≤ ‖u₀‖) :
    -- Abstract thresholds
    (d₀ ≤ 6 ∧ 2 * d₀ - 1 ≤ 11) ∧
    (2 * t₁ ≤ m → d₀ ≤ 3 ∧ 2 * d₀ - 1 ≤ 5) ∧
    (3 * t₁ ≤ m → d₀ ≤ 2 ∧ 2 * d₀ - 1 ≤ 3) ∧
    (6 * t₁ ≤ m → d₀ = 1 ∧ 2 * d₀ - 1 = 1) ∧
    -- Sharpened thresholds under `N_r ≤ C(t₁, r) (p - 1)^r`
    ((∀ r ≤ t₁, N r ≤ (Nat.choose t₁ r : ℤ) * ((p - 1 : ℕ) : ℤ) ^ r) →
      (d₀ ≤ 5 ∧ 2 * d₀ - 1 ≤ 9) ∧
      (2 * t₁ ≤ m → d₀ ≤ 3 ∧ 2 * d₀ - 1 ≤ 5) ∧
      (5 * t₁ ≤ 2 * m → d₀ ≤ 2 ∧ 2 * d₀ - 1 ≤ 3) ∧
      (5 * t₁ ≤ m → d₀ = 1 ∧ 2 * d₀ - 1 = 1)) ∧
    -- Low-rank exact thresholds (`t₁ ∈ {1, 2, 3}`)
    (t₁ ≤ 3 → d₀ = 1 ∧ 2 * d₀ - 1 = 1) := by
  have hδ : 1 ≤ p - 1 := by omega
  have hδpos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have htpos : (0 : ℝ) < (t₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  set z₀ : ℂ := -u₀ - 1
  have hu : u₀ = -1 - z₀ := by dsimp [z₀]; ring
  have hz_root : Polynomial.eval z₀ ((revChernPoly t₁ N).map (Int.castRingHom ℂ)) = 0 := by
    have hrec := recChernPoly_eval_eq t₁ N u₀
    rw [hroot] at hrec
    have hne : (-1 : ℂ) ^ t₁ ≠ 0 := pow_ne_zero t₁ (by norm_num)
    exact (mul_eq_zero.mp hrec.symm).resolve_left hne
  have hvals_abs := R_abs_values_and_limit
  have hvals_sharp := R_sharp_values
  have habs := finite_m_pringsheim_abstract t₁ m (p - 1) ht hm hδ N M hN0 hM0 hdual
    hN_nn hM_nn hSF_nn hSG_nn hz_root
  have hlt_of_bound : ∀ (B : ℕ), 1 ≤ B → ‖z₀‖ < (B : ℝ) * ((p - 1 : ℕ) : ℝ) →
      d₀ ≤ B - 1 ∧ 2 * d₀ - 1 ≤ 2 * B - 3 := by
    intro B hB hlt
    have h := odd_degree_bound_of_radius p d₀ hp hd₀ (Nat.one_le_cast.mpr hB) hu hlow hlt
    have hceil : Nat.ceil (B : ℝ) = B := Nat.ceil_natCast B
    rw [hceil] at h
    exact ⟨h.2.1, h.2.2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `m ≥ t₁` abstract: `R_abs α ≤ R_abs 1 = 27/4 < 7`
    have hle : R_abs ((m : ℝ) / (t₁ : ℝ)) ≤ 7 := by
      have := R_abs_antitone_from (le_refl 1) ((one_le_div htpos).mpr (Nat.cast_le.mpr hm))
      linarith [hvals_abs.1]
    exact hlt_of_bound 7 (by omega) (lt_of_lt_of_le habs (mul_le_mul_of_nonneg_right hle (le_of_lt hδpos)))
  · -- `m ≥ 2 t₁` abstract: `R_abs α ≤ R_abs 2 = 4`
    intro hm2
    have hle : R_abs ((m : ℝ) / (t₁ : ℝ)) ≤ 4 := by
      have hα : (2 : ℝ) ≤ (m : ℝ) / (t₁ : ℝ) := (le_div_iff₀ htpos).mpr (by exact_mod_cast hm2)
      have := R_abs_antitone_from (by norm_num) hα
      linarith [hvals_abs.2.1]
    exact hlt_of_bound 4 (by omega) (lt_of_lt_of_le habs (mul_le_mul_of_nonneg_right hle (le_of_lt hδpos)))
  · -- `m ≥ 3 t₁` abstract: `R_abs α ≤ R_abs 3 = 3`
    intro hm3
    have hle : R_abs ((m : ℝ) / (t₁ : ℝ)) ≤ 3 := by
      have hα : (3 : ℝ) ≤ (m : ℝ) / (t₁ : ℝ) := (le_div_iff₀ htpos).mpr (by exact_mod_cast hm3)
      have := R_abs_antitone_from (by norm_num) hα
      linarith [hvals_abs.2.2.1]
    exact hlt_of_bound 3 (by omega) (lt_of_lt_of_le habs (mul_le_mul_of_nonneg_right hle (le_of_lt hδpos)))
  · -- `m ≥ 6 t₁` abstract: `R_abs α ≤ R_abs 6 < 2`
    intro hm6
    have hle : R_abs ((m : ℝ) / (t₁ : ℝ)) ≤ 2 := by
      have hα : (6 : ℝ) ≤ (m : ℝ) / (t₁ : ℝ) := (le_div_iff₀ htpos).mpr (by exact_mod_cast hm6)
      have := R_abs_antitone_from (by norm_num) hα
      linarith [hvals_abs.2.2.2.1]
    have h := hlt_of_bound 2 (by omega) (lt_of_lt_of_le habs (mul_le_mul_of_nonneg_right hle (le_of_lt hδpos)))
    omega
  · -- Sharpened regimes
    intro hN_binom
    have hsh := finite_m_pringsheim_sharp t₁ m (p - 1) ht hm hδ N M hN0 hM0 hdual
      hN_nn hM_nn hSF_nn hSG_nn hN_binom hz_root
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hle : R_sharp ((m : ℝ) / (t₁ : ℝ)) ≤ 6 := by
        have := R_sharp_antitone_from zero_lt_one ((one_le_div htpos).mpr (Nat.cast_le.mpr hm))
        linarith [hvals_sharp.2.1]
      exact hlt_of_bound 6 (by omega) (lt_of_lt_of_le hsh (mul_le_mul_of_nonneg_right hle (le_of_lt hδpos)))
    · intro hm2
      have hle : R_sharp ((m : ℝ) / (t₁ : ℝ)) ≤ 4 := by
        have hα : (2 : ℝ) ≤ (m : ℝ) / (t₁ : ℝ) := (le_div_iff₀ htpos).mpr (by exact_mod_cast hm2)
        have := R_sharp_antitone_from (by norm_num) hα
        linarith [hvals_sharp.2.2.1]
      exact hlt_of_bound 4 (by omega) (lt_of_lt_of_le hsh (mul_le_mul_of_nonneg_right hle (le_of_lt hδpos)))
    · intro hm52
      have hle : R_sharp ((m : ℝ) / (t₁ : ℝ)) ≤ 3 := by
        have hα : (5 / 2 : ℝ) ≤ (m : ℝ) / (t₁ : ℝ) := by
          rw [le_div_iff₀ htpos]
          have : (5 : ℝ) * (t₁ : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hm52
          linarith
        have := R_sharp_antitone_from (by norm_num) hα
        linarith [hvals_sharp.2.2.2.1]
      exact hlt_of_bound 3 (by omega) (lt_of_lt_of_le hsh (mul_le_mul_of_nonneg_right hle (le_of_lt hδpos)))
    · intro hm5
      have hle : R_sharp ((m : ℝ) / (t₁ : ℝ)) ≤ 2 := by
        have hα : (5 : ℝ) ≤ (m : ℝ) / (t₁ : ℝ) := (le_div_iff₀ htpos).mpr (by exact_mod_cast hm5)
        have := R_sharp_antitone_from (by norm_num) hα
        linarith [hvals_sharp.2.2.2.2.2]
      have h := hlt_of_bound 2 (by omega) (lt_of_lt_of_le hsh (mul_le_mul_of_nonneg_right hle (le_of_lt hδpos)))
      omega
  · -- Low rank `t₁ ∈ {1, 2, 3}`
    intro ht3
    have hlt2 : ‖z₀‖ < 2 * ((p - 1 : ℕ) : ℝ) := by
      interval_cases t₁
      · have h1 := low_rank_exact_confinement_t1 (p - 1) N M hN0 hM0 hdual hN_nn hM_nn hz_root
        linarith
      · have h2 := low_rank_exact_confinement_t2 (p - 1) N M hN0 hM0 hdual hN_nn hM_nn
          (hSF_nn 2 hm) (hSG_nn 2 hm) hz_root
        linarith
      · have h3 := low_rank_exact_confinement_t3 (p - 1) hδ N M hN0 hM0 hdual hN_nn hM_nn
          (hSF_nn 2 (by omega)) (hSG_nn 2 (by omega)) hz_root
        linarith
    have h := hlt_of_bound 2 (by omega) hlt2
    omega

end CarlssonSegre
