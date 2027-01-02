-- Copyright (C) Dave Goel 2026--now. All rights reserved. See LICENSE.
module

public import CarlssonSegre.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section
noncomputable section

namespace CarlssonSegre

/-! # Section 2: Dual-Bundle Segre Generating Duality and Lacunary Hook-Schur Multiplication

Proves Lemma 2.1(b)–(c) (`lem:segre-duality`) and Lemma 2.2 (`lem:lacunary`).
-/

theorem poly_eval_sum {R : Type*} [CommSemiring R] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial R) (x : R) :
    Polynomial.eval x (∑ i ∈ s, f i) = ∑ i ∈ s, Polynomial.eval x (f i) :=
  map_sum (Polynomial.evalRingHom x) f s

theorem poly_coeff_sum {R : Type*} [Semiring R] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial R) (d : ℕ) :
    (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d :=
  map_sum (Polynomial.lcoeff R d) f s

private lemma constantCoeff_chernSeriesNeg (t₁ : ℕ) (c : ℕ → ℤ) :
    PowerSeries.constantCoeff (chernSeriesNeg t₁ c) = c 0 := by
  unfold chernSeriesNeg
  rw [map_sum]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro r _ hr
    simp [PowerSeries.constantCoeff_X, hr]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos t₁)) h

theorem chernSeriesNeg_mul_segreSeries (t₁ : ℕ) (c : ℕ → ℤ) (hc0 : c 0 = 1) :
    chernSeriesNeg t₁ c * segreSeries t₁ c = 1 := by
  unfold segreSeries
  exact PowerSeries.mul_invOfUnit (chernSeriesNeg t₁ c) 1 (by
    rw [constantCoeff_chernSeriesNeg, hc0]; rfl)

theorem segreSeries_mul_chernSeriesNeg (t₁ : ℕ) (c : ℕ → ℤ) (hc0 : c 0 = 1) :
    segreSeries t₁ c * chernSeriesNeg t₁ c = 1 := by
  rw [mul_comm]
  exact chernSeriesNeg_mul_segreSeries t₁ c hc0

theorem segreCoeff_zero (t₁ : ℕ) (c : ℕ → ℤ) (hc0 : c 0 = 1) :
    segreCoeff t₁ c 0 = 1 := by
  unfold segreCoeff segreSeries
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_invOfUnit]
  rfl

private lemma constantCoeff_one_sub_delta (δ : ℕ) :
    PowerSeries.constantCoeff (1 - PowerSeries.C (δ : ℤ) * PowerSeries.X) = 1 := by
  simp

theorem one_sub_delta_mul_inv (δ : ℕ) :
    (1 - PowerSeries.C (δ : ℤ) * PowerSeries.X) * invOneSubDelta δ = 1 := by
  unfold invOneSubDelta
  exact PowerSeries.mul_invOfUnit _ 1 (by rw [constantCoeff_one_sub_delta]; rfl)

theorem inv_mul_one_sub_delta (δ : ℕ) :
    invOneSubDelta δ * (1 - PowerSeries.C (δ : ℤ) * PowerSeries.X) = 1 := by
  rw [mul_comm]
  exact one_sub_delta_mul_inv δ

theorem coeff_invOneSubDelta (δ k : ℕ) :
    PowerSeries.coeff k (invOneSubDelta δ) = (δ : ℤ) ^ k := by
  induction k with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    unfold invOneSubDelta
    rw [PowerSeries.constantCoeff_invOfUnit]
    simp
  | succ k ih =>
    have h := congrArg (PowerSeries.coeff (k + 1)) (one_sub_delta_mul_inv δ)
    rw [PowerSeries.coeff_one] at h
    simp only [Nat.succ_ne_zero, ↓reduceIte] at h
    rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul] at h
    rw [sub_eq_zero.mp h, ih, pow_succ']

private lemma choose_hockey_stick (n k : ℕ) (hn : 1 ≤ n) :
    ∑ j ∈ Finset.range (k + 1), Nat.choose (n + j - 1) j = Nat.choose (n + k) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : n + (k + 1) - 1 = n + k := by omega
    rw [h1]
    have h2 : n + (k + 1) = (n + k) + 1 := by omega
    rw [h2, Nat.choose_succ_succ]

theorem coeff_invOneSubDelta_pow (δ n k : ℕ) (hn : 1 ≤ n) :
    PowerSeries.coeff k ((invOneSubDelta δ) ^ n) =
      (Nat.choose (n + k - 1) k : ℤ) * (δ : ℤ) ^ k := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      simp only [pow_one, Nat.reduceAdd, add_tsub_cancel_left, Nat.choose_self, Nat.cast_one,
        one_mul]
      exact coeff_invOneSubDelta δ k
    | succ n =>
      have hn1 : 1 ≤ n + 1 := Nat.succ_pos n
      rw [pow_succ, PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => PowerSeries.coeff i ((invOneSubDelta δ) ^ (n + 1)) *
              PowerSeries.coeff j (invOneSubDelta δ))]
      have hsum :
          ∑ j ∈ Finset.range (k + 1),
            PowerSeries.coeff j ((invOneSubDelta δ) ^ (n + 1)) *
              PowerSeries.coeff (k - j) (invOneSubDelta δ) =
          (∑ j ∈ Finset.range (k + 1), (Nat.choose ((n + 1) + j - 1) j : ℤ)) * (δ : ℤ) ^ k := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j hj
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [ih j hn1, coeff_invOneSubDelta, mul_assoc, ← pow_add, Nat.add_sub_cancel' hjk]
      rw [hsum, ← Nat.cast_sum, choose_hockey_stick (n + 1) k hn1,
          show n + 1 + 1 + k - 1 = n + 1 + k by omega]

theorem coeff_xDivOneSubDelta_pow_nonneg (δ r k : ℕ) :
    0 ≤ PowerSeries.coeff k ((xDivOneSubDelta δ) ^ r) := by
  cases r with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one]
    split_ifs <;> norm_num
  | succ r =>
    unfold xDivOneSubDelta
    rw [mul_pow, mul_comm (PowerSeries.X ^ (r + 1))]
    by_cases hk : r + 1 ≤ k
    · have hmul :
          PowerSeries.coeff k ((invOneSubDelta δ) ^ (r + 1) * PowerSeries.X ^ (r + 1)) =
            PowerSeries.coeff (k - (r + 1)) ((invOneSubDelta δ) ^ (r + 1)) := by
        rw [mul_comm, PowerSeries.coeff_X_pow_mul']
        simp [hk]
      rw [hmul, coeff_invOneSubDelta_pow δ (r + 1) (k - (r + 1)) (Nat.succ_pos r)]
      positivity
    · rw [mul_comm, PowerSeries.coeff_X_pow_mul']
      simp [hk]

theorem coeff_xDivOneSubDelta_pow_self (δ r : ℕ) :
    PowerSeries.coeff r ((xDivOneSubDelta δ) ^ r) = 1 := by
  cases r with
  | zero => simp
  | succ r =>
    unfold xDivOneSubDelta
    rw [mul_pow, PowerSeries.coeff_X_pow_mul']
    simp [coeff_invOneSubDelta_pow δ (r + 1) 0 (Nat.succ_pos r)]

private lemma hasSubst_xDivOneSubDelta (δ : ℕ) :
    PowerSeries.HasSubst (xDivOneSubDelta δ) := by
  apply PowerSeries.HasSubst.of_constantCoeff_zero'
  unfold xDivOneSubDelta
  simp

private lemma subst_C_eq (a : PowerSeries ℤ) (ha : PowerSeries.HasSubst a) (c : ℤ) :
    PowerSeries.subst a (PowerSeries.C c) = PowerSeries.C c := by
  have h := AlgHom.commutes (PowerSeries.substAlgHom ha) c
  rw [PowerSeries.coe_substAlgHom ha] at h
  exact h

private lemma subst_chernSeries_eq_sum (t₁ δ : ℕ) (M : ℕ → ℤ) :
    PowerSeries.subst (xDivOneSubDelta δ) (chernSeries t₁ M) =
      ∑ r ∈ Finset.range (t₁ + 1), PowerSeries.C (M r) * (xDivOneSubDelta δ) ^ r := by
  have hsub := hasSubst_xDivOneSubDelta δ
  unfold chernSeries
  rw [← PowerSeries.coe_substAlgHom hsub, map_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [map_mul, map_pow, PowerSeries.coe_substAlgHom hsub,
      subst_C_eq _ hsub, PowerSeries.subst_X hsub]

private lemma toPowerSeries_chernPolyNeg (t₁ : ℕ) (N : ℕ → ℤ) :
    (chernPolyNeg t₁ N : PowerSeries ℤ) = chernSeriesNeg t₁ N := by
  unfold chernPolyNeg chernSeriesNeg
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [map_mul, map_pow, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X]

private lemma chernSeriesNeg_eq_of_dualChernRel (t₁ δ : ℕ) (N M : ℕ → ℤ)
    (hdual : DualChernRel t₁ δ N M) :
    chernSeriesNeg t₁ N =
      (1 - PowerSeries.C (δ : ℤ) * PowerSeries.X) ^ t₁ *
        PowerSeries.subst (xDivOneSubDelta δ) (chernSeries t₁ M) := by
  rw [subst_chernSeries_eq_sum, Finset.mul_sum]
  rw [← toPowerSeries_chernPolyNeg, hdual, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
  apply Finset.sum_congr rfl
  intro r hr
  have hrt : r ≤ t₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [map_mul, map_mul, map_pow, map_pow, map_sub, map_one, map_mul,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_C,
      Polynomial.coe_X]
  unfold xDivOneSubDelta
  rw [mul_pow]
  have hsplit : (1 - PowerSeries.C (δ : ℤ) * PowerSeries.X) ^ t₁ =
      (1 - PowerSeries.C (δ : ℤ) * PowerSeries.X) ^ (t₁ - r) *
        (1 - PowerSeries.C (δ : ℤ) * PowerSeries.X) ^ r := by
    rw [← pow_add, Nat.sub_add_cancel hrt]
  have hcancel :
      (1 - PowerSeries.C (δ : ℤ) * PowerSeries.X) ^ r * (invOneSubDelta δ) ^ r = 1 := by
    rw [← mul_pow, one_sub_delta_mul_inv, one_pow]
  calc
    PowerSeries.C (M r) * PowerSeries.X ^ r *
        (1 - PowerSeries.C (δ : ℤ) * PowerSeries.X) ^ (t₁ - r)
      = PowerSeries.C (M r) * PowerSeries.X ^ r *
          (1 - PowerSeries.C (δ : ℤ) * PowerSeries.X) ^ (t₁ - r) * 1 := (mul_one _).symm
    _ = PowerSeries.C (M r) * PowerSeries.X ^ r *
          (1 - PowerSeries.C (δ : ℤ) * PowerSeries.X) ^ (t₁ - r) *
          ((1 - PowerSeries.C (δ : ℤ) * PowerSeries.X) ^ r * (invOneSubDelta δ) ^ r) := by
        rw [hcancel]
    _ = (1 - PowerSeries.C (δ : ℤ) * PowerSeries.X) ^ t₁ *
          (PowerSeries.C (M r) * (PowerSeries.X ^ r * (invOneSubDelta δ) ^ r)) := by
        rw [hsplit]; ring

/-- Symmetry of the dual Chern relation: `DualChernRel t₁ δ N M → DualChernRel t₁ δ M N`. -/
theorem dualChernRel_symm (t₁ δ : ℕ) (N M : ℕ → ℤ) (hdual : DualChernRel t₁ δ N M) :
    DualChernRel t₁ δ M N := by
  have hneg_sub : PowerSeries.HasSubst (-xDivOneSubDelta δ) := by
    apply PowerSeries.HasSubst.of_constantCoeff_zero'
    unfold xDivOneSubDelta
    simp
  have hsubst_one : PowerSeries.subst (-xDivOneSubDelta δ) (1 : PowerSeries ℤ) = 1 := by
    rw [← PowerSeries.coe_substAlgHom hneg_sub, map_one]
  have hone_sub :
      1 - PowerSeries.C (δ : ℤ) * (-xDivOneSubDelta δ) = invOneSubDelta δ := by
    apply mul_right_cancel₀ (b := 1 - PowerSeries.C (δ : ℤ) * PowerSeries.X)
    · intro h0
      have hc := congrArg PowerSeries.constantCoeff h0
      simp at hc
    · rw [inv_mul_one_sub_delta]
      unfold xDivOneSubDelta
      have h1 := one_sub_delta_mul_inv δ
      linear_combination PowerSeries.C (δ : ℤ) * PowerSeries.X * h1
  have hratio :
      (-xDivOneSubDelta δ) *
        PowerSeries.subst (-xDivOneSubDelta δ) (invOneSubDelta δ) = -PowerSeries.X := by
    have hmul := congrArg (PowerSeries.subst (-xDivOneSubDelta δ)) (one_sub_delta_mul_inv δ)
    rw [PowerSeries.subst_mul hneg_sub, hsubst_one,
        PowerSeries.subst_sub hneg_sub, hsubst_one,
        PowerSeries.subst_mul hneg_sub, subst_C_eq _ hneg_sub,
        PowerSeries.subst_X hneg_sub, hone_sub] at hmul
    have hinv_subst :
        PowerSeries.subst (-xDivOneSubDelta δ) (invOneSubDelta δ) =
          1 - PowerSeries.C (δ : ℤ) * PowerSeries.X := by
      have h2 := congrArg ((1 - PowerSeries.C (δ : ℤ) * PowerSeries.X) * ·) hmul
      rw [← mul_assoc, one_sub_delta_mul_inv, one_mul, mul_one] at h2
      exact h2
    rw [hinv_subst]
    unfold xDivOneSubDelta
    have h1 := inv_mul_one_sub_delta δ
    linear_combination -PowerSeries.X * h1
  have hseries := congrArg (PowerSeries.subst (-xDivOneSubDelta δ))
    (chernSeriesNeg_eq_of_dualChernRel t₁ δ N M hdual)
  rw [PowerSeries.subst_mul hneg_sub, PowerSeries.subst_pow hneg_sub,
      PowerSeries.subst_sub hneg_sub, hsubst_one,
      PowerSeries.subst_mul hneg_sub, subst_C_eq _ hneg_sub,
      PowerSeries.subst_X hneg_sub, hone_sub] at hseries
  have hlhs :
      PowerSeries.subst (-xDivOneSubDelta δ) (chernSeriesNeg t₁ N) =
        ∑ r ∈ Finset.range (t₁ + 1), PowerSeries.C (N r) * (xDivOneSubDelta δ) ^ r := by
    unfold chernSeriesNeg
    rw [← PowerSeries.coe_substAlgHom hneg_sub, map_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [map_mul, map_pow, PowerSeries.coe_substAlgHom hneg_sub,
        subst_C_eq _ hneg_sub, PowerSeries.subst_X hneg_sub, neg_pow (xDivOneSubDelta δ)]
    rw [show PowerSeries.C ((-1 : ℤ) ^ r * N r) = PowerSeries.C ((-1 : ℤ) ^ r) * PowerSeries.C (N r)
          from map_mul _ _ _]
    have hsign : PowerSeries.C ((-1 : ℤ) ^ r) * (-1 : PowerSeries ℤ) ^ r = 1 := by
      rw [map_pow, map_neg, map_one, ← mul_pow]
      simp
    calc
      PowerSeries.C ((-1 : ℤ) ^ r) * PowerSeries.C (N r) *
          ((-1 : PowerSeries ℤ) ^ r * (xDivOneSubDelta δ) ^ r)
        = (PowerSeries.C ((-1 : ℤ) ^ r) * (-1 : PowerSeries ℤ) ^ r) *
            (PowerSeries.C (N r) * (xDivOneSubDelta δ) ^ r) := by ring
      _ = PowerSeries.C (N r) * (xDivOneSubDelta δ) ^ r := by rw [hsign, one_mul]
  have hrhs :
      PowerSeries.subst (-xDivOneSubDelta δ)
        (PowerSeries.subst (xDivOneSubDelta δ) (chernSeries t₁ M)) =
        chernSeriesNeg t₁ M := by
    rw [subst_chernSeries_eq_sum]
    rw [← PowerSeries.coe_substAlgHom hneg_sub, map_sum]
    unfold chernSeriesNeg
    apply Finset.sum_congr rfl
    intro r _
    rw [map_mul, map_pow, PowerSeries.coe_substAlgHom hneg_sub,
        subst_C_eq _ hneg_sub]
    have hx : PowerSeries.subst (-xDivOneSubDelta δ) (xDivOneSubDelta δ) = -PowerSeries.X := by
      conv_lhs => arg 2; unfold xDivOneSubDelta
      rw [PowerSeries.subst_mul hneg_sub, PowerSeries.subst_X hneg_sub]
      exact hratio
    rw [hx, neg_pow, show PowerSeries.C ((-1 : ℤ) ^ r * M r) =
      PowerSeries.C ((-1 : ℤ) ^ r) * PowerSeries.C (M r) from map_mul _ _ _]
    have hneg1 : (-1 : PowerSeries ℤ) ^ r = PowerSeries.C ((-1 : ℤ) ^ r) := by
      rw [map_pow, map_neg, map_one]
    rw [hneg1]; ring
  rw [hlhs, hrhs] at hseries
  have hps :
      chernSeriesNeg t₁ M =
        ∑ r ∈ Finset.range (t₁ + 1),
          PowerSeries.C (N r) * PowerSeries.X ^ r *
            (1 - PowerSeries.C (δ : ℤ) * PowerSeries.X) ^ (t₁ - r) := by
    have hmul := congrArg ((1 - PowerSeries.C (δ : ℤ) * PowerSeries.X) ^ t₁ * ·) hseries
    rw [← mul_assoc, ← mul_pow, one_sub_delta_mul_inv, one_pow, one_mul] at hmul
    rw [← hmul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    have hrt : r ≤ t₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    unfold xDivOneSubDelta
    rw [mul_pow]
    have hsplit : (1 - PowerSeries.C (δ : ℤ) * PowerSeries.X) ^ t₁ =
        (1 - PowerSeries.C (δ : ℤ) * PowerSeries.X) ^ (t₁ - r) *
          (1 - PowerSeries.C (δ : ℤ) * PowerSeries.X) ^ r := by
      rw [← pow_add, Nat.sub_add_cancel hrt]
    have hcancel :
        (1 - PowerSeries.C (δ : ℤ) * PowerSeries.X) ^ r * (invOneSubDelta δ) ^ r = 1 := by
      rw [← mul_pow, one_sub_delta_mul_inv, one_pow]
    calc
      (1 - PowerSeries.C (δ : ℤ) * PowerSeries.X) ^ t₁ *
          (PowerSeries.C (N r) * (PowerSeries.X ^ r * (invOneSubDelta δ) ^ r))
        = PowerSeries.C (N r) * PowerSeries.X ^ r *
            (1 - PowerSeries.C (δ : ℤ) * PowerSeries.X) ^ (t₁ - r) *
            ((1 - PowerSeries.C (δ : ℤ) * PowerSeries.X) ^ r * (invOneSubDelta δ) ^ r) := by
          rw [hsplit]; ring
      _ = PowerSeries.C (N r) * PowerSeries.X ^ r *
            (1 - PowerSeries.C (δ : ℤ) * PowerSeries.X) ^ (t₁ - r) := by
          rw [hcancel, mul_one]
  unfold DualChernRel
  apply Polynomial.coe_injective (R := ℤ)
  rw [toPowerSeries_chernPolyNeg, hps, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [map_mul, map_mul, map_pow, map_pow, map_sub, map_one, map_mul,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_C,
      Polynomial.coe_X]

/-- Splitting-principle justification of `DualChernRel`: whenever `c_F(t) = ∏ (1 + α_i t)` and
`c_G(t) = ∏ (1 + (δ - α_i) t)` over `ℂ`, the integer Chern sequences `(N, M)` satisfy
`DualChernRel t₁ δ N M` and `DualChernRel t₁ δ M N`. -/
theorem dualChernRel_from_roots {t₁ δ : ℕ} (N M : ℕ → ℤ) (α : Fin t₁ → ℂ)
    (hN : (chernPoly t₁ N).map (Int.castRingHom ℂ) = chernPolyFromRoots α)
    (hM : (chernPoly t₁ M).map (Int.castRingHom ℂ) =
      chernPolyFromRoots (fun i => (δ : ℂ) - α i)) :
    DualChernRel t₁ δ N M ∧ DualChernRel t₁ δ M N := by
  have hrel : DualChernRel t₁ δ N M := by
    unfold DualChernRel
    apply Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
    have hL : (chernPolyNeg t₁ N).map (Int.castRingHom ℂ) =
        ∏ i : Fin t₁, (1 - Polynomial.C (α i) * Polynomial.X) := by
      have hcomp := congrArg (fun p => p.comp (-Polynomial.X)) hN
      have h1 : ((chernPoly t₁ N).map (Int.castRingHom ℂ)).comp (-Polynomial.X) =
          (chernPolyNeg t₁ N).map (Int.castRingHom ℂ) := by
        unfold chernPoly chernPolyNeg
        rw [Polynomial.map_sum, Polynomial.sum_comp, Polynomial.map_sum]
        apply Finset.sum_congr rfl
        intro r _
        rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
            Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
            Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
            show (-Polynomial.X : Polynomial ℂ) = Polynomial.C (-1) * Polynomial.X by simp,
            mul_pow, Int.coe_castRingHom, Int.cast_mul, Int.cast_pow,
            Int.cast_neg, Int.cast_one, map_mul, map_pow, map_neg, map_one]
        ring
      have h2 : (chernPolyFromRoots α).comp (-Polynomial.X) =
          ∏ i : Fin t₁, (1 - Polynomial.C (α i) * Polynomial.X) := by
        unfold chernPolyFromRoots
        rw [Polynomial.prod_comp]
        apply Finset.prod_congr rfl
        intro i _
        simp [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
          sub_eq_add_neg]
      rw [← h1, hcomp, h2]
    have hR : (∑ r ∈ Finset.range (t₁ + 1),
          Polynomial.C (M r) * Polynomial.X ^ r *
            (1 - Polynomial.C (δ : ℤ) * Polynomial.X) ^ (t₁ - r)).map (Int.castRingHom ℂ) =
        ∏ i : Fin t₁, (1 - Polynomial.C (α i) * Polynomial.X) := by
      apply Polynomial.funext
      intro z
      by_cases hz : (1 : ℂ) - (δ : ℂ) * z = 0
      · have hsum_eval :
            Polynomial.eval z
              ((∑ r ∈ Finset.range (t₁ + 1),
                Polynomial.C (M r) * Polynomial.X ^ r *
                  (1 - Polynomial.C (δ : ℤ) * Polynomial.X) ^ (t₁ - r)).map (Int.castRingHom ℂ)) =
              (M t₁ : ℂ) * z ^ t₁ := by
          rw [Polynomial.map_sum, poly_eval_sum, Finset.sum_eq_single t₁]
          · simp
          · intro r hr hrt
            have hpos : t₁ - r ≠ 0 := by
              have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
              omega
            simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
              Polynomial.map_sub, Polynomial.map_one, Int.coe_castRingHom, Int.cast_natCast,
              Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
              Polynomial.eval_sub, Polynomial.eval_one]
            rw [hz, zero_pow hpos, mul_zero]
          · intro h
            exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self t₁)) h
        rw [hsum_eval]
        have hMt : (M t₁ : ℂ) = ∏ i : Fin t₁, ((δ : ℂ) - α i) := by
          have hc := congrArg (fun p => p.coeff t₁) hM
          have hL_c : ((chernPoly t₁ M).map (Int.castRingHom ℂ)).coeff t₁ = (M t₁ : ℂ) := by
            unfold chernPoly
            rw [Polynomial.map_sum, poly_coeff_sum, Finset.sum_eq_single t₁]
            · simp
            · intro r _ hrt
              simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hrt.symm]
            · intro h
              exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self t₁)) h
          have hR_c : (chernPolyFromRoots (fun i => (δ : ℂ) - α i)).coeff t₁ =
              ∏ i : Fin t₁, ((δ : ℂ) - α i) := by
            unfold chernPolyFromRoots
            have hgen : ∀ (s : Finset (Fin t₁)) (β : Fin t₁ → ℂ),
                (∏ i ∈ s, (1 + Polynomial.C (β i) * Polynomial.X)).coeff s.card =
                  ∏ i ∈ s, β i ∧
                ∀ k, s.card < k →
                  (∏ i ∈ s, (1 + Polynomial.C (β i) * Polynomial.X)).coeff k = 0 := by
              intro s β
              induction s using Finset.induction_on with
              | empty =>
                refine ⟨by simp, fun k hk => ?_⟩
                simp only [Finset.card_empty] at hk
                simp [Polynomial.coeff_one, Nat.ne_of_gt hk]
              | @insert a s ha ih =>
                rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
                    Finset.prod_insert ha]
                constructor
                · rw [add_mul, one_mul, Polynomial.coeff_add,
                      ih.2 (s.card + 1) (Nat.lt_succ_self _), zero_add,
                      mul_assoc, Polynomial.coeff_C_mul,
                      show Polynomial.X * ∏ i ∈ s, (1 + Polynomial.C (β i) * Polynomial.X) =
                        (∏ i ∈ s, (1 + Polynomial.C (β i) * Polynomial.X)) * Polynomial.X
                        from mul_comm _ _,
                      Polynomial.coeff_mul_X, ih.1]
                · intro k hk
                  rw [add_mul, one_mul, Polynomial.coeff_add,
                      ih.2 k (lt_trans (Nat.lt_succ_self _) hk), zero_add,
                      mul_assoc, Polynomial.coeff_C_mul]
                  cases k with
                  | zero => omega
                  | succ k =>
                    rw [show Polynomial.X * ∏ i ∈ s, (1 + Polynomial.C (β i) * Polynomial.X) =
                          (∏ i ∈ s, (1 + Polynomial.C (β i) * Polynomial.X)) * Polynomial.X
                          from mul_comm _ _,
                        Polynomial.coeff_mul_X, ih.2 k (Nat.lt_of_succ_lt_succ hk), mul_zero]
            simpa using (hgen Finset.univ (fun i => (δ : ℂ) - α i)).1
          rw [← hL_c, hc, hR_c]
        have hzpow : z ^ t₁ = ∏ _ : Fin t₁, z := by simp
        rw [hMt, Polynomial.eval_prod, hzpow, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro i _
        simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X]
        linear_combination -hz
      · set w : ℂ := z / (1 - (δ : ℂ) * z)
        have hMeval := congrArg (Polynomial.eval w) hM
        have hMeval' :
            (∑ r ∈ Finset.range (t₁ + 1), (M r : ℂ) * w ^ r) =
              ∏ i : Fin t₁, (1 + ((δ : ℂ) - α i) * w) := by
          unfold chernPoly chernPolyFromRoots at hMeval
          rw [Polynomial.map_sum, poly_eval_sum, Polynomial.eval_prod] at hMeval
          simpa [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
            Polynomial.eval_add, Polynomial.eval_one] using hMeval
        have hmul := congrArg ((1 - (δ : ℂ) * z) ^ t₁ * ·) hMeval'
        have hL_eval :
            (1 - (δ : ℂ) * z) ^ t₁ * ∑ r ∈ Finset.range (t₁ + 1), (M r : ℂ) * w ^ r =
              Polynomial.eval z
                ((∑ r ∈ Finset.range (t₁ + 1),
                  Polynomial.C (M r) * Polynomial.X ^ r *
                    (1 - Polynomial.C (δ : ℤ) * Polynomial.X) ^ (t₁ - r)).map
                      (Int.castRingHom ℂ)) := by
          rw [Finset.mul_sum, Polynomial.map_sum, poly_eval_sum]
          apply Finset.sum_congr rfl
          intro r hr
          have hrt : r ≤ t₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
            Polynomial.map_sub, Polynomial.map_one, Int.coe_castRingHom, Int.cast_natCast,
            Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
            Polynomial.eval_sub, Polynomial.eval_one]
          have hsplit : (1 - (δ : ℂ) * z) ^ t₁ =
              (1 - (δ : ℂ) * z) ^ (t₁ - r) * (1 - (δ : ℂ) * z) ^ r := by
            rw [← pow_add, Nat.sub_add_cancel hrt]
          rw [hsplit]
          dsimp [w]
          rw [div_pow]
          have hpow_ne : (1 - (δ : ℂ) * z) ^ r ≠ 0 := pow_ne_zero r hz
          field_simp [hpow_ne]
        have hR_eval :
            (1 - (δ : ℂ) * z) ^ t₁ * ∏ i : Fin t₁, (1 + ((δ : ℂ) - α i) * w) =
              Polynomial.eval z (∏ i : Fin t₁, (1 - Polynomial.C (α i) * Polynomial.X)) := by
          have hpow_prod : (1 - (δ : ℂ) * z) ^ t₁ = ∏ _ : Fin t₁, (1 - (δ : ℂ) * z) := by simp
          rw [Polynomial.eval_prod, hpow_prod, ← Finset.prod_mul_distrib]
          apply Finset.prod_congr rfl
          intro i _
          simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_X]
          dsimp [w]
          field_simp [hz]
          ring
        rw [← hL_eval, hmul, hR_eval]
    rw [hL, hR]
  exact ⟨hrel, dualChernRel_symm t₁ δ N M hrel⟩

/-- **Lemma 2.1(b) (`lem:segre-duality`, exact rational Segre duality identity):**
For any dual Chern pair `(N, M)` with `N 0 = 1`, `M 0 = 1`, and `DualChernRel t₁ δ N M`,
in `ℤ[[x]]` we have
`(1 - δ x)^{-t₁} = c_G(x / (1 - δ x)) * c_F(-x)^{-1} = c_F(x / (1 - δ x)) * c_G(-x)^{-1}`. -/
theorem segre_duality_identity (t₁ δ : ℕ) (N M : ℕ → ℤ)
    (hN0 : N 0 = 1) (hM0 : M 0 = 1) (hdual : DualChernRel t₁ δ N M) :
    (invOneSubDelta δ) ^ t₁ =
      PowerSeries.subst (xDivOneSubDelta δ) (chernSeries t₁ M) * segreSeries t₁ N ∧
    (invOneSubDelta δ) ^ t₁ =
      PowerSeries.subst (xDivOneSubDelta δ) (chernSeries t₁ N) * segreSeries t₁ M := by
  have half : ∀ (A B : ℕ → ℤ), A 0 = 1 → DualChernRel t₁ δ A B →
      (invOneSubDelta δ) ^ t₁ =
        PowerSeries.subst (xDivOneSubDelta δ) (chernSeries t₁ B) * segreSeries t₁ A := by
    intro A B hA0 hAB
    have h1 := chernSeriesNeg_eq_of_dualChernRel t₁ δ A B hAB
    have h2 := congrArg (fun f => (invOneSubDelta δ) ^ t₁ * (f * segreSeries t₁ A)) h1
    rw [chernSeriesNeg_mul_segreSeries t₁ A hA0, mul_one] at h2
    rw [h2]
    have hcancel :
        (invOneSubDelta δ) ^ t₁ * (1 - PowerSeries.C (δ : ℤ) * PowerSeries.X) ^ t₁ = 1 := by
      rw [← mul_pow, inv_mul_one_sub_delta, one_pow]
    calc
      (invOneSubDelta δ) ^ t₁ *
          ((1 - PowerSeries.C (δ : ℤ) * PowerSeries.X) ^ t₁ *
            PowerSeries.subst (xDivOneSubDelta δ) (chernSeries t₁ B) * segreSeries t₁ A)
        = ((invOneSubDelta δ) ^ t₁ * (1 - PowerSeries.C (δ : ℤ) * PowerSeries.X) ^ t₁) *
            (PowerSeries.subst (xDivOneSubDelta δ) (chernSeries t₁ B) * segreSeries t₁ A) := by
          ring
      _ = PowerSeries.subst (xDivOneSubDelta δ) (chernSeries t₁ B) * segreSeries t₁ A := by
          rw [hcancel, one_mul]
  exact ⟨half N M hN0 hdual, half M N hM0 (dualChernRel_symm t₁ δ N M hdual)⟩

/-- **Lemma 2.1(c) (`lem:segre-duality`, universal Segre–Chern caps):**
Under `1 ≤ t₁ ≤ m`, `N 0 = M 0 = 1`, `DualChernRel t₁ δ N M`, and basepoint-free positivity
`N_r, M_r ≥ 0` (`0 ≤ r ≤ t₁`) and `S_k(F), S_k(G) ≥ 0` (`0 ≤ k ≤ m`), we have for all
`0 ≤ k ≤ m` and `0 ≤ r ≤ t₁`:
`0 ≤ S_k(F), S_k(G) ≤ C(t₁ + k - 1, k) * δ^k` and `0 ≤ N_r, M_r ≤ C(t₁ + r - 1, r) * δ^r`. -/
theorem segre_chern_universal_caps (t₁ m δ : ℕ) (ht : 1 ≤ t₁) (hm : t₁ ≤ m)
    (N M : ℕ → ℤ) (hN0 : N 0 = 1) (hM0 : M 0 = 1) (hdual : DualChernRel t₁ δ N M)
    (hN_nn : ∀ r ≤ t₁, 0 ≤ N r) (hM_nn : ∀ r ≤ t₁, 0 ≤ M r)
    (hSF_nn : ∀ k ≤ m, 0 ≤ segreCoeff t₁ N k) (hSG_nn : ∀ k ≤ m, 0 ≤ segreCoeff t₁ M k) :
    (∀ k ≤ m, 0 ≤ segreCoeff t₁ N k ∧
      segreCoeff t₁ N k ≤ (Nat.choose (t₁ + k - 1) k : ℤ) * (δ : ℤ) ^ k) ∧
    (∀ k ≤ m, 0 ≤ segreCoeff t₁ M k ∧
      segreCoeff t₁ M k ≤ (Nat.choose (t₁ + k - 1) k : ℤ) * (δ : ℤ) ^ k) ∧
    (∀ r ≤ t₁, 0 ≤ N r ∧
      N r ≤ (Nat.choose (t₁ + r - 1) r : ℤ) * (δ : ℤ) ^ r) ∧
    (∀ r ≤ t₁, 0 ≤ M r ∧
      M r ≤ (Nat.choose (t₁ + r - 1) r : ℤ) * (δ : ℤ) ^ r) := by
  have half_caps : ∀ (A B : ℕ → ℤ),
      A 0 = 1 → B 0 = 1 → DualChernRel t₁ δ A B →
      (∀ r ≤ t₁, 0 ≤ B r) → (∀ k ≤ m, 0 ≤ segreCoeff t₁ A k) →
      (∀ k ≤ m, segreCoeff t₁ A k ≤ (Nat.choose (t₁ + k - 1) k : ℤ) * (δ : ℤ) ^ k) ∧
      (∀ r ≤ t₁, B r ≤ (Nat.choose (t₁ + r - 1) r : ℤ) * (δ : ℤ) ^ r) := by
    intro A B hA0 hB0 hAB hB_nn hSA_nn
    have hid := (segre_duality_identity t₁ δ A B hA0 hB0 hAB).1
    rw [subst_chernSeries_eq_sum] at hid
    have hcoeff_eq : ∀ k ≤ m,
        (Nat.choose (t₁ + k - 1) k : ℤ) * (δ : ℤ) ^ k =
          ∑ r ∈ Finset.range (t₁ + 1),
            B r * ∑ p ∈ Finset.antidiagonal k,
              PowerSeries.coeff p.1 ((xDivOneSubDelta δ) ^ r) * segreCoeff t₁ A p.2 := by
      intro k _
      have hc := congrArg (PowerSeries.coeff k) hid
      rw [coeff_invOneSubDelta_pow δ t₁ k ht, Finset.sum_mul, map_sum] at hc
      rw [hc]
      apply Finset.sum_congr rfl
      intro r _
      rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul]
      rfl
    have hterm_nn : ∀ k ≤ m, ∀ r ∈ Finset.range (t₁ + 1),
        0 ≤ B r * ∑ p ∈ Finset.antidiagonal k,
          PowerSeries.coeff p.1 ((xDivOneSubDelta δ) ^ r) * segreCoeff t₁ A p.2 := by
      intro k hk r hr
      apply mul_nonneg (hB_nn r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)))
      apply Finset.sum_nonneg
      intro p hp
      have hp2 : p.2 ≤ k := by
        have := Finset.mem_antidiagonal.mp hp
        omega
      exact mul_nonneg (coeff_xDivOneSubDelta_pow_nonneg δ r p.1) (hSA_nn p.2 (le_trans hp2 hk))
    constructor
    · intro k hk
      rw [hcoeff_eq k hk]
      have h0mem : 0 ∈ Finset.range (t₁ + 1) := Finset.mem_range.mpr (Nat.succ_pos t₁)
      have hle := Finset.single_le_sum (f := fun r => B r * ∑ p ∈ Finset.antidiagonal k,
          PowerSeries.coeff p.1 ((xDivOneSubDelta δ) ^ r) * segreCoeff t₁ A p.2)
        (hterm_nn k hk) h0mem
      have h0val :
          B 0 * ∑ p ∈ Finset.antidiagonal k,
            PowerSeries.coeff p.1 ((xDivOneSubDelta δ) ^ 0) * segreCoeff t₁ A p.2 =
          segreCoeff t₁ A k := by
        rw [hB0, one_mul, Finset.sum_eq_single (0, k)]
        · simp
        · intro p hp hpne
          have hsum := Finset.mem_antidiagonal.mp hp
          have hp1 : p.1 ≠ 0 := by
            intro h0
            apply hpne
            ext
            · exact h0
            · omega
          simp [PowerSeries.coeff_one, hp1]
        · intro h
          exact absurd (Finset.mem_antidiagonal.mpr (zero_add k)) h
      linarith
    · intro r hr
      have hrm : r ≤ m := le_trans hr hm
      rw [hcoeff_eq r hrm]
      have hrmem : r ∈ Finset.range (t₁ + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hr)
      have hle_outer := Finset.single_le_sum (f := fun s => B s * ∑ p ∈ Finset.antidiagonal r,
          PowerSeries.coeff p.1 ((xDivOneSubDelta δ) ^ s) * segreCoeff t₁ A p.2)
        (hterm_nn r hrm) hrmem
      have hle_inner :
          PowerSeries.coeff r ((xDivOneSubDelta δ) ^ r) * segreCoeff t₁ A 0 ≤
            ∑ p ∈ Finset.antidiagonal r,
              PowerSeries.coeff p.1 ((xDivOneSubDelta δ) ^ r) * segreCoeff t₁ A p.2 :=
        Finset.single_le_sum (a := (r, 0))
          (f := fun p : ℕ × ℕ =>
            PowerSeries.coeff p.1 ((xDivOneSubDelta δ) ^ r) * segreCoeff t₁ A p.2)
          (fun p hp => by
            have hp2 : p.2 ≤ r := by
              have := Finset.mem_antidiagonal.mp hp
              omega
            exact mul_nonneg (coeff_xDivOneSubDelta_pow_nonneg δ r p.1)
              (hSA_nn p.2 (le_trans hp2 hrm)))
          (Finset.mem_antidiagonal.mpr (add_zero r))
      rw [coeff_xDivOneSubDelta_pow_self, segreCoeff_zero t₁ A hA0, mul_one] at hle_inner
      have hmul : B r * 1 ≤ B r * ∑ p ∈ Finset.antidiagonal r,
          PowerSeries.coeff p.1 ((xDivOneSubDelta δ) ^ r) * segreCoeff t₁ A p.2 :=
        mul_le_mul_of_nonneg_left hle_inner (hB_nn r hr)
      linarith
  have h1 := half_caps N M hN0 hM0 hdual hM_nn hSF_nn
  have h2 := half_caps M N hM0 hN0 (dualChernRel_symm t₁ δ N M hdual) hN_nn hSG_nn
  exact ⟨fun k hk => ⟨hSF_nn k hk, h1.1 k hk⟩,
         fun k hk => ⟨hSG_nn k hk, h2.1 k hk⟩,
         fun r hr => ⟨hN_nn r hr, h2.2 r hr⟩,
         fun r hr => ⟨hM_nn r hr, h1.2 r hr⟩⟩

/-! ### Lemma 2.2: Lacunary truncated-Segre multiplication and hook-Schur identity -/

private lemma coeff_chernSeriesNeg (t₁ : ℕ) (N : ℕ → ℤ) (k : ℕ) :
    PowerSeries.coeff k (chernSeriesNeg t₁ N) =
      if k ≤ t₁ then (-1 : ℤ) ^ k * N k else 0 := by
  unfold chernSeriesNeg
  rw [map_sum]
  by_cases hk : k ≤ t₁
  · rw [if_pos hk, Finset.sum_eq_single k]
    · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_self, mul_one]
    · intro r _ hr
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, if_neg hr.symm, mul_zero]
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) h
  · rw [if_neg hk]
    apply Finset.sum_eq_zero
    intro r hr
    have hne : k ≠ r := by
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      omega
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, if_neg hne, mul_zero]

private lemma segre_recurrence (t₁ : ℕ) (N : ℕ → ℤ) (hN0 : N 0 = 1) (s : ℕ) :
    ∑ p ∈ Finset.antidiagonal s,
      (if p.1 ≤ t₁ then (-1 : ℤ) ^ p.1 * N p.1 else 0) * segreCoeff t₁ N p.2 =
    if s = 0 then 1 else 0 := by
  have hc := congrArg (PowerSeries.coeff s) (chernSeriesNeg_mul_segreSeries t₁ N hN0)
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one] at hc
  rw [← hc]
  apply Finset.sum_congr rfl
  intro p _
  rw [coeff_chernSeriesNeg]
  rfl

/-- **Lemma 2.2 (`lem:lacunary`, polynomial lacunary identity):**
For any `1 ≤ t₁ ≤ m` and `N 0 = 1`, the polynomial product `P_F(z) * Q_m(z)` has a zero gap
across degrees `t₁, ..., m + t₁ - 1`:
`P_F(z) * Q_m(z) = z^{m + t₁} - ∑_{j=1}^{t₁} (-1)^{j-1} H_{m,j}(F) z^{t₁ - j}`. -/
theorem lacunary_segre_multiplication (t₁ m : ℕ) (ht : 1 ≤ t₁) (hm : t₁ ≤ m)
    (N : ℕ → ℤ) (hN0 : N 0 = 1) :
    revChernPoly t₁ N * truncSegrePoly t₁ m N =
      Polynomial.X ^ (m + t₁) -
        ∑ j ∈ Finset.Icc 1 t₁,
          Polynomial.C ((-1 : ℤ) ^ (j - 1) * hookCoeff t₁ m N j) * Polynomial.X ^ (t₁ - j) := by
  ext d
  have hlhs :
      (revChernPoly t₁ N * truncSegrePoly t₁ m N).coeff d =
        ∑ r ∈ Finset.range (t₁ + 1), ∑ k ∈ Finset.range (m + 1),
          if (t₁ - r) + (m - k) = d then (-1 : ℤ) ^ r * N r * segreCoeff t₁ N k else 0 := by
    unfold revChernPoly truncSegrePoly
    rw [Finset.sum_mul, poly_coeff_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.mul_sum, poly_coeff_sum]
    apply Finset.sum_congr rfl
    intro k _
    have hmul :
        Polynomial.C ((-1 : ℤ) ^ r * N r) * Polynomial.X ^ (t₁ - r) *
          (Polynomial.C (segreCoeff t₁ N k) * Polynomial.X ^ (m - k)) =
        Polynomial.C ((-1 : ℤ) ^ r * N r * segreCoeff t₁ N k) *
          Polynomial.X ^ ((t₁ - r) + (m - k)) := by
      simp only [map_mul, pow_add]; ring
    rw [hmul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases h : (t₁ - r) + (m - k) = d
    · rw [if_pos h.symm, if_pos h, mul_one]
    · rw [if_neg (Ne.symm h), if_neg h, mul_zero]
  have hrhs :
      (Polynomial.X ^ (m + t₁) -
        ∑ j ∈ Finset.Icc 1 t₁,
          Polynomial.C ((-1 : ℤ) ^ (j - 1) * hookCoeff t₁ m N j) *
            Polynomial.X ^ (t₁ - j)).coeff d =
      (if d = m + t₁ then (1 : ℤ) else 0) -
        if d < t₁ then (-1 : ℤ) ^ (t₁ - d - 1) * hookCoeff t₁ m N (t₁ - d) else 0 := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, poly_coeff_sum]
    congr 1
    by_cases hd : d < t₁
    · rw [if_pos hd, Finset.sum_eq_single (t₁ - d)]
      · have hsub : t₁ - (t₁ - d) = d := by omega
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos hsub.symm, mul_one]
      · intro j hj hjne
        have hj1 : 1 ≤ j ∧ j ≤ t₁ := Finset.mem_Icc.mp hj
        have hne : d ≠ t₁ - j := by omega
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hne, mul_zero]
      · intro h
        exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) h
    · rw [if_neg hd]
      apply Finset.sum_eq_zero
      intro j hj
      have hj1 : 1 ≤ j ∧ j ≤ t₁ := Finset.mem_Icc.mp hj
      have hne : d ≠ t₁ - j := by omega
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hne, mul_zero]
  rw [hlhs, hrhs]
  by_cases hgt : m + t₁ < d
  · have hlt : ¬ d < t₁ := by omega
    have hne : d ≠ m + t₁ := by omega
    rw [if_neg hne, if_neg hlt, sub_zero]
    apply Finset.sum_eq_zero; intro r hr
    apply Finset.sum_eq_zero; intro k hk
    have hr' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [if_neg (by omega)]
  · push_neg at hgt
    set s := m + t₁ - d
    by_cases hd : d < t₁
    · have hne : d ≠ m + t₁ := by omega
      rw [if_neg hne, if_pos hd, zero_sub]
      set j := t₁ - d
      have hj1 : 1 ≤ j := by omega
      have hjt : j ≤ t₁ := by omega
      unfold hookCoeff
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      have hlhs_simp :
          (∑ r ∈ Finset.range (t₁ + 1), ∑ k ∈ Finset.range (m + 1),
            if (t₁ - r) + (m - k) = d then (-1 : ℤ) ^ r * N r * segreCoeff t₁ N k else 0) =
          ∑ r ∈ Finset.Icc j t₁, (-1 : ℤ) ^ r * N r * segreCoeff t₁ N (m + j - r) := by
        have hinner : ∀ r ∈ Finset.range (t₁ + 1),
            (∑ k ∈ Finset.range (m + 1),
              if (t₁ - r) + (m - k) = d then (-1 : ℤ) ^ r * N r * segreCoeff t₁ N k else 0) =
            if j ≤ r then (-1 : ℤ) ^ r * N r * segreCoeff t₁ N (m + j - r) else 0 := by
          intro r hr
          have hr' : r ≤ t₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          by_cases hjr : j ≤ r
          · rw [if_pos hjr, Finset.sum_eq_single (m + j - r)]
            · rw [if_pos (by omega)]
            · intro k hk hkne
              have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
              rw [if_neg (by omega)]
            · intro h
              exact absurd (Finset.mem_range.mpr (by omega)) h
          · rw [if_neg hjr]
            apply Finset.sum_eq_zero
            intro k hk
            have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            rw [if_neg (by omega)]
        rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext r
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
        omega
      rw [hlhs_simp]
      apply Finset.sum_congr rfl
      intro r hr
      have hrb := Finset.mem_Icc.mp hr
      have hexp : (-1 : ℤ) ^ r = -((-1 : ℤ) ^ (j - 1) * (-1 : ℤ) ^ (r - j)) := by
        rw [← pow_add]
        have h1 : r = (j - 1 + (r - j)) + 1 := by omega
        conv_lhs => rw [h1, pow_succ]
        ring
      rw [hexp]; ring
    · rw [if_neg hd, sub_zero]
      have hsr := segre_recurrence t₁ N hN0 s
      have hs0 : (d = m + t₁) ↔ (s = 0) := by omega
      have hiff : (if d = m + t₁ then (1 : ℤ) else 0) = if s = 0 then 1 else 0 := by
        by_cases h : d = m + t₁
        · rw [if_pos h, if_pos (hs0.mp h)]
        · rw [if_neg h, if_neg (mt hs0.mpr h)]
      rw [hiff, ← hsr,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun r k => (if r ≤ t₁ then (-1 : ℤ) ^ r * N r else 0) * segreCoeff t₁ N k)]
      have hL :
          (∑ r ∈ Finset.range (t₁ + 1), ∑ k ∈ Finset.range (m + 1),
            if (t₁ - r) + (m - k) = d then (-1 : ℤ) ^ r * N r * segreCoeff t₁ N k else 0) =
          ∑ r ∈ Finset.range (t₁ + 1),
            if r ≤ s then (-1 : ℤ) ^ r * N r * segreCoeff t₁ N (s - r) else 0 := by
        apply Finset.sum_congr rfl
        intro r hr
        have hr' : r ≤ t₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        by_cases hrs : r ≤ s
        · rw [if_pos hrs, Finset.sum_eq_single (s - r)]
          · rw [if_pos (by omega)]
          · intro k hk hkne
            have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            rw [if_neg (by omega)]
          · intro h
            exact absurd (Finset.mem_range.mpr (by omega)) h
        · rw [if_neg hrs]
          apply Finset.sum_eq_zero
          intro k hk
          have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [if_neg (by omega)]
      rw [hL, ← Finset.sum_filter]
      have hR :
          (∑ r ∈ Finset.range (s + 1),
            (if r ≤ t₁ then (-1 : ℤ) ^ r * N r else 0) * segreCoeff t₁ N (s - r)) =
          ∑ r ∈ Finset.filter (fun r => r ≤ t₁) (Finset.range (s + 1)),
            (-1 : ℤ) ^ r * N r * segreCoeff t₁ N (s - r) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro r _
        split_ifs <;> simp
      rw [hR]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext r
      simp only [Finset.mem_filter, Finset.mem_range]
      omega

/-! ### Hook Schur Pieri rule and identification `H_{m,j}(F) = s_{(m+1, 1^{j-1})}(α)` -/

private def powersetCardEquivStrictMono (t₁ r : ℕ) :
    {s : Finset (Fin t₁) // s ∈ (Finset.univ : Finset (Fin t₁)).powersetCard r} ≃
      {g : Fin r → Fin t₁ // StrictMono g} where
  toFun s :=
    let hs := Finset.mem_powersetCard.mp s.2
    ⟨fun i => s.1.orderEmbOfFin hs.2 i, (s.1.orderEmbOfFin hs.2).strictMono⟩
  invFun g :=
    ⟨Finset.univ.image g.1, by
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_image_of_injective _ g.2.injective, Finset.card_fin]⟩
  left_inv s := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact Finset.orderEmbOfFin_mem _ _ i
    · intro hx
      have hs := Finset.mem_powersetCard.mp s.2
      exact ⟨(s.1.orderIsoOfFin hs.2).symm ⟨x, hx⟩, by
        simpa [Finset.orderEmbOfFin] using congrArg Subtype.val ((s.1.orderIsoOfFin hs.2).apply_symm_apply ⟨x, hx⟩)⟩
  right_inv g := by
    apply Subtype.ext; funext i
    have hcard : (Finset.univ.image g.1).card = r := by
      rw [Finset.card_image_of_injective _ g.2.injective, Finset.card_fin]
    have heq := (Finset.orderEmbOfFin_unique hcard
      (fun j => Finset.mem_image_of_mem g.1 (Finset.mem_univ j)) g.2).symm
    exact congrArg (fun f => f i) heq

private lemma elemSymm_eq_sum_strictMono {t₁ : ℕ} (r : ℕ) (α : Fin t₁ → ℂ) :
    elemSymm r α = ∑ g : {g : Fin r → Fin t₁ // StrictMono g}, ∏ i : Fin r, α (g.1 i) := by
  unfold elemSymm
  rw [← Finset.sum_attach]
  refine Fintype.sum_equiv (powersetCardEquivStrictMono t₁ r) _ _ ?_
  intro s
  have hs := Finset.mem_powersetCard.mp s.2
  symm
  refine Finset.prod_nbij (fun i => (s.1.orderEmbOfFin hs.2) i)
    (fun i _ => Finset.orderEmbOfFin_mem _ _ i)
    (fun _ _ _ _ h => (s.1.orderEmbOfFin hs.2).injective h)
    (fun x hx => ⟨(s.1.orderIsoOfFin hs.2).symm ⟨x, hx⟩, Finset.mem_univ _, by
      simpa [Finset.orderEmbOfFin] using congrArg Subtype.val
        ((s.1.orderIsoOfFin hs.2).apply_symm_apply ⟨x, hx⟩)⟩)
    (fun _ _ => rfl)

/-- **Pieri's rule for hook Schur polynomials (Stanley, Section 7.15):**
For any `a ≥ 1`, `b ≥ 1`, and `α : Fin t₁ → ℂ`,
`e_b(α) * h_a(α) = s_{(a, 1^b)}(α) + s_{(a+1, 1^{b-1})}(α)`. -/
theorem pieri_hook_schur {t₁ : ℕ} (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (α : Fin t₁ → ℂ) :
    elemSymm b α * completeHomog a α =
      hookSchur a b α + hookSchur (a + 1) (b - 1) α := by
  rw [elemSymm_eq_sum_strictMono, completeHomog, Finset.sum_mul_sum]
  have ha0 : a ≠ 0 := by omega
  have ha1 : a + 1 ≠ 0 := Nat.succ_ne_zero a
  rw [hookSchur, if_neg ha0, hookSchur, if_neg ha1]
  rw [← Fintype.sum_prod_type']
  let wSum : HookSSYT t₁ a b ⊕ HookSSYT t₁ (a + 1) (b - 1) → ℂ :=
    Sum.elim
      (fun T => (∏ i : Fin a, α (T.arm i)) * (∏ j : Fin b, α (T.leg j)))
      (fun T => (∏ i : Fin (a + 1), α (T.arm i)) * (∏ j : Fin (b - 1), α (T.leg j)))
  rw [show (∑ T : HookSSYT t₁ a b, (∏ i : Fin a, α (T.arm i)) * (∏ j : Fin b, α (T.leg j))) +
        (∑ T : HookSSYT t₁ (a + 1) (b - 1), (∏ i : Fin (a + 1), α (T.arm i)) * (∏ j : Fin (b - 1), α (T.leg j))) =
      ∑ s, wSum s from (Fintype.sum_sum_type wSum).symm]
  have hb_eq : b - 1 + 1 = b := Nat.sub_add_cancel hb
  haveI : NeZero a := ⟨by omega⟩
  haveI : NeZero b := ⟨by omega⟩
  let toSum :
      ({g : Fin b → Fin t₁ // StrictMono g} × {f : Fin a → Fin t₁ // Monotone f}) →
        HookSSYT t₁ a b ⊕ HookSSYT t₁ (a + 1) (b - 1) := fun ⟨g, f⟩ =>
    if hlt : f.1 0 < g.1 0 then
      Sum.inl ⟨f.1, g.1, f.2, g.2, fun _ j => lt_of_lt_of_le hlt (g.2.monotone (Fin.zero_le j))⟩
    else
      Sum.inr
        ⟨fun i => Fin.cases (g.1 0) f.1 i,
         fun j => g.1 ⟨j.1 + 1, by omega⟩,
         by
           intro i₁ i₂
           refine Fin.cases ?_ (fun k₁ => ?_) i₁
           · refine Fin.cases (fun _ => le_refl _) (fun k₂ _ => ?_) i₂
             exact le_trans (not_lt.mp hlt) (f.2 (Fin.zero_le k₂))
           · refine Fin.cases (fun h => absurd h (by simp [Fin.le_def])) (fun k₂ h => ?_) i₂
             exact f.2 (Fin.succ_le_succ_iff.mp h)
         ,
         by
           intro j₁ j₂ hj
           exact g.2 (Fin.mk_lt_mk.mpr (Nat.add_lt_add_right hj 1)),
         by
           intro _ j
           exact g.2 (Fin.mk_lt_mk.mpr (Nat.succ_pos j.1))⟩
  let ofSum :
      HookSSYT t₁ a b ⊕ HookSSYT t₁ (a + 1) (b - 1) →
        ({g : Fin b → Fin t₁ // StrictMono g} × {f : Fin a → Fin t₁ // Monotone f}) := fun s =>
    match s with
    | Sum.inl T => (⟨T.leg, T.leg_strictMono⟩, ⟨T.arm, T.arm_mono⟩)
    | Sum.inr T =>
      (⟨fun j => if hj : j.1 = 0 then T.arm 0
                 else T.leg ⟨j.1 - 1, by omega⟩,
        by
          intro j₁ j₂ hj
          by_cases h1 : j₁.1 = 0
          · have h2 : j₂.1 ≠ 0 := by omega
            simp only [h1, ↓reduceDIte, h2]
            exact T.corner_lt_leg (Nat.succ_pos a) ⟨j₂.1 - 1, by omega⟩
          · have h2 : j₂.1 ≠ 0 := by omega
            simp only [h1, ↓reduceDIte, h2]
            exact T.leg_strictMono (Fin.mk_lt_mk.mpr (by omega))⟩,
       ⟨fun i => T.arm i.succ, fun i₁ i₂ hi => T.arm_mono (Fin.succ_le_succ_iff.mpr hi)⟩)
  let e :
      ({g : Fin b → Fin t₁ // StrictMono g} × {f : Fin a → Fin t₁ // Monotone f}) ≃
        HookSSYT t₁ a b ⊕ HookSSYT t₁ (a + 1) (b - 1) :=
    { toFun := toSum
      invFun := ofSum
      left_inv := fun ⟨g, f⟩ => by
        by_cases hlt : f.1 0 < g.1 0
        · simp [toSum, ofSum, hlt]
        · simp only [toSum, hlt, ↓reduceDIte, ofSum]
          apply Prod.ext
          · apply Subtype.ext; funext i
            by_cases hi : i.1 = 0
            · simp only [hi, ↓reduceDIte]
              exact congrArg g.1 (Fin.ext (by simp [hi]))
            · simp only [hi, ↓reduceDIte]
              exact congrArg g.1 (Fin.ext (by dsimp; omega))
          · rfl
      right_inv := fun s => by
        cases s with
        | inl T =>
          have hlt : T.arm 0 < T.leg 0 := T.corner_lt_leg ha 0
          simp [ofSum, toSum, hlt]
        | inr T =>
          have hle : ¬ T.arm (Fin.succ 0) < T.arm 0 :=
            not_lt.mpr (T.arm_mono (Fin.zero_le _))
          have h0 : (0 : Fin b).1 = 0 := rfl
          simp only [ofSum, toSum, h0, ↓reduceDIte, hle]
          congr 1
          cases T with | mk arm leg ham hls hcl =>
          simp only [HookSSYT.mk.injEq]
          constructor
          · funext i
            refine Fin.cases rfl (fun _ => rfl) i
          · funext j
            have hne : j.1 + 1 ≠ 0 := Nat.succ_ne_zero j.1
            simp only [hne, ↓reduceDIte]
            exact congrArg leg (Fin.ext (by simp)) }
  refine Fintype.sum_equiv e _ _ ?_
  intro ⟨g, f⟩
  show (∏ i : Fin b, α (g.1 i)) * (∏ i : Fin a, α (f.1 i)) = wSum (toSum (g, f))
  by_cases hlt : f.1 0 < g.1 0
  · simp only [toSum, hlt, ↓reduceDIte, wSum, Sum.elim_inl]; ring
  · simp only [toSum, hlt, ↓reduceDIte, wSum, Sum.elim_inr]
    rw [Fin.prod_univ_succ]
    have hg : ∏ i : Fin b, α (g.1 i) =
        α (g.1 0) * ∏ j : Fin (b - 1), α (g.1 ⟨j.1 + 1, by omega⟩) := by
      have hre : ∏ i : Fin b, α (g.1 i) =
          ∏ i : Fin (b - 1 + 1), α (g.1 (Fin.cast hb_eq i)) := by
        symm
        exact Fintype.prod_equiv (finCongr hb_eq) _ _ (fun _ => rfl)
      rw [hre, Fin.prod_univ_succ]
      rfl
    rw [hg]
    simp only [Fin.cases_zero, Fin.cases_succ]
    ring

/-- When `b ≥ t₁`, no hook SSYT of shape `(a, 1^b)` with `a ≥ 1` exists in alphabet `Fin t₁`,
so `hookSchur a b α = 0`. -/
theorem hookSchur_eq_zero_of_ge {t₁ a b : ℕ} (ha : 1 ≤ a) (hb : t₁ ≤ b) (α : Fin t₁ → ℂ) :
    hookSchur a b α = 0 := by
  rw [hookSchur, if_neg (by omega)]
  apply Finset.sum_eq_zero
  intro T _
  exfalso
  let φ : Fin (b + 1) → Fin t₁ := Fin.cases (T.arm ⟨0, ha⟩) T.leg
  have hinj : Function.Injective φ := by
    intro i₁ i₂
    refine Fin.cases ?_ (fun k₁ => ?_) i₁
    · refine Fin.cases (fun _ => rfl) (fun k₂ h => ?_) i₂
      exact absurd h (ne_of_lt (T.corner_lt_leg ha k₂))
    · refine Fin.cases (fun h => ?_) (fun k₂ h => ?_) i₂
      · exact absurd h.symm (ne_of_lt (T.corner_lt_leg ha k₁))
      · exact congrArg Fin.succ (T.leg_strictMono.injective h)
  have hcard := Fintype.card_le_of_injective φ hinj
  simp only [Fintype.card_fin] at hcard
  omega

private lemma coeff_chernPolyFromRoots {t₁ : ℕ} (α : Fin t₁ → ℂ) (r : ℕ) :
    (chernPolyFromRoots α).coeff r = elemSymm r α := by
  unfold chernPolyFromRoots elemSymm
  have hgen : ∀ (s : Finset (Fin t₁)) (r : ℕ),
      (∏ i ∈ s, (1 + Polynomial.C (α i) * Polynomial.X)).coeff r =
        ∑ u ∈ s.powersetCard r, ∏ i ∈ u, α i := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro r
      cases r with
      | zero => simp
      | succ r => simp [Polynomial.coeff_one, Finset.powersetCard_eq_empty.mpr (by simp : (∅ : Finset (Fin t₁)).card < r + 1)]
    | @insert a s ha ih =>
      intro r
      rw [Finset.prod_insert ha, add_mul, one_mul, Polynomial.coeff_add, ih r]
      cases r with
      | zero =>
        simp [Polynomial.coeff_C_mul, mul_comm Polynomial.X]
      | succ r =>
        rw [mul_assoc, Polynomial.coeff_C_mul,
            show Polynomial.X * ∏ i ∈ s, (1 + Polynomial.C (α i) * Polynomial.X) =
              (∏ i ∈ s, (1 + Polynomial.C (α i) * Polynomial.X)) * Polynomial.X
              from mul_comm _ _,
            Polynomial.coeff_mul_X, ih r, Finset.powersetCard_succ_insert ha,
            Finset.sum_union (by
              rw [Finset.disjoint_left]
              intro u hu1 hu2
              rw [Finset.mem_image] at hu2
              rcases hu2 with ⟨v, _, rfl⟩
              exact ha ((Finset.mem_powersetCard.mp hu1).1 (Finset.mem_insert_self a v))),
            Finset.sum_image (by
              intro u₁ hu₁ u₂ hu₂ h
              have h1 : a ∉ u₁ := fun hmem => ha ((Finset.mem_powersetCard.mp hu₁).1 hmem)
              have h2 : a ∉ u₂ := fun hmem => ha ((Finset.mem_powersetCard.mp hu₂).1 hmem)
              have := congrArg (fun t => t.erase a) h
              simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this),
            Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro u hu
        have hau : a ∉ u := fun hmem => ha ((Finset.mem_powersetCard.mp hu).1 hmem)
        rw [Finset.prod_insert hau]
  exact hgen Finset.univ r

private lemma elemSymm_completeHomog_recurrence {t₁ : ℕ} (α : Fin t₁ → ℂ) (k : ℕ) (hk : 1 ≤ k) :
    ∑ r ∈ Finset.range (k + 1), (-1 : ℂ) ^ r * elemSymm r α * completeHomog (k - r) α = 0 := by
  have hh0 : completeHomog 0 α = 1 := by
    unfold completeHomog
    have : Unique {f : Fin 0 → Fin t₁ // Monotone f} :=
      ⟨⟨⟨Fin.elim0, fun i => i.elim0⟩⟩, fun ⟨f, _⟩ => by ext i; exact i.elim0⟩
    simp
  have he0 : elemSymm 0 α = 1 := by simp [elemSymm]
  have hs_zero_leg : ∀ a, 1 ≤ a → hookSchur a 0 α = completeHomog a α := by
    intro a ha
    rw [hookSchur, if_neg (by omega), completeHomog]
    let e : HookSSYT t₁ a 0 ≃ {f : Fin a → Fin t₁ // Monotone f} :=
      { toFun := fun T => ⟨T.arm, T.arm_mono⟩
        invFun := fun f => ⟨f.1, Fin.elim0, f.2, fun i => i.elim0, fun _ j => j.elim0⟩
        left_inv := fun T => by
          cases T with | mk arm leg ham hls hcl =>
          dsimp only
          congr 1
          funext i; exact i.elim0
        right_inv := fun _ => rfl }
    refine Fintype.sum_equiv e _ _ (fun T => by simp [e])
  have hs_arm1 : ∀ b, 1 ≤ b → hookSchur 1 (b - 1) α = elemSymm b α := by
    intro b hb
    rw [hookSchur, if_neg one_ne_zero, elemSymm_eq_sum_strictMono]
    have hbeq : b - 1 + 1 = b := Nat.sub_add_cancel hb
    let e : HookSSYT t₁ 1 (b - 1) ≃ {g : Fin b → Fin t₁ // StrictMono g} :=
      { toFun := fun T =>
          ⟨fun i => if hi : i.1 = 0 then T.arm 0 else T.leg ⟨i.1 - 1, by omega⟩,
           by
             intro i₁ i₂ hi
             by_cases h1 : i₁.1 = 0
             · have h2 : i₂.1 ≠ 0 := by omega
               simp only [h1, ↓reduceDIte, h2]
               exact T.corner_lt_leg Nat.zero_lt_one ⟨i₂.1 - 1, by omega⟩
             · have h2 : i₂.1 ≠ 0 := by omega
               simp only [h1, ↓reduceDIte, h2]
               exact T.leg_strictMono (Fin.mk_lt_mk.mpr (by omega))⟩
        invFun := fun g =>
          ⟨fun _ => g.1 ⟨0, hb⟩, fun j => g.1 ⟨j.1 + 1, by omega⟩,
           fun _ _ _ => le_refl _,
           fun j₁ j₂ hj => g.2 (Fin.mk_lt_mk.mpr (Nat.add_lt_add_right hj 1)),
           fun _ j => g.2 (Fin.mk_lt_mk.mpr (Nat.succ_pos j.1))⟩
        left_inv := fun T => by
          cases T with | mk arm leg ham hls hcl =>
          simp only [HookSSYT.mk.injEq]
          constructor
          · funext i; exact congrArg arm (Subsingleton.elim _ _)
          · funext j
            have hne : j.1 + 1 ≠ 0 := Nat.succ_ne_zero j.1
            simp only [hne, ↓reduceDIte]
            exact congrArg leg (Fin.ext (by simp))
        right_inv := fun g => by
          apply Subtype.ext; funext i
          by_cases hi : i.1 = 0
          · simp only [hi, ↓reduceDIte]
            exact congrArg g.1 (Fin.ext hi.symm)
          · simp only [hi, ↓reduceDIte]
            exact congrArg g.1 (Fin.ext (by dsimp; omega)) }
    refine Fintype.sum_equiv e _ _ ?_
    intro T
    dsimp [e]
    rw [Fin.prod_univ_one]
    have hre : ∏ i : Fin b, α (if hi : i.1 = 0 then T.arm 0 else T.leg ⟨i.1 - 1, by omega⟩) =
        ∏ i : Fin (b - 1 + 1),
          α (if hi : (Fin.cast hbeq i).1 = 0 then T.arm 0
             else T.leg ⟨(Fin.cast hbeq i).1 - 1, by omega⟩) := by
      symm
      exact Fintype.prod_equiv (finCongr hbeq) _ _ (fun _ => rfl)
    rw [hre, Fin.prod_univ_succ]
    simp
  let f : ℕ → ℂ := fun r =>
    if r = 0 ∨ r = k + 1 then 0
    else (-1 : ℂ) ^ (r - 1) * hookSchur (k + 1 - r) (r - 1) α
  have hterm : ∀ r ∈ Finset.range (k + 1),
      (-1 : ℂ) ^ r * elemSymm r α * completeHomog (k - r) α = f (r + 1) - f r := by
    intro r hr
    have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    by_cases hr0 : r = 0
    · subst hr0
      have h1ne : ¬ (1 = 0 ∨ 1 = k + 1) := by omega
      have h0eq : (0 : ℕ) = 0 ∨ (0 : ℕ) = k + 1 := Or.inl rfl
      simp only [pow_zero, one_mul, he0, tsub_zero, f, if_neg h1ne, if_pos h0eq, sub_zero,
        Nat.add_sub_cancel, tsub_self]
      rw [hs_zero_leg k hk]
    · by_cases hrk_eq : r = k
      · subst hrk_eq
        have hk1 : r + 1 = 0 ∨ r + 1 = r + 1 := Or.inr rfl
        have hk0 : ¬ (r = 0 ∨ r = r + 1) := by omega
        simp only [tsub_self, hh0, mul_one, f, if_pos hk1, if_neg hk0, zero_sub,
          show r + 1 - r = 1 by omega]
        rw [hs_arm1 r hk]
        have h1 : (-1 : ℂ) ^ r = -((-1 : ℂ) ^ (r - 1)) := by
          conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
          ring
        rw [h1]; ring
      · have h1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
        have h2 : 1 ≤ k - r := by omega
        have hpieri := pieri_hook_schur (k - r) r h2 h1 α
        have hr1_ne : ¬ (r + 1 = 0 ∨ r + 1 = k + 1) := by omega
        have hr_ne : ¬ (r = 0 ∨ r = k + 1) := by omega
        simp only [f, if_neg hr1_ne, if_neg hr_ne, Nat.add_sub_cancel]
        have hsub1 : k + 1 - (r + 1) = k - r := by omega
        have hsub2 : k + 1 - r = k - r + 1 := by omega
        rw [hsub1, hsub2, mul_assoc, hpieri]
        have hsign : (-1 : ℂ) ^ r = -((-1 : ℂ) ^ (r - 1)) := by
          conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
          ring
        rw [hsign]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub]
  simp [f]

theorem segreCoeff_eq_completeHomog {t₁ : ℕ} (N : ℕ → ℤ) (α : Fin t₁ → ℂ)
    (hN0 : N 0 = 1) (hN : (chernPoly t₁ N).map (Int.castRingHom ℂ) = chernPolyFromRoots α)
    (k : ℕ) :
    (segreCoeff t₁ N k : ℂ) = completeHomog k α := by
  have hNr : ∀ r ≤ t₁, (N r : ℂ) = elemSymm r α := by
    intro r hr
    have hc := congrArg (fun p => p.coeff r) hN
    rw [coeff_chernPolyFromRoots] at hc
    rw [← hc]
    unfold chernPoly
    rw [Polynomial.map_sum, poly_coeff_sum, Finset.sum_eq_single r]
    · simp
    · intro s _ hs
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hs.symm]
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)) h
  have he_gt : ∀ r, t₁ < r → elemSymm r α = 0 := by
    intro r hr
    unfold elemSymm
    rw [Finset.powersetCard_eq_empty.mpr (by simpa using hr)]
    simp
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      rw [segreCoeff_zero t₁ N hN0, Int.cast_one]
      unfold completeHomog
      have : Unique {f : Fin 0 → Fin t₁ // Monotone f} :=
        ⟨⟨⟨Fin.elim0, fun i => i.elim0⟩⟩, fun ⟨f, _⟩ => by ext i; exact i.elim0⟩
      simp
    | succ k =>
      have hsr := congrArg (Int.cast : ℤ → ℂ) (segre_recurrence t₁ N hN0 (k + 1))
      simp only [Nat.succ_ne_zero, ↓reduceIte, Int.cast_zero, Int.cast_sum, Int.cast_mul] at hsr
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun r j => ((if r ≤ t₁ then (-1 : ℤ) ^ r * N r else 0 : ℤ) : ℂ) *
              (segreCoeff t₁ N j : ℂ))] at hsr
      have he0 : elemSymm 0 α = 1 := by simp [elemSymm]
      have hrec := elemSymm_completeHomog_recurrence α (k + 1) (Nat.succ_pos k)
      rw [Finset.sum_range_succ'] at hsr hrec
      simp only [Nat.zero_le, ↓reduceIte, pow_zero, one_mul, hN0, Int.cast_one, tsub_zero,
        he0] at hsr hrec
      have htail :
          (∑ r ∈ Finset.range (k + 1),
            (↑(if r + 1 ≤ t₁ then (-1 : ℤ) ^ (r + 1) * N (r + 1) else 0) : ℂ) *
              (segreCoeff t₁ N (k + 1 - (r + 1)) : ℂ)) =
          ∑ r ∈ Finset.range (k + 1),
            (-1 : ℂ) ^ (r + 1) * elemSymm (r + 1) α * completeHomog (k + 1 - (r + 1)) α := by
        apply Finset.sum_congr rfl
        intro r _
        have hlt : k + 1 - (r + 1) < k + 1 := by omega
        rw [ih _ hlt]
        by_cases hrt : r + 1 ≤ t₁
        · rw [if_pos hrt, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, hNr (r + 1) hrt]
        · rw [if_neg hrt, Int.cast_zero, zero_mul, he_gt (r + 1) (by omega), mul_zero, zero_mul]
      rw [htail] at hsr
      linear_combination hsr - hrec

/-- **Lemma 2.2 (`lem:lacunary`, hook Schur identification):**
Whenever `c_F(t) = ∏_{i=1}^{t₁} (1 + α_i t)` over `ℂ` (`1 ≤ t₁ ≤ m`, `N 0 = 1`),
for every `1 ≤ j ≤ t₁`, the lacunary hook coefficient equals the hook Schur polynomial:
`H_{m,j}(F) = s_{(m+1, 1^{j-1})}(α_1, ..., α_{t₁})`. -/
theorem hook_coeff_eq_hook_schur {t₁ m : ℕ} (ht : 1 ≤ t₁) (hm : t₁ ≤ m)
    (N : ℕ → ℤ) (α : Fin t₁ → ℂ) (hN0 : N 0 = 1)
    (hN : (chernPoly t₁ N).map (Int.castRingHom ℂ) = chernPolyFromRoots α)
    (j : ℕ) (hj1 : 1 ≤ j) (hjt : j ≤ t₁) :
    (hookCoeff t₁ m N j : ℂ) = hookSchur (m + 1) (j - 1) α := by
  have hNr : ∀ r ≤ t₁, (N r : ℂ) = elemSymm r α := by
    intro r hr
    have hc := congrArg (fun p => p.coeff r) hN
    rw [coeff_chernPolyFromRoots] at hc
    rw [← hc]
    unfold chernPoly
    rw [Polynomial.map_sum, poly_coeff_sum, Finset.sum_eq_single r]
    · simp
    · intro s _ hs
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hs.symm]
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)) h
  unfold hookCoeff
  rw [Int.cast_sum]
  have hrew :
      (∑ r ∈ Finset.Icc j t₁,
        (((-1 : ℤ) ^ (r - j) * N r * segreCoeff t₁ N (m + j - r) : ℤ) : ℂ)) =
      ∑ k ∈ Finset.range (t₁ - j + 1),
        (-1 : ℂ) ^ k * (elemSymm (j + k) α * completeHomog (m - k) α) := by
    refine Finset.sum_nbij (fun r => r - j) ?_ ?_ ?_ ?_
    · intro r hr
      have := Finset.mem_Icc.mp hr
      exact Finset.mem_range.mpr (by omega)
    · intro r₁ hr₁ r₂ hr₂ h
      dsimp only at h
      have h1 := Finset.mem_Icc.mp hr₁
      have h2 := Finset.mem_Icc.mp hr₂
      omega
    · intro k hk
      have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      refine ⟨j + k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      dsimp only; omega
    · intro r hr
      have hrb := Finset.mem_Icc.mp hr
      rw [Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
          hNr r hrb.2, segreCoeff_eq_completeHomog N α hN0 hN,
          show j + (r - j) = r by omega, show m - (r - j) = m + j - r by omega, mul_assoc]
  rw [hrew]
  let g : ℕ → ℂ := fun k => (-1 : ℂ) ^ k * hookSchur (m + 1 - k) (j - 1 + k) α
  have htele : ∀ k ∈ Finset.range (t₁ - j + 1),
      (-1 : ℂ) ^ k * (elemSymm (j + k) α * completeHomog (m - k) α) = g k - g (k + 1) := by
    intro k hk
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hma : 1 ≤ m - k := by omega
    have hjb : 1 ≤ j + k := by omega
    rw [pieri_hook_schur (m - k) (j + k) hma hjb α]
    simp only [g,
      show m + 1 - k = m - k + 1 by omega,
      show j - 1 + k = j + k - 1 by omega,
      show m + 1 - (k + 1) = m - k by omega,
      show j - 1 + (k + 1) = j + k by omega,
      pow_succ]
    ring
  rw [Finset.sum_congr rfl htele, Finset.sum_range_sub']
  simp only [g, pow_zero, one_mul, tsub_zero, add_zero]
  have htop : hookSchur (m + 1 - (t₁ - j + 1)) (j - 1 + (t₁ - j + 1)) α = 0 :=
    hookSchur_eq_zero_of_ge (by omega) (by omega) α
  rw [htop, mul_zero, sub_zero]

/-- Non-vacuous witness for `DualChernRel`, `segre_duality_identity`, `segre_chern_universal_caps`,
and `lacunary_segre_multiplication` at `t₁ = 2, m = 2, δ = 2` (`c_F(t) = c_G(t) = (1 + t)^2`). -/
theorem witness_dual_segre_t2 :
    let N : ℕ → ℤ := fun r => match r with | 0 => 1 | 1 => 2 | 2 => 1 | _ => 0
    DualChernRel 2 2 N N ∧
    (∀ r ≤ 2, 0 < N r) ∧
    segreCoeff 2 N 1 = 2 ∧
    segreCoeff 2 N 2 = 3 := by
  intro N
  have hN0 : N 0 = 1 := rfl
  have hdual : DualChernRel 2 2 N N := by
    unfold DualChernRel chernPolyNeg
    simp [Finset.sum_range_succ, N]
    ring
  have hpos : ∀ r ≤ 2, 0 < N r := by
    intro r hr; interval_cases r <;> simp [N]
  have hS0 : segreCoeff 2 N 0 = 1 := segreCoeff_zero 2 N hN0
  have hcc : ∀ k, PowerSeries.coeff k (chernSeriesNeg 2 N) =
      if k = 0 then 1 else if k = 1 then -2 else if k = 2 then 1 else 0 := by
    intro k
    unfold chernSeriesNeg
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, map_add, map_add,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
    rcases k with _ | _ | _ | k <;> simp [N]
  have hS1 : segreCoeff 2 N 1 = 2 := by
    have hc := congrArg (PowerSeries.coeff 1) (chernSeriesNeg_mul_segreSeries 2 N hN0)
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, if_neg one_ne_zero,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => PowerSeries.coeff i (chernSeriesNeg 2 N) * PowerSeries.coeff j (segreSeries 2 N)),
        Finset.sum_range_succ, Finset.sum_range_one, hcc 0, hcc 1] at hc
    change (1 : ℤ) * segreCoeff 2 N 1 + -2 * segreCoeff 2 N 0 = 0 at hc
    linarith
  have hS2 : segreCoeff 2 N 2 = 3 := by
    have hc := congrArg (PowerSeries.coeff 2) (chernSeriesNeg_mul_segreSeries 2 N hN0)
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, if_neg (by decide : (2 : ℕ) ≠ 0),
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => PowerSeries.coeff i (chernSeriesNeg 2 N) * PowerSeries.coeff j (segreSeries 2 N)),
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hcc 0, hcc 1, hcc 2] at hc
    change (1 : ℤ) * segreCoeff 2 N 2 + -2 * segreCoeff 2 N 1 + 1 * segreCoeff 2 N 0 = 0 at hc
    linarith
  exact ⟨hdual, hpos, hS1, hS2⟩

end CarlssonSegre
