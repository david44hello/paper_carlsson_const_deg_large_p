-- Copyright (C) Dave Goel 2026--now. All rights reserved. See LICENSE.
module

public import CarlssonSegre.SegreDuality
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section
noncomputable section

namespace CarlssonSegre

/-! # Section 2.4: Dual Sharpness of Theorem 2.3 (Proposition 2.4)

Proves:
- Part (a): exact sharpness at `t₁ = 3` (any `δ ≥ 1`, attaining `‖z₀‖ = √3 * δ`) and
  at `t₁ = 4, m = 4, p = 11` (`δ = 10`, strictly positive Segre sequences for `0 ≤ k ≤ 4` and
  root `u₀ = -19 + i √166` of `P_rec` with `‖u₀‖^2 = 527 > 484 = (2 * 11)^2`).
- Part (b): exact rank-drop locus of the `(2 t₁ - 1) × t₁` linear Toeplitz family `Φ_{t₁}(x)`
  over any field `k` (`mulVec (Φ_{t₁} x)` is injective iff `x ≠ 0`), together with the blowup
  Chow-ring intersection numbers `N_r = C(t₁, r)` (`0 ≤ r < t₁`), `N_{t₁} = 0`, `P(z) = (z+1)^{t₁} - 1`,
  and for every even `t₁ ≥ 2`, `M_{t₁} = -1 < 0`, `P(-2) = 0`, and `P_F(2) = 0`.
-/

/-- Helper computing `segreCoeff` via its exact recurrence `S_k = ∑_{r=1}^{min(k,t₁)} (-1)^{r-1} N_r S_{k-r}`. -/
private lemma segreCoeff_succ_rec (t₁ : ℕ) (N : ℕ → ℤ) (hN0 : N 0 = 1) (k : ℕ) (hk : 1 ≤ k) :
    segreCoeff t₁ N k =
      ∑ r ∈ Finset.Icc 1 (min k t₁), (-1 : ℤ) ^ (r - 1) * N r * segreCoeff t₁ N (k - r) := by
  have hc := congrArg (PowerSeries.coeff k) (chernSeriesNeg_mul_segreSeries t₁ N hN0)
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, if_neg (by omega),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i (chernSeriesNeg t₁ N) * PowerSeries.coeff j (segreSeries t₁ N)),
      Finset.sum_range_succ'] at hc
  have hcoeff_c : ∀ r, PowerSeries.coeff r (chernSeriesNeg t₁ N) =
      if r ≤ t₁ then (-1 : ℤ) ^ r * N r else 0 := by
    intro r
    unfold chernSeriesNeg
    rw [map_sum]
    by_cases hr : r ≤ t₁
    · rw [if_pos hr, Finset.sum_eq_single r]
      · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_self, mul_one]
      · intro s _ hs
        rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, if_neg hs.symm, mul_zero]
      · intro h
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)) h
    · rw [if_neg hr]
      apply Finset.sum_eq_zero
      intro s hs
      have hne : r ≠ s := by
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        omega
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, if_neg hne, mul_zero]
  simp only [hcoeff_c, Nat.zero_le, ↓reduceIte, pow_zero, one_mul, hN0, tsub_zero] at hc
  change (∑ r ∈ Finset.range k,
      (if r + 1 ≤ t₁ then (-1 : ℤ) ^ (r + 1) * N (r + 1) else 0) *
        segreCoeff t₁ N (k - (r + 1))) + segreCoeff t₁ N k = 0 at hc
  have hneg :
      segreCoeff t₁ N k =
        - ∑ r ∈ Finset.range k,
          (if r + 1 ≤ t₁ then (-1 : ℤ) ^ (r + 1) * N (r + 1) else 0) *
            segreCoeff t₁ N (k - (r + 1)) := by linarith
  rw [hneg, ← Finset.sum_neg_distrib]
  have hfilt :
      (∑ r ∈ Finset.range k,
        -((if r + 1 ≤ t₁ then (-1 : ℤ) ^ (r + 1) * N (r + 1) else 0) *
          segreCoeff t₁ N (k - (r + 1)))) =
      ∑ r ∈ Finset.filter (fun r => r + 1 ≤ t₁) (Finset.range k),
        (-1 : ℤ) ^ r * N (r + 1) * segreCoeff t₁ N (k - (r + 1)) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro r _
    by_cases hr : r + 1 ≤ t₁
    · rw [if_pos hr, if_pos hr, pow_succ]
      ring
    · rw [if_neg hr, if_neg hr]; ring
  rw [hfilt]
  refine Finset.sum_nbij (fun r => r + 1) ?_ ?_ ?_ ?_
  · intro r hr
    have hmem := Finset.mem_filter.mp hr
    have hrk := Finset.mem_range.mp hmem.1
    exact Finset.mem_Icc.mpr ⟨Nat.succ_pos r, le_min (Nat.succ_le_of_lt hrk) hmem.2⟩
  · intro r₁ _ r₂ _ h; dsimp only at h; omega
  · intro r hr
    have hrb := Finset.mem_Icc.mp hr
    refine ⟨r - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, ?_⟩
    dsimp only; omega
  · intro r _
    simp

/-- **Proposition 2.4(a) (`prop:sharpness`, Part 1: sharpness at `t₁ = 3`):**
For any `δ ≥ 1`, the integer Chern pair `c_F(t) = 1 + 3 δ t + 3 δ² t²` and `c_G(t) = 1 + δ³ t³`
satisfies `DualChernRel 3 δ N M`, `N_r, M_r ≥ 0` (`0 ≤ r ≤ 3`), and `S_k(F), S_k(G) ≥ 0` for all
`0 ≤ k ≤ 5` (with exact sequences `S(F) = (1, 3, 6, 9, 9, 0)` and `S(G) = (1, 0, 0, 1, 0, 0)` at
`δ = 1`), while `P_F(z) = z(z² - 3 δ z + 3 δ²)` has complex roots `((3 ± i √3) / 2) δ`
attaining `‖z₀‖ = √3 * δ` with equality. -/
theorem sharpness_t3 (δ : ℕ) (hδ : 1 ≤ δ) :
    let N : ℕ → ℤ := fun r => if r = 0 then 1 else if r = 1 then 3 * (δ : ℤ) else if r = 2 then 3 * (δ : ℤ) ^ 2 else 0
    let M : ℕ → ℤ := fun r => if r = 0 then 1 else if r = 3 then (δ : ℤ) ^ 3 else 0
    DualChernRel 3 δ N M ∧
    (∀ r ≤ 3, 0 ≤ N r ∧ 0 ≤ M r) ∧
    (segreCoeff 3 N 0 = 1 ∧ segreCoeff 3 N 1 = 3 * (δ : ℤ) ∧
     segreCoeff 3 N 2 = 6 * (δ : ℤ) ^ 2 ∧ segreCoeff 3 N 3 = 9 * (δ : ℤ) ^ 3 ∧
     segreCoeff 3 N 4 = 9 * (δ : ℤ) ^ 4 ∧ segreCoeff 3 N 5 = 0) ∧
    (segreCoeff 3 M 0 = 1 ∧ segreCoeff 3 M 1 = 0 ∧ segreCoeff 3 M 2 = 0 ∧
     segreCoeff 3 M 3 = (δ : ℤ) ^ 3 ∧ segreCoeff 3 M 4 = 0 ∧ segreCoeff 3 M 5 = 0) ∧
    (∀ k ≤ 5, 0 ≤ segreCoeff 3 N k ∧ 0 ≤ segreCoeff 3 M k) ∧
    (let z₀ : ℂ := ((3 : ℂ) + Complex.I * Real.sqrt 3) / 2 * (δ : ℂ)
     Polynomial.eval z₀ ((revChernPoly 3 N).map (Int.castRingHom ℂ)) = 0 ∧
     ‖z₀‖ = Real.sqrt 3 * (δ : ℝ)) := by
  intro N M
  have hN0 : N 0 = 1 := rfl
  have hM0 : M 0 = 1 := rfl
  have hdual : DualChernRel 3 δ N M := by
    unfold DualChernRel chernPolyNeg
    simp [Finset.sum_range_succ, N, M]
    ring
  have hNM_nn : ∀ r ≤ 3, 0 ≤ N r ∧ 0 ≤ M r := by
    intro r hr
    interval_cases r <;> simp [N, M] <;> positivity
  have hSN0 : segreCoeff 3 N 0 = 1 := segreCoeff_zero 3 N hN0
  have hSN1 : segreCoeff 3 N 1 = 3 * (δ : ℤ) := by
    rw [segreCoeff_succ_rec 3 N hN0 1 (by omega)]
    have hIcc : Finset.Icc 1 (min 1 3) = {1} := by decide
    rw [hIcc]; simp [hSN0, N]
  have hSN2 : segreCoeff 3 N 2 = 6 * (δ : ℤ) ^ 2 := by
    rw [segreCoeff_succ_rec 3 N hN0 2 (by omega)]
    have hIcc : Finset.Icc 1 (min 2 3) = {1, 2} := by decide
    rw [hIcc]; simp [hSN0, hSN1, N]; ring
  have hSN3 : segreCoeff 3 N 3 = 9 * (δ : ℤ) ^ 3 := by
    rw [segreCoeff_succ_rec 3 N hN0 3 (by omega)]
    have hIcc : Finset.Icc 1 (min 3 3) = {1, 2, 3} := by decide
    rw [hIcc]; simp [hSN0, hSN1, hSN2, N]; ring
  have hSN4 : segreCoeff 3 N 4 = 9 * (δ : ℤ) ^ 4 := by
    rw [segreCoeff_succ_rec 3 N hN0 4 (by omega)]
    have hIcc : Finset.Icc 1 (min 4 3) = {1, 2, 3} := by decide
    rw [hIcc]; simp [hSN1, hSN2, hSN3, N]; ring
  have hSN5 : segreCoeff 3 N 5 = 0 := by
    rw [segreCoeff_succ_rec 3 N hN0 5 (by omega)]
    have hIcc : Finset.Icc 1 (min 5 3) = {1, 2, 3} := by decide
    rw [hIcc]; simp [hSN2, hSN3, hSN4, N]; ring
  have hSM0 : segreCoeff 3 M 0 = 1 := segreCoeff_zero 3 M hM0
  have hSM1 : segreCoeff 3 M 1 = 0 := by
    rw [segreCoeff_succ_rec 3 M hM0 1 (by omega)]
    have hIcc : Finset.Icc 1 (min 1 3) = {1} := by decide
    rw [hIcc]; simp [M]
  have hSM2 : segreCoeff 3 M 2 = 0 := by
    rw [segreCoeff_succ_rec 3 M hM0 2 (by omega)]
    have hIcc : Finset.Icc 1 (min 2 3) = {1, 2} := by decide
    rw [hIcc]; simp [M]
  have hSM3 : segreCoeff 3 M 3 = (δ : ℤ) ^ 3 := by
    rw [segreCoeff_succ_rec 3 M hM0 3 (by omega)]
    have hIcc : Finset.Icc 1 (min 3 3) = {1, 2, 3} := by decide
    rw [hIcc]; simp [hSM0, hSM1, hSM2, M]
  have hSM4 : segreCoeff 3 M 4 = 0 := by
    rw [segreCoeff_succ_rec 3 M hM0 4 (by omega)]
    have hIcc : Finset.Icc 1 (min 4 3) = {1, 2, 3} := by decide
    rw [hIcc]; simp [hSM1, hSM2, hSM3, M]
  have hSM5 : segreCoeff 3 M 5 = 0 := by
    rw [segreCoeff_succ_rec 3 M hM0 5 (by omega)]
    have hIcc : Finset.Icc 1 (min 5 3) = {1, 2, 3} := by decide
    rw [hIcc]; simp [hSM2, hSM3, hSM4, M]
  have hS_nn : ∀ k ≤ 5, 0 ≤ segreCoeff 3 N k ∧ 0 ≤ segreCoeff 3 M k := by
    intro k hk
    interval_cases k
    · exact ⟨by omega, by omega⟩
    · exact ⟨by rw [hSN1]; positivity, by omega⟩
    · exact ⟨by rw [hSN2]; positivity, by omega⟩
    · exact ⟨by rw [hSN3]; positivity, by rw [hSM3]; positivity⟩
    · exact ⟨by rw [hSN4]; positivity, by omega⟩
    · exact ⟨by omega, by omega⟩
  refine ⟨hdual, hNM_nn, ⟨hSN0, hSN1, hSN2, hSN3, hSN4, hSN5⟩,
          ⟨hSM0, hSM1, hSM2, hSM3, hSM4, hSM5⟩, hS_nn, ?_⟩
  dsimp only
  set z₀ : ℂ := ((3 : ℂ) + Complex.I * Real.sqrt 3) / 2 * (δ : ℂ)
  have hsq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  constructor
  · unfold revChernPoly
    simp [Finset.sum_range_succ, N, z₀]
    ring_nf
    rw [Complex.I_sq]
    have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := hsq
    have hsq3' : (Real.sqrt 3 : ℂ) ^ 3 = 3 * (Real.sqrt 3 : ℂ) := by
      rw [pow_succ, hsq3, mul_comm]
    have hI3 : Complex.I ^ 3 = -Complex.I := by
      rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, Complex.I_sq, pow_one]; ring
    rw [hsq3, hsq3', hI3]
    ring
  · have hnorm_sq : ‖z₀‖ ^ 2 = (Real.sqrt 3 * (δ : ℝ)) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]
      have hre : z₀.re = 3 / 2 * (δ : ℝ) := by
        simp [z₀, Complex.mul_re, Complex.div_ofNat_re, Complex.add_re]
      have him : z₀.im = Real.sqrt 3 / 2 * (δ : ℝ) := by
        simp [z₀, Complex.mul_im, Complex.div_ofNat_im, Complex.add_im]
      rw [Complex.normSq_apply, hre, him]
      have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith [h3]
    have hnonneg : 0 ≤ Real.sqrt 3 * (δ : ℝ) := by positivity
    nlinarith [norm_nonneg z₀, hnorm_sq, hnonneg]

/-- **Proposition 2.4(a) (`prop:sharpness`, Part 2: sharpness at `t₁ = 4, m = 4, p = 11`):**
For `t₁ = 4, m = 4, p = 11` (`δ = 10`), the integer dual Chern pair
`c_F(t) = 1 + 36 t + 490 t²` and `c_G(t) = 1 + 4 t + 10 t² + 3000 t³ + 23000 t⁴`
satisfies `DualChernRel 4 10 N M`, has strictly positive Segre sequences
`S_{0..4}(F) = (1, 36, 806, 11376, 14596)` and `S_{0..4}(G) = (1, 4, 6, 2984, 876)`,
and `P_rec(u)` has complex root `u₀ = -19 + i √166` with `‖u₀‖^2 = 527 > 484 = (2 * 11)^2`. -/
theorem sharpness_t4_p11 :
    let N : ℕ → ℤ := fun r => if r = 0 then 1 else if r = 1 then 36 else if r = 2 then 490 else 0
    let M : ℕ → ℤ := fun r => if r = 0 then 1 else if r = 1 then 4 else if r = 2 then 10 else if r = 3 then 3000 else if r = 4 then 23000 else 0
    DualChernRel 4 10 N M ∧
    (segreCoeff 4 N 0 = 1 ∧ segreCoeff 4 N 1 = 36 ∧ segreCoeff 4 N 2 = 806 ∧
     segreCoeff 4 N 3 = 11376 ∧ segreCoeff 4 N 4 = 14596) ∧
    (segreCoeff 4 M 0 = 1 ∧ segreCoeff 4 M 1 = 4 ∧ segreCoeff 4 M 2 = 6 ∧
     segreCoeff 4 M 3 = 2984 ∧ segreCoeff 4 M 4 = 876) ∧
    (∀ k ≤ 4, 0 < segreCoeff 4 N k ∧ 0 < segreCoeff 4 M k) ∧
    (let u₀ : ℂ := (-19 : ℂ) + Complex.I * Real.sqrt 166
     Polynomial.eval u₀ ((recChernPoly 4 N).map (Int.castRingHom ℂ)) = 0 ∧
     ‖u₀‖ ^ 2 = 527 ∧ (484 : ℝ) < ‖u₀‖ ^ 2) := by
  intro N M
  have hN0 : N 0 = 1 := rfl
  have hM0 : M 0 = 1 := rfl
  have hdual : DualChernRel 4 10 N M := by
    unfold DualChernRel chernPolyNeg
    simp [Finset.sum_range_succ, N, M]
    ring
  have hSN0 : segreCoeff 4 N 0 = 1 := segreCoeff_zero 4 N hN0
  have hSN1 : segreCoeff 4 N 1 = 36 := by
    rw [segreCoeff_succ_rec 4 N hN0 1 (by omega)]
    have hIcc : Finset.Icc 1 (min 1 4) = {1} := by decide
    rw [hIcc]; simp [hSN0, N]
  have hSN2 : segreCoeff 4 N 2 = 806 := by
    rw [segreCoeff_succ_rec 4 N hN0 2 (by omega)]
    have hIcc : Finset.Icc 1 (min 2 4) = {1, 2} := by decide
    rw [hIcc]; simp [hSN0, hSN1, N]
  have hSN3 : segreCoeff 4 N 3 = 11376 := by
    rw [segreCoeff_succ_rec 4 N hN0 3 (by omega)]
    have hIcc : Finset.Icc 1 (min 3 4) = {1, 2, 3} := by decide
    rw [hIcc]; simp [hSN0, hSN1, hSN2, N]
  have hSN4 : segreCoeff 4 N 4 = 14596 := by
    rw [segreCoeff_succ_rec 4 N hN0 4 (by omega)]
    have hIcc : Finset.Icc 1 (min 4 4) = {1, 2, 3, 4} := by decide
    rw [hIcc]; simp [hSN0, hSN1, hSN2, hSN3, N]
  have hSM0 : segreCoeff 4 M 0 = 1 := segreCoeff_zero 4 M hM0
  have hSM1 : segreCoeff 4 M 1 = 4 := by
    rw [segreCoeff_succ_rec 4 M hM0 1 (by omega)]
    have hIcc : Finset.Icc 1 (min 1 4) = {1} := by decide
    rw [hIcc]; simp [hSM0, M]
  have hSM2 : segreCoeff 4 M 2 = 6 := by
    rw [segreCoeff_succ_rec 4 M hM0 2 (by omega)]
    have hIcc : Finset.Icc 1 (min 2 4) = {1, 2} := by decide
    rw [hIcc]; simp [hSM0, hSM1, M]
  have hSM3 : segreCoeff 4 M 3 = 2984 := by
    rw [segreCoeff_succ_rec 4 M hM0 3 (by omega)]
    have hIcc : Finset.Icc 1 (min 3 4) = {1, 2, 3} := by decide
    rw [hIcc]; simp [hSM0, hSM1, hSM2, M]
  have hSM4 : segreCoeff 4 M 4 = 876 := by
    rw [segreCoeff_succ_rec 4 M hM0 4 (by omega)]
    have hIcc : Finset.Icc 1 (min 4 4) = {1, 2, 3, 4} := by decide
    rw [hIcc]; simp [hSM0, hSM1, hSM2, hSM3, M]
  have hpos : ∀ k ≤ 4, 0 < segreCoeff 4 N k ∧ 0 < segreCoeff 4 M k := by
    intro k hk
    interval_cases k <;> omega
  refine ⟨hdual, ⟨hSN0, hSN1, hSN2, hSN3, hSN4⟩, ⟨hSM0, hSM1, hSM2, hSM3, hSM4⟩, hpos, ?_⟩
  dsimp only
  set u₀ : ℂ := (-19 : ℂ) + Complex.I * Real.sqrt 166
  have hsq : (Real.sqrt 166 : ℂ) ^ 2 = 166 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  have hnorm_sq : ‖u₀‖ ^ 2 = 527 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [u₀, Complex.add_re, Complex.neg_re, Complex.re_ofNat, Complex.mul_re, Complex.I_re,
      Complex.ofReal_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero,
      Complex.add_im, Complex.neg_im, Complex.im_ofNat, neg_zero, Complex.mul_im, one_mul,
      zero_add]
    have h166 : (Real.sqrt 166) ^ 2 = 166 := Real.sq_sqrt (by norm_num)
    nlinarith [h166]
  refine ⟨?_, hnorm_sq, by linarith⟩
  unfold recChernPoly
  simp [Finset.sum_range_succ, N, u₀]
  -- `(u₀ + 1)^2 * ((u₀ + 1)^2 + 36 (u₀ + 1) + 490) = 0` because `(u₀ + 1)^2 + 36(u₀ + 1) + 490 = 0`
  have hquad : ((-19 : ℂ) + Complex.I * Real.sqrt 166 + 1) ^ 2 +
      36 * ((-19 : ℂ) + Complex.I * Real.sqrt 166 + 1) + 490 = 0 := by
    ring_nf
    rw [Complex.I_sq, hsq]
    ring
  linear_combination ((-19 : ℂ) + Complex.I * Real.sqrt 166 + 1) ^ 2 * hquad

/-- **Proposition 2.4(b) (`prop:sharpness`, Part 1: Toeplitz rank-drop locus):**
Over any field `k` and any `t₁ ≥ 2`, the `(2 t₁ - 1) × t₁` linear Toeplitz matrix
`Φ_{t₁}(x)` is injective if and only if `x ≠ 0` (so on `ℙ^{t₁}_k` with homogeneous coordinates
`[x₀ : ⋯ : x_{t₁}]`, `Φ_{t₁}` drops rank precisely at the single point `P = [0 : ⋯ : 0 : 1]`). -/
theorem sharpness_toeplitz_injective_iff {k : Type*} [Field k] (t₁ : ℕ) (ht : 2 ≤ t₁)
    (x : Fin t₁ → k) :
    Function.Injective (Matrix.mulVec (toeplitzMatrix t₁ x)) ↔ ∃ r : Fin t₁, x r ≠ 0 := by
  let p_x : Polynomial k := ∑ r : Fin t₁, Polynomial.C (x r) * Polynomial.X ^ r.1
  have hcoeff_mul : ∀ (a : Fin t₁ → k) (i : Fin (2 * t₁ - 1)),
      Matrix.mulVec (toeplitzMatrix t₁ x) a i =
        (p_x * ∑ j : Fin t₁, Polynomial.C (a j) * Polynomial.X ^ j.1).coeff i.1 := by
    intro a i
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum, poly_coeff_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [toeplitzMatrix, Matrix.of_apply, p_x, Finset.sum_mul, poly_coeff_sum]
    by_cases h : j.1 ≤ i.1 ∧ i.1 - j.1 < t₁
    · rw [dif_pos h, Finset.sum_eq_single ⟨i.1 - j.1, h.2⟩]
      · have hmul :
            Polynomial.C (x ⟨i.1 - j.1, h.2⟩) * Polynomial.X ^ (i.1 - j.1) *
              (Polynomial.C (a j) * Polynomial.X ^ j.1) =
            Polynomial.C (x ⟨i.1 - j.1, h.2⟩ * a j) * Polynomial.X ^ i.1 := by
          rw [map_mul]
          calc
            Polynomial.C (x ⟨i.1 - j.1, h.2⟩) * Polynomial.X ^ (i.1 - j.1) *
                (Polynomial.C (a j) * Polynomial.X ^ j.1)
              = Polynomial.C (x ⟨i.1 - j.1, h.2⟩) * Polynomial.C (a j) *
                  (Polynomial.X ^ (i.1 - j.1) * Polynomial.X ^ j.1) := by ring
            _ = Polynomial.C (x ⟨i.1 - j.1, h.2⟩) * Polynomial.C (a j) * Polynomial.X ^ i.1 := by
                rw [← pow_add, Nat.sub_add_cancel h.1]
        rw [hmul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
      · intro r _ hr
        have hne : i.1 ≠ r.1 + j.1 := by
          intro heq
          apply hr
          apply Fin.ext; dsimp only; omega
        have hmul :
            Polynomial.C (x r) * Polynomial.X ^ r.1 * (Polynomial.C (a j) * Polynomial.X ^ j.1) =
            Polynomial.C (x r * a j) * Polynomial.X ^ (r.1 + j.1) := by
          rw [map_mul, pow_add]; ring
        rw [hmul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hne, mul_zero]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    · rw [dif_neg h, zero_mul]
      symm
      apply Finset.sum_eq_zero
      intro r _
      have hne : i.1 ≠ r.1 + j.1 := by
        intro heq
        exact h ⟨by omega, by omega⟩
      have hmul :
          Polynomial.C (x r) * Polynomial.X ^ r.1 * (Polynomial.C (a j) * Polynomial.X ^ j.1) =
          Polynomial.C (x r * a j) * Polynomial.X ^ (r.1 + j.1) := by
        rw [map_mul, pow_add]; ring
      rw [hmul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hne, mul_zero]
  constructor
  · intro hinj
    by_contra hzero
    push_neg at hzero
    have h0 : toeplitzMatrix t₁ x = 0 := by
      ext i j
      simp only [toeplitzMatrix, Matrix.of_apply, Matrix.zero_apply]
      split_ifs with h
      · exact hzero _
      · rfl
    have heq := hinj (a₁ := fun _ => (1 : k)) (a₂ := fun _ => 0) (by simp [h0])
    have h10 := congrFun heq ⟨0, by omega⟩
    exact one_ne_zero h10
  · rintro ⟨r₀, hr₀⟩ a b hab
    have hpx_ne : p_x ≠ 0 := by
      intro h0
      have hc := congrArg (fun q => q.coeff r₀.1) h0
      simp only [p_x, poly_coeff_sum, Polynomial.coeff_zero] at hc
      rw [Finset.sum_eq_single r₀] at hc
      · simp at hc; exact hr₀ hc
      · intro r _ hr
        have hne : r₀.1 ≠ r.1 := fun h => hr (Fin.ext h.symm)
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
      · intro h; exact absurd (Finset.mem_univ r₀) h
    let pa : Polynomial k := ∑ j : Fin t₁, Polynomial.C (a j) * Polynomial.X ^ j.1
    let pb : Polynomial k := ∑ j : Fin t₁, Polynomial.C (b j) * Polynomial.X ^ j.1
    have hprod_eq : p_x * pa = p_x * pb := by
      ext d
      by_cases hd : d < 2 * t₁ - 1
      · have hi := congrFun hab ⟨d, hd⟩
        rw [hcoeff_mul a ⟨d, hd⟩, hcoeff_mul b ⟨d, hd⟩] at hi
        exact hi
      · -- Both `p_x * pa` and `p_x * pb` have degree `< 2 * t₁ - 1`
        have hcoeff_high : ∀ (c : Fin t₁ → k),
            (p_x * ∑ j : Fin t₁, Polynomial.C (c j) * Polynomial.X ^ j.1).coeff d = 0 := by
          intro c
          rw [Finset.mul_sum, poly_coeff_sum]
          apply Finset.sum_eq_zero; intro j _
          simp only [p_x, Finset.sum_mul, poly_coeff_sum]
          apply Finset.sum_eq_zero; intro r _
          have hmul :
              Polynomial.C (x r) * Polynomial.X ^ r.1 * (Polynomial.C (c j) * Polynomial.X ^ j.1) =
              Polynomial.C (x r * c j) * Polynomial.X ^ (r.1 + j.1) := by
            rw [map_mul, pow_add]; ring
          have hne : d ≠ r.1 + j.1 := by omega
          rw [hmul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hne, mul_zero]
        rw [hcoeff_high a, hcoeff_high b]
    have hpab : pa = pb := mul_left_cancel₀ hpx_ne hprod_eq
    funext j
    have hc := congrArg (fun q => q.coeff j.1) hpab
    have hpa : pa.coeff j.1 = a j := by
      simp only [pa, poly_coeff_sum]
      rw [Finset.sum_eq_single j]
      · simp
      · intro s _ hs
        have hne : j.1 ≠ s.1 := fun h => hs (Fin.ext h.symm)
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hpb : pb.coeff j.1 = b j := by
      simp only [pb, poly_coeff_sum]
      rw [Finset.sum_eq_single j]
      · simp
      · intro s _ hs
        have hne : j.1 ≠ s.1 := fun h => hs (Fin.ext h.symm)
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hpa, hpb] at hc
    exact hc

/-- **Proposition 2.4(b) (`prop:sharpness`, Part 2: blowup Chow intersection & even-`t₁` failure):**
For any `t₁ ≥ 2`, the blowup intersection numbers
`N_r = C(t₁, r) * blowupInt t₁ ((H - E)^r * H^{t₁ - r})` satisfy `N_r = C(t₁, r)` for
`0 ≤ r ≤ t₁ - 1` and `N_{t₁} = 0`, so `P(z) = ∑_{r=0}^{t₁} N_r z^{t₁ - r} = (z + 1)^{t₁} - 1`.
Consequently, for every even `t₁ ≥ 2`, the dual Chern number `M_{t₁} = (-1)^{t₁} P(-1) = -1 < 0`,
`P(-2) = 0`, and `P_F(2) = 0`. -/
theorem sharpness_blowup_ring (t₁ : ℕ) (ht : 2 ≤ t₁) :
    let H : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0
    let E : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 1
    let N : ℕ → ℤ := fun r => (Nat.choose t₁ r : ℤ) * blowupInt t₁ ((H - E) ^ r * H ^ (t₁ - r))
    let P : Polynomial ℤ := ∑ r ∈ Finset.range (t₁ + 1), Polynomial.C (N r) * Polynomial.X ^ (t₁ - r)
    (∀ r < t₁, N r = (Nat.choose t₁ r : ℤ)) ∧
    N t₁ = 0 ∧
    P = (Polynomial.X + 1) ^ t₁ - 1 ∧
    (Even t₁ →
      (-1 : ℤ) ^ t₁ * Polynomial.eval (-1) P = -1 ∧
      Polynomial.eval (-2) P = 0 ∧
      Polynomial.eval 2 (revChernPoly t₁ N) = 0) := by
  intro H E N P
  have hHE_coeff : ∀ (r : ℕ), r ≤ t₁ →
      blowupInt t₁ ((H - E) ^ r * H ^ (t₁ - r)) = if r < t₁ then 1 else 0 := by
    intro r hr
    rw [sub_eq_add_neg, add_pow, Finset.sum_mul, map_sum]
    have hterm : ∀ j ∈ Finset.range (r + 1),
        blowupInt t₁ (H ^ j * (-E) ^ (r - j) * (Nat.choose r j : MvPolynomial (Fin 2) ℤ) *
            H ^ (t₁ - r)) =
        if j = r then 1 else if j = 0 ∧ r = t₁ then (-1 : ℤ) ^ t₁ * (-1 : ℤ) ^ (t₁ - 1) else 0 := by
      intro j hj
      have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hmon :
          H ^ j * (-E) ^ (r - j) * (Nat.choose r j : MvPolynomial (Fin 2) ℤ) * H ^ (t₁ - r) =
            (((-1 : ℤ) ^ (r - j) * (Nat.choose r j : ℤ)) : ℤ) •
              MvPolynomial.monomial (Finsupp.single 0 (j + (t₁ - r)) + Finsupp.single 1 (r - j)) 1 := by
        rw [neg_eq_neg_one_mul E, mul_pow,
            show (Nat.choose r j : MvPolynomial (Fin 2) ℤ) = MvPolynomial.C (Nat.choose r j : ℤ) by simp,
            show (-1 : MvPolynomial (Fin 2) ℤ) ^ (r - j) = MvPolynomial.C ((-1 : ℤ) ^ (r - j)) by simp]
        calc
          H ^ j * (MvPolynomial.C ((-1 : ℤ) ^ (r - j)) * E ^ (r - j)) *
              MvPolynomial.C (Nat.choose r j : ℤ) * H ^ (t₁ - r)
            = MvPolynomial.C ((-1 : ℤ) ^ (r - j) * (Nat.choose r j : ℤ)) *
                (H ^ (j + (t₁ - r)) * E ^ (r - j)) := by
                rw [map_mul, pow_add]; ring
          _ = (((-1 : ℤ) ^ (r - j) * (Nat.choose r j : ℤ)) : ℤ) •
                MvPolynomial.monomial (Finsupp.single 0 (j + (t₁ - r)) + Finsupp.single 1 (r - j)) 1 := by
                simp only [H, E, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul,
                  mul_one, Algebra.smul_def, MvPolynomial.algebraMap_eq]
      rw [hmon, map_smul]
      simp only [blowupInt, LinearMap.add_apply, LinearMap.smul_apply, MvPolynomial.lcoeff_apply,
        MvPolynomial.coeff_monomial, smul_eq_mul]
      have h0eq : (Finsupp.single (0 : Fin 2) t₁ =
          Finsupp.single (0 : Fin 2) (j + (t₁ - r)) + Finsupp.single 1 (r - j)) ↔ j = r := by
        constructor
        · intro h
          have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
          simp at h1; omega
        · intro h; rw [h]
          have hadd : r + (t₁ - r) = t₁ := Nat.add_sub_cancel' hr
          simp [hadd]
      have h1eq : (Finsupp.single (1 : Fin 2) t₁ =
          Finsupp.single (0 : Fin 2) (j + (t₁ - r)) + Finsupp.single 1 (r - j)) ↔ (j = 0 ∧ r = t₁) := by
        constructor
        · intro h
          have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
          have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
          simp at h0 h1; omega
        · rintro ⟨rfl, rfl⟩
          simp
      by_cases h1 : j = r
      · subst h1
        have hnot : ¬ (j = 0 ∧ j = t₁) := by omega
        rw [if_pos rfl, if_pos (h0eq.mpr rfl), if_neg (mt h1eq.mp hnot)]
        simp
      · rw [if_neg h1, if_neg (mt h0eq.mp h1)]
        by_cases h2 : j = 0 ∧ r = t₁
        · rw [if_pos h2, if_pos (h1eq.mpr h2)]
          rcases h2 with ⟨rfl, rfl⟩
          simp
        · rw [if_neg h2, if_neg (mt h1eq.mp h2)]
          simp
    rw [Finset.sum_congr rfl hterm]
    by_cases hlt : r < t₁
    · rw [if_pos hlt, Finset.sum_eq_single r]
      · simp
      · intro j _ hj
        have hnot : ¬ (j = 0 ∧ r = t₁) := by omega
        simp [hj, hnot]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self r)) h
    · have hrt : r = t₁ := by omega
      subst r
      rw [if_neg hlt]
      have hsplit :
          (∑ j ∈ Finset.range (t₁ + 1),
            if j = t₁ then (1 : ℤ) else if j = 0 ∧ t₁ = t₁ then (-1 : ℤ) ^ t₁ * (-1 : ℤ) ^ (t₁ - 1) else 0) =
          1 + (-1 : ℤ) ^ t₁ * (-1 : ℤ) ^ (t₁ - 1) := by
        rw [Finset.sum_range_succ, if_pos rfl, Finset.sum_eq_single 0]
        · have hne0 : (0 : ℕ) ≠ t₁ := by omega
          simp [hne0]; ring
        · intro j hj hj0
          have hjlt := Finset.mem_range.mp hj
          simp [Nat.ne_of_lt hjlt, hj0]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      rw [hsplit, ← pow_add]
      have hodd : (-1 : ℤ) ^ (t₁ + (t₁ - 1)) = -1 := by
        have h2 : t₁ + (t₁ - 1) = 2 * (t₁ - 1) + 1 := by omega
        rw [h2, pow_succ, pow_mul]
        norm_num
      rw [hodd]; ring
  have hNr : ∀ r < t₁, N r = (Nat.choose t₁ r : ℤ) := by
    intro r hr
    simp only [N, hHE_coeff r (le_of_lt hr), if_pos hr, mul_one]
  have hNt : N t₁ = 0 := by
    simp only [N, hHE_coeff t₁ (le_refl t₁), lt_irrefl, ↓reduceIte, mul_zero]
  have hP : P = (Polynomial.X + 1) ^ t₁ - 1 := by
    have hbin : (Polynomial.X + 1 : Polynomial ℤ) ^ t₁ =
        ∑ r ∈ Finset.range (t₁ + 1), Polynomial.C (Nat.choose t₁ r : ℤ) * Polynomial.X ^ (t₁ - r) := by
      rw [add_pow]
      refine Finset.sum_nbij (fun j => t₁ - j) ?_ ?_ ?_ ?_
      · intro j hj; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
      · intro j₁ hj₁ j₂ hj₂ h
        dsimp only at h
        have h1 := Finset.mem_range.mp hj₁
        have h2 := Finset.mem_range.mp hj₂
        omega
      · intro r hr
        refine ⟨t₁ - r, Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega), ?_⟩
        dsimp only; have := Finset.mem_range.mp hr; omega
      · intro j hj
        have hjt : j ≤ t₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [one_pow, mul_one, show t₁ - (t₁ - j) = j by omega, Nat.choose_symm hjt]
        simp [mul_comm]
    rw [hbin]
    simp only [P, Finset.sum_range_succ, hNt, map_zero, zero_mul, add_zero,
      Nat.choose_self, Nat.cast_one, tsub_self, pow_zero, map_one, one_mul, add_sub_cancel_right]
    apply Finset.sum_congr rfl
    intro r hr
    rw [hNr r (Finset.mem_range.mp hr)]
  refine ⟨hNr, hNt, hP, ?_⟩
  intro heven
  have hneg1_pow : (-1 : ℤ) ^ t₁ = 1 := heven.neg_one_pow
  refine ⟨?_, ?_, ?_⟩
  · rw [hP]
    simp [hneg1_pow, zero_pow (by omega : t₁ ≠ 0)]
  · rw [hP]
    simp [show (-2 : ℤ) + 1 = -1 by ring, hneg1_pow]
  · -- `P_F(2) = (-1)^{t₁} P(-2) = 0`
    have hPF : Polynomial.eval 2 (revChernPoly t₁ N) = (-1 : ℤ) ^ t₁ * Polynomial.eval (-2) P := by
      unfold revChernPoly
      simp only [P, poly_eval_sum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      have hrt : r ≤ t₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hsign : (-1 : ℤ) ^ t₁ * (-2 : ℤ) ^ (t₁ - r) = (-1 : ℤ) ^ r * (2 : ℤ) ^ (t₁ - r) := by
        rw [show (-2 : ℤ) = (-1 : ℤ) * 2 by ring, mul_pow, ← mul_assoc, ← pow_add]
        have hsum : t₁ + (t₁ - r) = 2 * (t₁ - r) + r := by omega
        rw [hsum, pow_add, pow_mul]
        norm_num
      calc
        (-1 : ℤ) ^ r * N r * 2 ^ (t₁ - r) = N r * ((-1 : ℤ) ^ r * 2 ^ (t₁ - r)) := by ring
        _ = N r * ((-1 : ℤ) ^ t₁ * (-2 : ℤ) ^ (t₁ - r)) := by rw [hsign]
        _ = (-1 : ℤ) ^ t₁ * (N r * (-2 : ℤ) ^ (t₁ - r)) := by ring
    rw [hPF, hP]
    simp [show (-2 : ℤ) + 1 = -1 by ring, hneg1_pow]

end CarlssonSegre
