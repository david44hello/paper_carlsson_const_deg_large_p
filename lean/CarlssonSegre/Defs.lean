-- Copyright (C) Dave Goel 2026--now. All rights reserved. See LICENSE.
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution

@[expose] public section
noncomputable section

namespace CarlssonSegre

/-! # Core Definitions for Constant-Degree and Large-Prime Cases of Carlsson's Rank Conjecture

All definitions used by the compared main statements live in this single file.
-/

/-! ## Section 2: Chern polynomials, dual Segre series, hook Schur polynomials, and Pringsheim radii -/

/-- The Chern polynomial `c_F(t) = ∑_{r=0}^{t₁} c_r t^r ∈ ℤ[t]`. -/
def chernPoly (t₁ : ℕ) (c : ℕ → ℤ) : Polynomial ℤ :=
  ∑ r ∈ Finset.range (t₁ + 1), Polynomial.C (c r) * Polynomial.X ^ r

/-- The alternating Chern polynomial `c_F(-t) = ∑_{r=0}^{t₁} (-1)^r c_r t^r ∈ ℤ[t]`. -/
def chernPolyNeg (t₁ : ℕ) (c : ℕ → ℤ) : Polynomial ℤ :=
  ∑ r ∈ Finset.range (t₁ + 1), Polynomial.C ((-1 : ℤ) ^ r * c r) * Polynomial.X ^ r

/-- The Chern polynomial as a formal power series `c_F(x) ∈ ℤ[[x]]`. -/
def chernSeries (t₁ : ℕ) (c : ℕ → ℤ) : PowerSeries ℤ :=
  ∑ r ∈ Finset.range (t₁ + 1), PowerSeries.C (c r) * PowerSeries.X ^ r

/-- The alternating Chern power series `c_F(-x) ∈ ℤ[[x]]`. -/
def chernSeriesNeg (t₁ : ℕ) (c : ℕ → ℤ) : PowerSeries ℤ :=
  ∑ r ∈ Finset.range (t₁ + 1), PowerSeries.C ((-1 : ℤ) ^ r * c r) * PowerSeries.X ^ r

/-- The inverse power series `(1 - δ x)^{-1} ∈ ℤ[[x]]`. -/
def invOneSubDelta (δ : ℕ) : PowerSeries ℤ :=
  PowerSeries.invOfUnit (1 - PowerSeries.C (δ : ℤ) * PowerSeries.X) 1

/-- The formal ratio `x / (1 - δ x) ∈ ℤ[[x]]`. -/
def xDivOneSubDelta (δ : ℕ) : PowerSeries ℤ :=
  PowerSeries.X * invOneSubDelta δ

/-- The signed Segre power series `c_F(-x)^{-1} = ∑_{k ≥ 0} S_k(F) x^k ∈ ℤ[[x]]`
(valid whenever `c 0 = 1`). -/
def segreSeries (t₁ : ℕ) (c : ℕ → ℤ) : PowerSeries ℤ :=
  PowerSeries.invOfUnit (chernSeriesNeg t₁ c) 1

/-- The `k`-th signed Segre number `S_k(F) = [x^k] c_F(-x)^{-1} ∈ ℤ`. -/
def segreCoeff (t₁ : ℕ) (c : ℕ → ℤ) (k : ℕ) : ℤ :=
  PowerSeries.coeff k (segreSeries t₁ c)

/-- Dual-bundle Chern polynomial relation for a rank-`t₁` dual pair `G = F^∨(δ)`:
`c_F(-t) = ∑_{r=0}^{t₁} M_r t^r (1 - δ t)^{t₁ - r}` in `ℤ[t]`,
equivalently `c_F(-x) = (1 - δ x)^{t₁} c_G(x / (1 - δ x))` in `ℤ[[x]]`. -/
def DualChernRel (t₁ δ : ℕ) (N M : ℕ → ℤ) : Prop :=
  chernPolyNeg t₁ N =
    ∑ r ∈ Finset.range (t₁ + 1),
      Polynomial.C (M r) * Polynomial.X ^ r * (1 - Polynomial.C (δ : ℤ) * Polynomial.X) ^ (t₁ - r)

/-- Complex Chern polynomial constructed from formal Chern roots `α : Fin t₁ → ℂ`:
`∏_{i=1}^{t₁} (1 + α_i t) ∈ ℂ[t]`. -/
def chernPolyFromRoots {t₁ : ℕ} (α : Fin t₁ → ℂ) : Polynomial ℂ :=
  ∏ i : Fin t₁, (1 + Polynomial.C (α i) * Polynomial.X)

/-- The reversed Chern polynomial `P_F(z) = ∑_{r=0}^{t₁} (-1)^r N_r z^{t₁ - r} ∈ ℤ[z]`. -/
def revChernPoly (t₁ : ℕ) (N : ℕ → ℤ) : Polynomial ℤ :=
  ∑ r ∈ Finset.range (t₁ + 1), Polynomial.C ((-1 : ℤ) ^ r * N r) * Polynomial.X ^ (t₁ - r)

/-- The shifted reciprocal Chern polynomial
`P_rec(u) = ∑_{r=0}^{t₁} N_r (u + 1)^{t₁ - r} ∈ ℤ[u]` (satisfying `P_rec(u) = (-1)^{t₁} P_F(-u - 1)`). -/
def recChernPoly (t₁ : ℕ) (N : ℕ → ℤ) : Polynomial ℤ :=
  ∑ r ∈ Finset.range (t₁ + 1), Polynomial.C (N r) * (Polynomial.X + 1) ^ (t₁ - r)

/-- The twisted Chern polynomial `c(E₁^∨(1))(H₁) = ∑_{r=0}^{t₁} N_r H₁^r (1 + H₁)^{t₁ - r} ∈ ℤ[H₁]`. -/
def twistedChernPoly (t₁ : ℕ) (N : ℕ → ℤ) : Polynomial ℤ :=
  ∑ r ∈ Finset.range (t₁ + 1),
    Polynomial.C (N r) * Polynomial.X ^ r * (1 + Polynomial.X) ^ (t₁ - r)

/-- The degree-`m` truncated Segre multiplier polynomial
`Q_m(z) = ∑_{k=0}^{m} S_k(F) z^{m - k} ∈ ℤ[z]`. -/
def truncSegrePoly (t₁ m : ℕ) (N : ℕ → ℤ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (m + 1), Polynomial.C (segreCoeff t₁ N k) * Polynomial.X ^ (m - k)

/-- The `j`-th lacunary hook coefficient
`H_{m,j}(F) = ∑_{r=j}^{t₁} (-1)^{r-j} N_r S_{m+j-r}(F) ∈ ℤ`. -/
def hookCoeff (t₁ m : ℕ) (N : ℕ → ℤ) (j : ℕ) : ℤ :=
  ∑ r ∈ Finset.Icc j t₁, (-1 : ℤ) ^ (r - j) * N r * segreCoeff t₁ N (m + j - r)

/-- Elementary symmetric sum `e_r(α_1, ..., α_{t₁}) ∈ ℂ` summed over `r`-element subsets of `Fin t₁`. -/
def elemSymm {t₁ : ℕ} (r : ℕ) (α : Fin t₁ → ℂ) : ℂ :=
  ∑ s ∈ (Finset.univ : Finset (Fin t₁)).powersetCard r, ∏ i ∈ s, α i

/-- Complete homogeneous symmetric sum `h_k(α_1, ..., α_{t₁}) ∈ ℂ` summed over weakly increasing
`k`-tuples in `Fin t₁`. -/
def completeHomog {t₁ : ℕ} (k : ℕ) (α : Fin t₁ → ℂ) : ℂ :=
  ∑ f : {f : Fin k → Fin t₁ // Monotone f}, ∏ i : Fin k, α (f.1 i)

/-- Semistandard Young tableaux of hook shape `(a, 1^b)` with entries in `Fin t₁`:
a weakly increasing arm `arm : Fin a → Fin t₁` (with `a ≥ 1`) and a strictly increasing leg
`leg : Fin b → Fin t₁` whose entries are all strictly greater than the corner `arm 0`. -/
structure HookSSYT (t₁ a b : ℕ) where
  arm : Fin a → Fin t₁
  leg : Fin b → Fin t₁
  arm_mono : Monotone arm
  leg_strictMono : StrictMono leg
  corner_lt_leg : ∀ (ha : 0 < a) (j : Fin b), arm ⟨0, ha⟩ < leg j

instance instFintypeHookSSYT (t₁ a b : ℕ) : Fintype (HookSSYT t₁ a b) :=
  Fintype.ofEquiv
    { p : (Fin a → Fin t₁) × (Fin b → Fin t₁) //
        Monotone p.1 ∧ StrictMono p.2 ∧ ∀ (ha : 0 < a) (j : Fin b), p.1 ⟨0, ha⟩ < p.2 j }
    { toFun := fun ⟨⟨arm, leg⟩, h1, h2, h3⟩ => ⟨arm, leg, h1, h2, h3⟩
      invFun := fun T => ⟨⟨T.arm, T.leg⟩, T.arm_mono, T.leg_strictMono, T.corner_lt_leg⟩
      left_inv := fun ⟨⟨_, _⟩, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _⟩ => rfl }

/-- The hook Schur polynomial `s_{(a, 1^b)}(α_1, ..., α_{t₁}) ∈ ℂ` defined by summing the weight
over all semistandard Young tableaux of hook shape `(a, 1^b)` (for `a ≥ 1`; `0` for `a = 0, b ≥ 1`). -/
def hookSchur {t₁ : ℕ} (a b : ℕ) (α : Fin t₁ → ℂ) : ℂ :=
  if a = 0 then (if b = 0 then 1 else 0)
  else ∑ T : HookSSYT t₁ a b, (∏ i : Fin a, α (T.arm i)) * (∏ j : Fin b, α (T.leg j))

/-- Abstract finite-`m` Pringsheim confinement radius `R_abs(α)` (`α = m / t₁ ≥ 1`). -/
def R_abs (α : ℝ) : ℝ :=
  if α ≤ 2 then
    ((α + 2) ^ (α + 2) / (4 * α ^ α)) ^ (1 / α)
  else
    (4 * α ^ α / (α - 1) ^ (α - 1)) ^ (1 / α)

/-- Optimal exponential tilt parameter `y*(α) = (√(1 + α²) - 1) / α ∈ (0, 1)` for `α > 0`. -/
def y_star (α : ℝ) : ℝ :=
  (Real.sqrt (1 + α ^ 2) - 1) / α

/-- Sharpened finite-`m` Pringsheim confinement radius `R_sharp(α)` (`α = m / t₁ ≥ 1`). -/
def R_sharp (α : ℝ) : ℝ :=
  ((1 + y_star α) / ((1 - y_star α) * (y_star α) ^ α)) ^ (1 / α)

/-! ## Section 2.4(b): Linear Toeplitz family and blowup Chow intersection functional -/

/-- The `(2 t₁ - 1) × t₁` linear Toeplitz matrix `Φ_{t₁}(x)` with entries `x_{i - j}`
for `0 ≤ i - j < t₁` and `0` otherwise. -/
def toeplitzMatrix {k : Type*} [Zero k] (t₁ : ℕ) (x : Fin t₁ → k) :
    Matrix (Fin (2 * t₁ - 1)) (Fin t₁) k :=
  Matrix.of fun i j =>
    if h : j.1 ≤ i.1 ∧ i.1 - j.1 < t₁ then x ⟨i.1 - j.1, h.2⟩ else 0

/-- The blowup Chow-ring top-degree intersection functional `∫ : ℤ[H, E] →ₗ[ℤ] ℤ` on
`Bl_P ℙ^{t₁}` encoded by `H^{t₁} ↦ 1`, `E^{t₁} ↦ (-1)^{t₁ - 1}`, and `H^a E^b ↦ 0` otherwise
(Fulton, Example 8.3.9; variable `0` is `H`, variable `1` is `E`). -/
def blowupInt (t₁ : ℕ) : MvPolynomial (Fin 2) ℤ →ₗ[ℤ] ℤ :=
  MvPolynomial.lcoeff ℤ (Finsupp.single 0 t₁) +
    ((-1 : ℤ) ^ (t₁ - 1)) • MvPolynomial.lcoeff ℤ (Finsupp.single 1 t₁)

/-! ## Section 4 & Section 5: Parity-Euler total norm rank, small-rank profiles, and σ-transfer -/

/-- Euler characteristic `χ(M) = ∑_j (-1)^j dim_k M^j` of a finite graded dimension vector. -/
def eulerChar {N : ℕ} (dims : Fin N → ℕ) : ℤ :=
  ∑ j : Fin N, (-1 : ℤ) ^ j.1 * (dims j : ℤ)

/-- Cyclic norm rank `rank_k(T^{p-1})` of a linear endomorphism `T` of a `k`-vector space. -/
def nilpNormRank {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
    (p : ℕ) (T : Module.End k V) : ℕ :=
  Module.finrank k (LinearMap.range (T ^ (p - 1)))

/-- Mixed-parity total-rank lower bound `floor(c)`: `2^c` for `1 ≤ c ≤ 4` and `8c - 16` for `c ≥ 5`. -/
def mixedParityFloor (c : ℕ) : ℕ :=
  if c ≤ 4 then 2 ^ c else 8 * c - 16

/-- Tail helper for `profileFromRanks`: given previous rank `prev` and remaining differential
image ranks `xs`, emits `[prev + x₁, x₁ + x₂, ..., x_k]`. -/
def profileFromRanksGo (prev : ℕ) : List ℕ → List ℕ
  | [] => [prev]
  | x :: xs => (prev + x) :: profileFromRanksGo x xs

/-- Rank profile `(r_0, ..., r_L)` of a minimal exact complex with differential image ranks
`ρ = [ρ_1, ..., ρ_L]`: `r_0 = ρ_1`, `r_k = ρ_k + ρ_{k+1}` (`1 ≤ k < L`), `r_L = ρ_L`. -/
def profileFromRanks : List ℕ → List ℕ
  | [] => []
  | r :: rs => r :: profileFromRanksGo r rs

/-- The `q`-th invariant `r_q + ∑_{j = q+1}^{K} c_j` whose minimum over `q` is `σ(X)`. -/
def sigmaTerm (K : ℕ) (r c : ℕ → ℕ) (q : ℕ) : ℕ :=
  r q + ∑ j ∈ Finset.Ioc q K, c j

end CarlssonSegre
