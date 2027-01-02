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

/-! # Standalone Challenge Statements for Constant-Degree and Large-Prime Cases of Carlsson's Rank Conjecture

This file contains verbatim copies of all shared definitions from `CarlssonSegre/Defs.lean`
together with the 29 standalone compared theorem statements with intentional open proof
placeholders. The solution lives in `CarlssonSegre` (re-exported by `RegistrySolution.lean`).
-/

/-! ## Shared definitions (verbatim from `CarlssonSegre/Defs.lean`) -/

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

/-! ## Compared theorem statements (29 targets in `comparator.json` order) -/

/-- **Lemma 2.1(b) (splitting-principle dual Chern relation):**
For any `t₁, δ : ℕ`, integer Chern sequences `N, M : ℕ → ℤ`, and complex Chern roots
`α : Fin t₁ → ℂ` with `(chernPoly t₁ N).map (Int.castRingHom ℂ) = chernPolyFromRoots α` and
`(chernPoly t₁ M).map (Int.castRingHom ℂ) = chernPolyFromRoots (fun i => (δ : ℂ) - α i)`,
the pair `(N, M)` satisfies both `DualChernRel t₁ δ N M` and `DualChernRel t₁ δ M N`. -/
theorem dualChernRel_from_roots {t₁ δ : ℕ} (N M : ℕ → ℤ) (α : Fin t₁ → ℂ)
    (hN : (chernPoly t₁ N).map (Int.castRingHom ℂ) = chernPolyFromRoots α)
    (hM : (chernPoly t₁ M).map (Int.castRingHom ℂ) =
      chernPolyFromRoots (fun i => (δ : ℂ) - α i)) :
    DualChernRel t₁ δ N M ∧ DualChernRel t₁ δ M N := by sorry

/-- **Lemma 2.1(b) (exact rational Segre duality identity):**
For any `t₁, δ : ℕ` and integer Chern sequences `N, M : ℕ → ℤ` with `N 0 = 1`, `M 0 = 1`,
and `DualChernRel t₁ δ N M`, in `ℤ[[x]]` we have
`(1 - δ x)^{-t₁} = c_G(x / (1 - δ x)) * c_F(-x)^{-1} = c_F(x / (1 - δ x)) * c_G(-x)^{-1}`. -/
theorem segre_duality_identity (t₁ δ : ℕ) (N M : ℕ → ℤ)
    (hN0 : N 0 = 1) (hM0 : M 0 = 1) (hdual : DualChernRel t₁ δ N M) :
    (invOneSubDelta δ) ^ t₁ =
      PowerSeries.subst (xDivOneSubDelta δ) (chernSeries t₁ M) * segreSeries t₁ N ∧
    (invOneSubDelta δ) ^ t₁ =
      PowerSeries.subst (xDivOneSubDelta δ) (chernSeries t₁ N) * segreSeries t₁ M := by sorry

/-- **Lemma 2.1(c) (universal Segre–Chern caps):**
For any `t₁, m, δ : ℕ` with `1 ≤ t₁ ≤ m`, integer Chern sequences `N, M : ℕ → ℤ` with
`N 0 = 1`, `M 0 = 1`, `DualChernRel t₁ δ N M`, `0 ≤ N r` and `0 ≤ M r` for all `r ≤ t₁`,
and `0 ≤ segreCoeff t₁ N k` and `0 ≤ segreCoeff t₁ M k` for all `k ≤ m`, we have
`0 ≤ S_k(F), S_k(G) ≤ C(t₁ + k - 1, k) δ^k` (`k ≤ m`) and
`0 ≤ N_r, M_r ≤ C(t₁ + r - 1, r) δ^r` (`r ≤ t₁`). -/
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
      M r ≤ (Nat.choose (t₁ + r - 1) r : ℤ) * (δ : ℤ) ^ r) := by sorry

/-- **Lemma 2.2 (lacunary truncated-Segre polynomial multiplication):**
For any `t₁, m : ℕ` with `1 ≤ t₁ ≤ m` and `N : ℕ → ℤ` with `N 0 = 1`,
`revChernPoly t₁ N * truncSegrePoly t₁ m N = X^{m + t₁} - ∑_{j=1}^{t₁} (-1)^{j-1} H_{m,j}(F) X^{t₁ - j}`. -/
theorem lacunary_segre_multiplication (t₁ m : ℕ) (ht : 1 ≤ t₁) (hm : t₁ ≤ m)
    (N : ℕ → ℤ) (hN0 : N 0 = 1) :
    revChernPoly t₁ N * truncSegrePoly t₁ m N =
      Polynomial.X ^ (m + t₁) -
        ∑ j ∈ Finset.Icc 1 t₁,
          Polynomial.C ((-1 : ℤ) ^ (j - 1) * hookCoeff t₁ m N j) * Polynomial.X ^ (t₁ - j) := by sorry

/-- **Lemma 2.2 (Pieri's rule for hook Schur polynomials):**
For any `t₁ : ℕ`, `a ≥ 1`, `b ≥ 1`, and `α : Fin t₁ → ℂ`,
`e_b(α) * h_a(α) = s_{(a, 1^b)}(α) + s_{(a+1, 1^{b-1})}(α)`. -/
theorem pieri_hook_schur {t₁ : ℕ} (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (α : Fin t₁ → ℂ) :
    elemSymm b α * completeHomog a α =
      hookSchur a b α + hookSchur (a + 1) (b - 1) α := by sorry

/-- **Lemma 2.2 (hook-Schur identification of lacunary coefficients):**
For any `1 ≤ t₁ ≤ m`, `N : ℕ → ℤ` with `N 0 = 1`, `α : Fin t₁ → ℂ` with
`(chernPoly t₁ N).map (Int.castRingHom ℂ) = chernPolyFromRoots α`, and `1 ≤ j ≤ t₁`,
`(hookCoeff t₁ m N j : ℂ) = hookSchur (m + 1) (j - 1) α`. -/
theorem hook_coeff_eq_hook_schur {t₁ m : ℕ} (ht : 1 ≤ t₁) (hm : t₁ ≤ m)
    (N : ℕ → ℤ) (α : Fin t₁ → ℂ) (hN0 : N 0 = 1)
    (hN : (chernPoly t₁ N).map (Int.castRingHom ℂ) = chernPolyFromRoots α)
    (j : ℕ) (hj1 : 1 ≤ j) (hjt : j ≤ t₁) :
    (hookCoeff t₁ m N j : ℂ) = hookSchur (m + 1) (j - 1) α := by sorry

/-- **Theorem 2.3(a) (abstract finite-`m` Pringsheim root confinement):**
For any `1 ≤ t₁ ≤ m`, `1 ≤ δ`, integer Chern sequences `N, M : ℕ → ℤ` with `N 0 = M 0 = 1`,
`DualChernRel t₁ δ N M`, `0 ≤ N r, M r` (`r ≤ t₁`), and `0 ≤ segreCoeff t₁ N k, segreCoeff t₁ M k`
(`k ≤ m`), every complex root `z₀ : ℂ` of `revChernPoly t₁ N` satisfies `‖z₀‖ < R_abs (m / t₁) * δ`. -/
theorem finite_m_pringsheim_abstract (t₁ m δ : ℕ) (ht : 1 ≤ t₁) (hm : t₁ ≤ m) (hδ : 1 ≤ δ)
    (N M : ℕ → ℤ) (hN0 : N 0 = 1) (hM0 : M 0 = 1) (hdual : DualChernRel t₁ δ N M)
    (hN_nn : ∀ r ≤ t₁, 0 ≤ N r) (hM_nn : ∀ r ≤ t₁, 0 ≤ M r)
    (hSF_nn : ∀ k ≤ m, 0 ≤ segreCoeff t₁ N k) (hSG_nn : ∀ k ≤ m, 0 ≤ segreCoeff t₁ M k)
    {z₀ : ℂ} (hroot : Polynomial.eval z₀ ((revChernPoly t₁ N).map (Int.castRingHom ℂ)) = 0) :
    ‖z₀‖ < R_abs ((m : ℝ) / (t₁ : ℝ)) * (δ : ℝ) := by sorry

/-- **Theorem 2.3(a) (concrete evaluations and asymptotic limit of `R_abs`):**
`R_abs 1 = 27 / 4`, `R_abs 2 = 4`, `R_abs 3 = 3`, `R_abs 6 < 2`, and `R_abs α → 1` as `α → ∞`. -/
theorem R_abs_values_and_limit :
    R_abs 1 = 27 / 4 ∧
    R_abs 2 = 4 ∧
    R_abs 3 = 3 ∧
    R_abs 6 < 2 ∧
    Filter.Tendsto R_abs Filter.atTop (nhds 1) := by sorry

/-- **Theorem 2.3(b) (sharpened finite-`m` Pringsheim root confinement):**
Under the hypotheses of `finite_m_pringsheim_abstract` together with the binomial bound
`∀ r ≤ t₁, N r ≤ C(t₁, r) * δ^r`, every complex root `z₀ : ℂ` of `revChernPoly t₁ N` satisfies
`‖z₀‖ < R_sharp (m / t₁) * δ`. -/
theorem finite_m_pringsheim_sharp (t₁ m δ : ℕ) (ht : 1 ≤ t₁) (hm : t₁ ≤ m) (hδ : 1 ≤ δ)
    (N M : ℕ → ℤ) (hN0 : N 0 = 1) (hM0 : M 0 = 1) (hdual : DualChernRel t₁ δ N M)
    (hN_nn : ∀ r ≤ t₁, 0 ≤ N r) (hM_nn : ∀ r ≤ t₁, 0 ≤ M r)
    (hSF_nn : ∀ k ≤ m, 0 ≤ segreCoeff t₁ N k) (hSG_nn : ∀ k ≤ m, 0 ≤ segreCoeff t₁ M k)
    (hN_binom : ∀ r ≤ t₁, N r ≤ (Nat.choose t₁ r : ℤ) * (δ : ℤ) ^ r)
    {z₀ : ℂ} (hroot : Polynomial.eval z₀ ((revChernPoly t₁ N).map (Int.castRingHom ℂ)) = 0) :
    ‖z₀‖ < R_sharp ((m : ℝ) / (t₁ : ℝ)) * (δ : ℝ) := by sorry

/-- **Theorem 2.3(b) (concrete evaluations and bounds for `R_sharp`):**
`R_sharp 1 = 3 + 2√2 < 6`, `R_sharp 2 < 10 / 3`, `R_sharp (5 / 2) < 3`, `R_sharp 3 < 3`,
and `R_sharp 5 < 2`. -/
theorem R_sharp_values :
    R_sharp 1 = 3 + 2 * Real.sqrt 2 ∧
    R_sharp 1 < 6 ∧
    R_sharp 2 < 10 / 3 ∧
    R_sharp (5 / 2) < 3 ∧
    R_sharp 3 < 3 ∧
    R_sharp 5 < 2 := by sorry

/-- **Theorem 2.3(c) (exact low-rank confinement, `t₁ = 1`):**
For any `δ : ℕ`, integer Chern sequences `N, M : ℕ → ℤ` with `N 0 = 1`, `M 0 = 1`,
`DualChernRel 1 δ N M`, and `0 ≤ N r, M r` for `r ≤ 1`, every complex root `z₀ : ℂ` of
`revChernPoly 1 N` satisfies `‖z₀‖ ≤ δ`. -/
theorem low_rank_exact_confinement_t1 (δ : ℕ) (N M : ℕ → ℤ)
    (hN0 : N 0 = 1) (hM0 : M 0 = 1) (hdual : DualChernRel 1 δ N M)
    (hN_nn : ∀ r ≤ 1, 0 ≤ N r) (hM_nn : ∀ r ≤ 1, 0 ≤ M r)
    {z₀ : ℂ} (hroot : Polynomial.eval z₀ ((revChernPoly 1 N).map (Int.castRingHom ℂ)) = 0) :
    ‖z₀‖ ≤ (δ : ℝ) := by sorry

/-- **Theorem 2.3(c) (exact low-rank confinement, `t₁ = 2`):**
For any `δ : ℕ`, integer Chern sequences `N, M : ℕ → ℤ` with `N 0 = 1`, `M 0 = 1`,
`DualChernRel 2 δ N M`, `0 ≤ N r, M r` for `r ≤ 2`, and `0 ≤ segreCoeff 2 N 2`,
`0 ≤ segreCoeff 2 M 2`, every complex root `z₀ : ℂ` of `revChernPoly 2 N` satisfies `‖z₀‖ ≤ δ`. -/
theorem low_rank_exact_confinement_t2 (δ : ℕ) (N M : ℕ → ℤ)
    (hN0 : N 0 = 1) (hM0 : M 0 = 1) (hdual : DualChernRel 2 δ N M)
    (hN_nn : ∀ r ≤ 2, 0 ≤ N r) (hM_nn : ∀ r ≤ 2, 0 ≤ M r)
    (hSF2 : 0 ≤ segreCoeff 2 N 2) (hSG2 : 0 ≤ segreCoeff 2 M 2)
    {z₀ : ℂ} (hroot : Polynomial.eval z₀ ((revChernPoly 2 N).map (Int.castRingHom ℂ)) = 0) :
    ‖z₀‖ ≤ (δ : ℝ) := by sorry

/-- **Theorem 2.3(c) (exact low-rank confinement, `t₁ = 3`):**
For any `δ : ℕ` with `1 ≤ δ`, integer Chern sequences `N, M : ℕ → ℤ` with `N 0 = 1`, `M 0 = 1`,
`DualChernRel 3 δ N M`, `0 ≤ N r, M r` for `r ≤ 3`, and `0 ≤ segreCoeff 3 N 2`,
`0 ≤ segreCoeff 3 M 2`, every complex root `z₀ : ℂ` of `revChernPoly 3 N` satisfies
`‖z₀‖ ≤ √3 * δ < 2 * δ`. -/
theorem low_rank_exact_confinement_t3 (δ : ℕ) (hδ : 1 ≤ δ) (N M : ℕ → ℤ)
    (hN0 : N 0 = 1) (hM0 : M 0 = 1) (hdual : DualChernRel 3 δ N M)
    (hN_nn : ∀ r ≤ 3, 0 ≤ N r) (hM_nn : ∀ r ≤ 3, 0 ≤ M r)
    (hSF2 : 0 ≤ segreCoeff 3 N 2) (hSG2 : 0 ≤ segreCoeff 3 M 2)
    {z₀ : ℂ} (hroot : Polynomial.eval z₀ ((revChernPoly 3 N).map (Int.castRingHom ℂ)) = 0) :
    ‖z₀‖ ≤ Real.sqrt 3 * (δ : ℝ) ∧ Real.sqrt 3 * (δ : ℝ) < 2 * (δ : ℝ) := by sorry

/-- **Theorem 2.3(d) (universal `B`-independent odd-degree thresholds):**
For any `p ≥ 3`, `1 ≤ t₁ ≤ m`, `d₀ ≥ 1`, integer Chern sequences `N, M : ℕ → ℤ` with
`N 0 = M 0 = 1`, `DualChernRel t₁ (p - 1) N M`, `0 ≤ N r, M r` (`r ≤ t₁`),
`0 ≤ segreCoeff t₁ N k, segreCoeff t₁ M k` (`k ≤ m`), and a complex root `u₀ : ℂ` of
`recChernPoly t₁ N` with `p * d₀ ≤ ‖u₀‖`, establishes all abstract, sharpened (under
`N_r ≤ C(t₁, r) (p - 1)^r`), and low-rank (`t₁ ≤ 3`) odd-degree bounds of Theorem 2.3(d). -/
theorem universal_odd_degree_thresholds (p t₁ m d₀ : ℕ)
    (hp : 3 ≤ p) (ht : 1 ≤ t₁) (hm : t₁ ≤ m) (hd₀ : 1 ≤ d₀)
    (N M : ℕ → ℤ) (hN0 : N 0 = 1) (hM0 : M 0 = 1) (hdual : DualChernRel t₁ (p - 1) N M)
    (hN_nn : ∀ r ≤ t₁, 0 ≤ N r) (hM_nn : ∀ r ≤ t₁, 0 ≤ M r)
    (hSF_nn : ∀ k ≤ m, 0 ≤ segreCoeff t₁ N k) (hSG_nn : ∀ k ≤ m, 0 ≤ segreCoeff t₁ M k)
    {u₀ : ℂ} (hroot : Polynomial.eval u₀ ((recChernPoly t₁ N).map (Int.castRingHom ℂ)) = 0)
    (hlow : (p * d₀ : ℝ) ≤ ‖u₀‖) :
    (d₀ ≤ 6 ∧ 2 * d₀ - 1 ≤ 11) ∧
    (2 * t₁ ≤ m → d₀ ≤ 3 ∧ 2 * d₀ - 1 ≤ 5) ∧
    (3 * t₁ ≤ m → d₀ ≤ 2 ∧ 2 * d₀ - 1 ≤ 3) ∧
    (6 * t₁ ≤ m → d₀ = 1 ∧ 2 * d₀ - 1 = 1) ∧
    ((∀ r ≤ t₁, N r ≤ (Nat.choose t₁ r : ℤ) * ((p - 1 : ℕ) : ℤ) ^ r) →
      (d₀ ≤ 5 ∧ 2 * d₀ - 1 ≤ 9) ∧
      (2 * t₁ ≤ m → d₀ ≤ 3 ∧ 2 * d₀ - 1 ≤ 5) ∧
      (5 * t₁ ≤ 2 * m → d₀ ≤ 2 ∧ 2 * d₀ - 1 ≤ 3) ∧
      (5 * t₁ ≤ m → d₀ = 1 ∧ 2 * d₀ - 1 = 1)) ∧
    (t₁ ≤ 3 → d₀ = 1 ∧ 2 * d₀ - 1 = 1) := by sorry

/-- **Proposition 2.4(a) (sharpness at `t₁ = 3`):**
For any `δ : ℕ` with `1 ≤ δ`, the integer Chern pair `c_F(t) = 1 + 3 δ t + 3 δ² t²` and
`c_G(t) = 1 + δ³ t³` satisfies `DualChernRel 3 δ N M`, `N_r, M_r ≥ 0` (`0 ≤ r ≤ 3`), exact
nonnegative Segre sequences for `0 ≤ k ≤ 5`, and `revChernPoly 3 N` has complex root
`z₀ = ((3 + i √3) / 2) δ` attaining `‖z₀‖ = √3 * δ`. -/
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
     ‖z₀‖ = Real.sqrt 3 * (δ : ℝ)) := by sorry

/-- **Proposition 2.4(a) (sharpness at `t₁ = 4, m = 4, p = 11`):**
For `t₁ = 4, m = 4, p = 11` (`δ = 10`), the integer dual Chern pair
`c_F(t) = 1 + 36 t + 490 t²` and `c_G(t) = 1 + 4 t + 10 t² + 3000 t³ + 23000 t⁴`
satisfies `DualChernRel 4 10 N M`, has strictly positive Segre sequences
`S_{0..4}(F) = (1, 36, 806, 11376, 14596)` and `S_{0..4}(G) = (1, 4, 6, 2984, 876)`,
and `recChernPoly 4 N` has complex root `u₀ = -19 + i √166` with `‖u₀‖^2 = 527 > 484 = (2 * 11)^2`. -/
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
     ‖u₀‖ ^ 2 = 527 ∧ (484 : ℝ) < ‖u₀‖ ^ 2) := by sorry

/-- **Proposition 2.4(b) (Toeplitz rank-drop locus):**
Over any field `k` and any `t₁ ≥ 2`, the `(2 t₁ - 1) × t₁` linear Toeplitz matrix
`toeplitzMatrix t₁ x` defines an injective linear map iff `∃ r : Fin t₁, x r ≠ 0`. -/
theorem sharpness_toeplitz_injective_iff {k : Type*} [Field k] (t₁ : ℕ) (ht : 2 ≤ t₁)
    (x : Fin t₁ → k) :
    Function.Injective (Matrix.mulVec (toeplitzMatrix t₁ x)) ↔ ∃ r : Fin t₁, x r ≠ 0 := by sorry

/-- **Proposition 2.4(b) (blowup Chow intersection and even-`t₁` failure):**
For any `t₁ ≥ 2`, the Fulton blowup intersection numbers
`N_r = C(t₁, r) * blowupInt t₁ ((H - E)^r * H^{t₁ - r})` satisfy `N_r = C(t₁, r)` for
`r < t₁` and `N_{t₁} = 0`, so `P(z) = (z + 1)^{t₁} - 1`; for every even `t₁ ≥ 2`,
`(-1)^{t₁} P(-1) = -1`, `P(-2) = 0`, and `revChernPoly t₁ N` vanishes at `2`. -/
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
      Polynomial.eval 2 (revChernPoly t₁ N) = 0) := by sorry

/-- **Theorem 3.1 (algebraic Whitney-factorization degree elimination core):**
For any `p ≥ 3`, `1 ≤ t₁ ≤ m`, `1 ≤ a ≤ t₁`, `d₀ ≥ 1`, nonnegative dual Chern/Segre sequences
`(N, M)` with `N 0 = M 0 = 1` and `DualChernRel t₁ (p - 1) N M`, and polynomials
`cQ, cE : Polynomial ℤ` with `cQ.natDegree ≤ t₁ - a`, `cE.natDegree ≤ a`, `cE.coeff 0 = 1`,
and `twistedChernPoly t₁ N ≡ cQ * cE(-(p d₀) X) (mod X^{t₁ + 1})`, proves existence of a
complex root `u₀` of `recChernPoly t₁ N` with `p * d₀ ≤ ‖u₀‖` and all constant-degree
elimination bounds of Theorem 3.1. -/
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
    (t₁ ≤ 3 → d₀ = 1 ∧ 2 * d₀ - 1 = 1) := by sorry

/-- **Proposition 3.2 (algebraic rank-floor and divisorial nullity elimination core):**
Over any algebraically closed field `k`, for any `v, r, s, a : ℕ`, matrix
`M : Matrix (Fin r) (Fin r) (MvPolynomial (Fin v) k)`, and family
`P : Fin s → MvPolynomial (Fin v) k` satisfying the pointwise rank floor
`∀ u, (∃ w, P_w(u) ≠ 0) → a ≤ rank(M(u))`:
(1) `rank(M(u)) < a` implies `P_w(u) = 0` for all `w`;
(2) `Ideal.span (Set.range P) ≠ ⊥` implies `∃ u, a ≤ rank(M(u))`;
(3) if `1 ≤ a`, `2 ≤ (Ideal.span (Set.range P)).height`, and `Ideal.span (Set.range P) ≠ ⊤`,
no nonzero non-unit `f ∈ k[x₁, ..., x_v]` can divide every entry of `M`. -/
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
      ∀ f : MvPolynomial (Fin v) k, f ≠ 0 → ¬ IsUnit f → (∀ i j, f ∣ M i j) → False) := by sorry

/-- **Theorem 4.1 (nilpotent cyclic norm-rank inequality):**
For any field `k`, finite-dimensional `k`-vector space `V`, `p ≥ 1`, and endomorphism
`T : Module.End k V` with `T ^ p = 0`, we have `p * nilpNormRank p T ≤ Module.finrank k V`. -/
theorem nilpotent_norm_rank_bound {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
    [Module.Finite k V] (p : ℕ) (hp : 1 ≤ p) (T : Module.End k V) (hTp : T ^ p = 0) :
    p * nilpNormRank p T ≤ Module.finrank k V := by sorry

/-- **Theorem 4.1(a) (Euler characteristic vanishing, total norm-rank cap, and parity):**
For `1 ≤ N`, `p ≥ 3`, `h ≥ 4`, graded dimensions `dims : Fin N → ℕ` with `dims 0 = 1`,
`∑ dims < 2^h`, `(p : ℤ)^h ∣ eulerChar dims`, and `normRanks : Fin N → ℕ` with
`∀ j, p * normRanks j ≤ dims j`, proves `eulerChar dims = 0`, `normRanks 0 = 0`,
`∑ normRanks ≤ (∑ dims - 1) / p ≤ (2^h - 2) / p`, and evenness and upper bound of `∑ r`
for any `r : Fin N → ℕ` with `∀ j, r j ≤ normRanks j` and `p * ∑ (-1)^j r_j = eulerChar dims`. -/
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
      Even (∑ j : Fin N, r j) ∧ ∑ j : Fin N, r j ≤ ∑ j : Fin N, normRanks j) := by sorry

/-- **Theorem 4.1(b) (`T ≤ 1` collapse arithmetic):**
For any `p, h : ℕ` with `4 ≤ h` and `2 ^ (h - 1) ≤ p`, proves `(2 ^ h - 2) / p ≤ 1` and
that every even natural number `S ≤ 1` equals `0`. -/
theorem parity_euler_T_le_1_collapse (p h : ℕ) (hh : 4 ≤ h) (hp : 2 ^ (h - 1) ≤ p) :
    (2 ^ h - 2) / p ≤ 1 ∧ ∀ S : ℕ, Even S → S ≤ 1 → S = 0 := by sorry

/-- **Theorem 4.1(b) (Krull height lower bound for a linear transgression map):**
For any field `k`, finite-dimensional `k`-vector space `U`, `v : ℕ`, and `k`-linear map
`φ : U →ₗ[k] MvPolynomial (Fin v) k` with `Ideal.span (Set.range φ) ≠ ⊤`, proves
`(Ideal.span (Set.range φ)).height ≤ Module.finrank k (LinearMap.range φ)`. -/
theorem krull_codim_lower_bound {k : Type*} [Field k] {U : Type*} [AddCommGroup U] [Module k U]
    [Module.Finite k U] {v : ℕ} (φ : U →ₗ[k] MvPolynomial (Fin v) k)
    (hne_top : Ideal.span (Set.range φ) ≠ ⊤) :
    (Ideal.span (Set.range φ)).height ≤ (Module.finrank k (LinearMap.range φ) : ENat) := by sorry

/-- **Theorem 4.1(c)–(e) (small-rank profile classification for `T ≤ 3, 5, 7`):**
Establishes the prime thresholds for `T ≤ 3, 5, 7`, excludes `mixedParityFloor c ≤ 3` for
`c ≥ 2` and `mixedParityFloor c ≤ 5, 7` for `c ≥ 3`, and classifies all positive differential
image-rank lists `ρ` with `2 * ρ.sum ≤ 3, 5, 7`. -/
theorem parity_euler_small_rank_classification :
    (∀ p h, 4 ≤ h → 2 ^ (h - 2) ≤ p → (2 ^ h - 2) / p ≤ 3) ∧
    (∀ p h, 4 ≤ h → 2 ^ h - 2 < 6 * p → (2 ^ h - 2) / p ≤ 5) ∧
    (∀ p h, 4 ≤ h → 2 ^ (h - 3) ≤ p → (2 ^ h - 2) / p ≤ 7) ∧
    (∀ c, 2 ≤ c → ¬ mixedParityFloor c ≤ 3) ∧
    (∀ ρ : List ℕ, 1 ≤ ρ.length → (∀ x ∈ ρ, 1 ≤ x) → 2 * ρ.sum ≤ 3 →
      ρ = [1] ∧ profileFromRanks ρ = [1, 1]) ∧
    (∀ c, 3 ≤ c → ¬ mixedParityFloor c ≤ 5) ∧
    (∀ ρ : List ℕ, 2 ≤ ρ.length → (∀ x ∈ ρ, 1 ≤ x) → 2 * ρ.sum ≤ 5 →
      ρ = [1, 1] ∧ profileFromRanks ρ = [1, 2, 1]) ∧
    (∀ c, 3 ≤ c → ¬ mixedParityFloor c ≤ 7) ∧
    (∀ ρ : List ℕ, 2 ≤ ρ.length → (∀ x ∈ ρ, 1 ≤ x) → 2 * ρ.sum ≤ 7 →
      profileFromRanks ρ = [1, 2, 1] ∨ profileFromRanks ρ = [1, 3, 2] ∨
      profileFromRanks ρ = [2, 3, 1] ∨ profileFromRanks ρ = [1, 2, 2, 1]) := by sorry

/-- **Theorem 4.1(c)–(e) (simultaneous Zariski-open attainment of maximal matrix ranks):**
Over any infinite field `k`, for any finite family of polynomial matrices `A t` over
`MvPolynomial (Fin v) k` (`t : Fin s`) and points `u : Fin s → (Fin v → k)`, there exists a
single point `u_star : Fin v → k` simultaneously achieving
`rank((A t)(u t)) ≤ rank((A t)(u_star))` for all `t : Fin s`. -/
theorem simultaneous_zariski_max_rank {k : Type*} [Field k] [Infinite k]
    {v s : ℕ} {m n : Fin s → ℕ}
    (A : ∀ t : Fin s, Matrix (Fin (m t)) (Fin (n t)) (MvPolynomial (Fin v) k))
    (u : Fin s → (Fin v → k)) :
    ∃ u_star : Fin v → k,
      ∀ t : Fin s, ((A t).map (MvPolynomial.eval (u t))).rank ≤
        ((A t).map (MvPolynomial.eval u_star)).rank := by sorry

/-- **Theorem 4.1(c)–(e) (double- and triple-end norm-rank caps):**
Arithmetic end-rank caps for `T ≤ 3` (`min b_d b_{d+n} = 1`), `T ≤ 5` (`b_{d+n} ≤ 3`, or `≤ 2`
when `T ≤ 4`), and `T ≤ 7` (`b_{d+n} ≤ 5`, or `≤ 4` when `T ≤ 6`). -/
theorem double_triple_end_caps :
    (∀ b_d b_dn T, 1 ≤ b_d → 1 ≤ b_dn → b_d + b_dn ≤ T → T ≤ 3 → min b_d b_dn = 1) ∧
    (∀ b_d b_dn b_d2n T, 1 ≤ b_d → 1 ≤ b_d2n → b_d + b_dn + b_d2n ≤ T → T ≤ 5 →
      b_dn ≤ 3 ∧ (T ≤ 4 → b_dn ≤ 2)) ∧
    (∀ b_d b_dn b_d2n T, 1 ≤ b_d → 1 ≤ b_d2n → b_d + b_dn + b_d2n ≤ T → T ≤ 7 →
      b_dn ≤ 5 ∧ (T ≤ 6 → b_dn ≤ 4)) := by sorry

/-- **Corollary 4.2 & Remark 4.3 (exact prime-threshold table for `h = 5, 6, 7, 8`):**
Verifies all exact `⌊(2^h - 2) / p⌋` bounds at `h = 5` (`p ≥ 17, 11, 7, 5`) and across
`h = 6, 7, 8` for `T ≤ 1, 3, 5`. -/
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
     (∀ p, 43 ≤ p → (2 ^ 8 - 2) / p ≤ 5)) := by sorry

/-- **Theorems 5.1 & 5.2 (single- and multi-stage `σ`-transfer assembly):**
For any `K, i, h_eff : ℕ` with `1 ≤ i ≤ K`, monotone `r : ℕ → ℕ`, and `c : ℕ → ℕ`,
proves `∀ q, h_eff ≤ sigmaTerm K r c q` both in the single-stage regime (`h_eff ≤ r i`,
`h_eff ≤ c i`) and in the multi-stage regime (`∑_{j=1}^{i-1} sj j = s`, `sj j ≤ c j`,
`∑_{a=1}^q sj a ≤ r q` for `q < i`, `h_eff ≤ r i`, `h_eff ≤ s + c i`). -/
theorem sigma_transfer_assembly (K i h_eff : ℕ) (hi1 : 1 ≤ i) (hiK : i ≤ K)
    (r c : ℕ → ℕ) (hr_mono : Monotone r) :
    (h_eff ≤ r i → h_eff ≤ c i → ∀ q : ℕ, h_eff ≤ sigmaTerm K r c q) ∧
    (∀ (s : ℕ) (sj : ℕ → ℕ),
      (∑ j ∈ Finset.Icc 1 (i - 1), sj j = s) →
      (∀ j, 1 ≤ j → j < i → sj j ≤ c j) →
      (∀ q, q < i → ∑ a ∈ Finset.Icc 1 q, sj a ≤ r q) →
      h_eff ≤ r i → h_eff ≤ s + c i →
      ∀ q : ℕ, h_eff ≤ sigmaTerm K r c q) := by sorry

end CarlssonSegre
