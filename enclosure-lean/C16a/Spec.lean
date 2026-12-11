module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Brezis–Gallouët–Wainger Remainder Constant `C_{16a}` — Specification Mirror

Exact mirror of `Challenge.lean` definitions for the solution proof tree.
-/

@[expose] public section

namespace BrezisGallouetC16a

/-- Zero-mean nonzero Sobolev function `u ∈ H²(𝕋²)` via its 2D Fourier coefficients. -/
structure ZeroMeanH2 where
  coeff : ℤ × ℤ → ℂ
  mean_zero : coeff (0, 0) = 0
  h2_summable :
    Summable (fun k : ℤ × ℤ => (((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ 2) * ‖coeff k‖ ^ 2)
  nonzero : ∃ k : ℤ × ℤ, coeff k ≠ 0

/-- Pointwise Fourier series evaluation `u(x) = ∑' k, c_k exp(i (k₁ x₁ + k₂ x₂))` on `𝕋²`. -/
noncomputable def evalTorus (u : ZeroMeanH2) (x : ℝ × ℝ) : ℂ :=
  ∑' k : ℤ × ℤ, u.coeff k * Complex.exp (Complex.I * ((k.1 : ℝ) * x.1 + (k.2 : ℝ) * x.2))

/-- Squared `L²([0, 2π]²)` gradient norm `‖∇u‖_{L²}² = 4π² ∑' k, |k|² |c_k|²`. -/
noncomputable def gradL2Sq (u : ZeroMeanH2) : ℝ :=
  4 * Real.pi ^ 2 * ∑' k : ℤ × ℤ, ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) * ‖u.coeff k‖ ^ 2

/-- Squared `L²([0, 2π]²)` Laplacian norm `‖Δu‖_{L²}² = 4π² ∑' k, |k|⁴ |c_k|²`. -/
noncomputable def lapL2Sq (u : ZeroMeanH2) : ℝ :=
  4 * Real.pi ^ 2 * ∑' k : ℤ × ℤ, (((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ 2) * ‖u.coeff k‖ ^ 2

/-- Frequency ratio `δ(u) = ‖Δu‖_{L²}² / ‖∇u‖_{L²}² ≥ 1`. -/
noncomputable def freqRatio (u : ZeroMeanH2) : ℝ :=
  lapL2Sq u / gradL2Sq u

/-- `L` is an admissible remainder constant for the sharp Brezis–Gallouët–Wainger inequality on `𝕋²`. -/
def IsValidBGWConstant (L : ℝ) : Prop :=
  ∀ (u : ZeroMeanH2) (x : ℝ × ℝ),
    ‖evalTorus u x‖ ^ 2 ≤
      (1 / (4 * Real.pi)) * gradL2Sq u *
        (Real.log (freqRatio u) + Real.log (1 + Real.log (freqRatio u)) + L)

/-- Certified 50-digit rational lower bound on `C_{16a}`. -/
noncomputable def c16aLB : ℝ :=
  (215622552815421295612277864548108101727619762889530 : ℝ) / (10 : ℝ) ^ 50

/-- Certified 50-digit rational upper bound on `C_{16a}`. -/
noncomputable def c16aUB : ℝ :=
  (215622552815421295612277864548108101727619762889531 : ℝ) / (10 : ℝ) ^ 50

/-- Main target statement: `c16aUB` is admissible, and every admissible constant satisfies `c16aLB ≤ L`. -/
abbrev TargetStatement : Prop :=
  IsValidBGWConstant c16aUB ∧ ∀ L : ℝ, IsValidBGWConstant L → c16aLB ≤ L

end BrezisGallouetC16a
