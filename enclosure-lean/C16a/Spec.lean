module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic


@[expose] public section

namespace BrezisGallouetC16a

structure ZeroMeanH2 where
  coeff : ℤ × ℤ → ℂ
  mean_zero : coeff (0, 0) = 0
  h2_summable :
    Summable (fun k : ℤ × ℤ => (((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ 2) * ‖coeff k‖ ^ 2)
  nonzero : ∃ k : ℤ × ℤ, coeff k ≠ 0

noncomputable def evalTorus (u : ZeroMeanH2) (x : ℝ × ℝ) : ℂ :=
  ∑' k : ℤ × ℤ, u.coeff k * Complex.exp (Complex.I * ((k.1 : ℝ) * x.1 + (k.2 : ℝ) * x.2))

noncomputable def gradL2Sq (u : ZeroMeanH2) : ℝ :=
  4 * Real.pi ^ 2 * ∑' k : ℤ × ℤ, ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) * ‖u.coeff k‖ ^ 2

noncomputable def lapL2Sq (u : ZeroMeanH2) : ℝ :=
  4 * Real.pi ^ 2 * ∑' k : ℤ × ℤ, (((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ 2) * ‖u.coeff k‖ ^ 2

noncomputable def freqRatio (u : ZeroMeanH2) : ℝ :=
  lapL2Sq u / gradL2Sq u

def IsValidBGWConstant (L : ℝ) : Prop :=
  ∀ (u : ZeroMeanH2) (x : ℝ × ℝ),
    ‖evalTorus u x‖ ^ 2 ≤
      (1 / (4 * Real.pi)) * gradL2Sq u *
        (Real.log (freqRatio u) + Real.log (1 + Real.log (freqRatio u)) + L)

noncomputable def c16aLB : ℝ :=
  (215622552815421295612277864548108101727619762889530 : ℝ) / (10 : ℝ) ^ 50

noncomputable def c16aUB : ℝ :=
  (215622552815421295612277864548108101727619762889531 : ℝ) / (10 : ℝ) ^ 50

abbrev TargetStatement : Prop :=
  IsValidBGWConstant c16aUB ∧ ∀ L : ℝ, IsValidBGWConstant L → c16aLB ≤ L

end BrezisGallouetC16a
