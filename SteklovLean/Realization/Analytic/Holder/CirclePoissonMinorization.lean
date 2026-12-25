module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Module.TransferInstance
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Tactic
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonRadialKernel
public import SteklovLean.Realization.Analytic.Holder.CircleSmoothSynthesis

@[expose] public section

/-! A genuine positive probability-kernel decomposition for small-radius Poisson averaging. -/
noncomputable section
namespace Steklov.Realization.Analytic.Holder
open MeasureTheory
local instance localInstance_070d6fb8_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem half_le_circlePoissonKernel {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ (1 : ℝ)/3)
    (θ : AddCircle (2*Real.pi)) : (1 : ℝ)/2 ≤ circlePoissonKernel r θ := by
  have hr : r < 1 := by linarith
  have hD := circlePoissonDenominator_pos hr0 hr θ
  have hc := (abs_le.mp (abs_circleCosine_le_one (2*Real.pi) 1 θ)).1
  rw [circlePoissonKernel_rational]
  apply (le_div_iff₀ hD).mpr
  unfold circlePoissonDenominator
  nlinarith [mul_nonneg hr0 (show 0 ≤ circleCosine (2*Real.pi) 1 θ+1 by linarith),
    mul_nonneg (show 0 ≤ 1+r by positivity) (show 0 ≤ 1-3*r by linarith)]

def circlePoissonResidualKernel {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ (1 : ℝ)/3) :
    C(AddCircle (2*Real.pi),ℝ) :=
  ⟨fun θ => 2*circlePoissonKernel r θ-1,
    ((continuous_circlePoissonKernel hr0 (by linarith)).const_mul 2).sub continuous_const⟩

theorem circlePoissonResidualKernel_nonneg {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ (1 : ℝ)/3)
    (θ : AddCircle (2*Real.pi)) : 0 ≤ circlePoissonResidualKernel hr0 hr1 θ := by
  change 0 ≤ 2*circlePoissonKernel r θ-1
  linarith [half_le_circlePoissonKernel hr0 hr1 θ]

theorem integral_circlePoissonResidualKernel {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ (1 : ℝ)/3) :
    (∫ θ, circlePoissonResidualKernel hr0 hr1 θ ∂AddCircle.haarAddCircle) = 1 := by
  have hi := (continuous_circlePoissonKernel hr0 (show r < 1 by linarith)).integrable_of_hasCompactSupport
    (μ := AddCircle.haarAddCircle) (HasCompactSupport.of_compactSpace _)
  change (∫ θ, 2*circlePoissonKernel r θ-1 ∂AddCircle.haarAddCircle) = 1
  rw [integral_sub (hi.const_mul 2) (integrable_const 1),integral_const_mul,
    integral_circlePoissonKernel hr0 (by linarith)]
  norm_num

end Steklov.Realization.Analytic.Holder
