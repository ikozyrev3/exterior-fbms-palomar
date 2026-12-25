module

public import SteklovLean.Realization.Analytic.Holder.CircleC1Jet
public import SteklovLean.Realization.Analytic.Holder.CircleFirstMomentDerivative
public import SteklovLean.Realization.Analytic.Holder.CircleParametricDerivative
public import SteklovLean.Realization.Analytic.Holder.CircleSecondHolderDecay
public import SteklovLean.Realization.Analytic.NeckContinuousMoments

@[expose] public section

/-! Actual C1,alpha circle data give frequency-weighted coefficient decay,
from genuine angular differentiation and Holder decay of the derivative. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
open Neck
local instance localInstance_026450e1_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

theorem circleC1Jet_weighted_moment_decay {α : ℝ≥0} (f : CircleC1Jet α)
    (sine : Bool) (n : ℕ) (hn : 0<n) :
    (n : ℝ)*(2*|continuousAngularMomentCLM sine (n : ℤ) (sourceToContinuousCLM α f.val.1)|) ≤
      ‖f.val.2‖*(Real.pi/(n : ℝ))^(α : ℝ) := by
  have hd := angularMoment_coordinate_derivative
    (sourceToContinuousCLM α f.val.1) (sourceToContinuousCLM α f.val.2)
    (circleC1Jet_hasDerivAt f) (!sine) (n : ℤ)
  have hab : |angularMoment (2*Real.pi) (values f.val.2) (!sine) (n : ℤ)|=
      (n : ℝ)*|continuousAngularMomentCLM sine (n : ℤ) (sourceToContinuousCLM α f.val.1)| := by
    change |angularMoment (2*Real.pi) (sourceToContinuousCLM α f.val.2) (!sine) (n : ℤ)|=
      (n : ℝ)*|angularMoment (2*Real.pi) (sourceToContinuousCLM α f.val.1) sine (n : ℤ)|
    rw [hd]
    cases sine <;> simp [abs_mul,abs_of_nonneg (show (0 : ℝ)≤n by positivity)]
  have h := circleSource_real_moment_decay f.val.2 (!sine) n (by omega)
  rw [hab] at h
  nlinarith only [h]

end Steklov.Realization.Analytic.Holder
