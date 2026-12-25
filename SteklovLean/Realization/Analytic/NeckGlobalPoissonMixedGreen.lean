module

public import SteklovLean.Realization.Analytic.NeckGlobalMomentFlatGreen
public import SteklovLean.Realization.Analytic.NeckGlobalPoissonMixedMoments
public import SteklovLean.Realization.Analytic.NeckMixedTailIntegral

@[expose] public section

/-! Actual mixed integral coefficients equal genuine scalar Green first derivatives. -/
noncomputable section
open scoped NNReal BoundedContinuousFunction
namespace Steklov.Realization.Analytic.Neck
open Holder Set MeasureTheory
local instance localInstance_4c683902_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem globalPoissonMixedDefectBochner_moment_eq_GreenFirst {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (q : Source GlobalAngularCylinder α) (s : ℝ) (sine : Bool)
    {n : ℕ} (hn : 0 < n) :
    continuousAngularMomentCLM sine (n : ℤ) (globalPoissonMixedDefectBochner q s) =
      (if sine then -(n : ℝ) else (n : ℝ))*
        wholeLineFlatGreenFirst (n : ℝ) (globalSourceMomentBounded q (!sine) (n : ℤ)) s := by
  rw [globalPoissonMixedDefectBochner_moment hα0]
  have he : (fun d => (if sine then -(n : ℝ) else (n : ℝ))*Real.exp (-d)^n*
        (continuousAngularMomentCLM (!sine) (n : ℤ) (globalSourceAngularSlice q (s-d))-
          continuousAngularMomentCLM (!sine) (n : ℤ) (globalSourceAngularSlice q (s+d)))/2) =
      fun d => (if sine then -(n : ℝ) else (n : ℝ))*Real.exp ((-(n : ℝ))*d)*
        (globalSourceMomentBounded q (!sine) (n : ℤ) (s-d)-
          globalSourceMomentBounded q (!sine) (n : ℤ) (s+d))/2 := by
    funext d
    rw [← Real.exp_nat_mul]
    simp only [globalSourceMomentBounded_value]
    rw [show (n : ℝ)*(-d) = (-(n : ℝ))*d by ring]
  rw [he]
  exact mixedTailIntegral_eq_GreenFirst (by exact_mod_cast hn) _ _ _


end Steklov.Realization.Analytic.Neck
