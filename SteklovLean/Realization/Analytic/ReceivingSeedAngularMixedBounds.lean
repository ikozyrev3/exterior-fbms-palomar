module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.MeasureTheory.Measure.Complex
public import SteklovLean.Realization.Analytic.HomogeneousCutNormalIdentity
public import SteklovLean.Realization.Analytic.PeriodizedClosedHessian

@[expose] public section

/-! Actual angular-second and physical radial/angular mixed derivative
bounds of the FULL nonzero seed on arbitrary receiving circles. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory
local instance localInstance_cf411a5b_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem filledPhysicalPeriodizedSeed_receiving_circle_reading {d R S : ℝ} {α : ℝ≥0}
    (t0 : Ici (filledDoublingA d)) (θ0 k1 : ℝ) (base1 : ℝ×ℝ) (f : CircleC2Jet α) :
    (fun φ : ℝ => filledPhysicalPeriodizedSeed t0 θ0 R f
      (filledPhysicalRadialCurve k1 base1 (φ : AddCircle (2*Real.pi)) S))=
    (fun φ : ℝ => holeCartesianPeriodizedValue (2*Real.pi*filledDoublingScale d t0.val) R f
      (filledDoublingScale d t0.val • (base1-(t0.val,θ0))+
        realPolarPoint ((filledDoublingScale d t0.val/k1)*S) φ)) := by
  funext φ
  unfold filledPhysicalPeriodizedSeed physicalCentrePeriodization holeCartesianPeriodizedValue
  apply congrArg (verticalPeriodization _ _)
  apply Complex.ext
  · change filledDoublingScale d t0.val*(base1.1+(S*1*circleCosine (2*Real.pi) 1 (φ : AddCircle (2*Real.pi)))/k1-t0.val)=
      filledDoublingScale d t0.val*(base1.1-t0.val)+((filledDoublingScale d t0.val/k1)*S)*Real.cos φ
    rw [circleFirstCosine_real]
    ring
  · change filledDoublingScale d t0.val*(base1.2+(S*1*circleSine (2*Real.pi) 1 (φ : AddCircle (2*Real.pi)))/k1-θ0)=
      filledDoublingScale d t0.val*(base1.2-θ0)+((filledDoublingScale d t0.val/k1)*S)*Real.sin φ
    rw [circleFirstSine_real]
    ring


end Steklov.Realization.Analytic
