module

public import SteklovLean.Realization.Analytic.FilledCylinderPositiveFlatRadialHessian
public import SteklovLean.Realization.Analytic.FilledCylinderPositiveFlatRobinData
public import SteklovLean.Realization.Analytic.Holder.CircleRobinNorms

@[expose] public section

/-! Actual positive-c Robin data and closed boundary regularity of the
same flat correction; no modal or regularity conclusion is an input. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Set Holder Neck MeasureTheory
local instance localInstance_717167f1_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem filledCylinderFlatRobinData_mean_zero_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) :
    continuousAngularMomentCLM false 0
      (sourceToContinuousCLM α (filledCylinderFlatRobinData_positive hα hα1 hc hcritical ha hδ hδ1 f).val.1)=0 := by
  change continuousAngularMomentCLM false 0
    (wholeCylinderFlatCircle (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1 f) true a-
      c • wholeCylinderFlatCircle (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1 f) false a)=0
  rw [map_sub,map_smul,wholeCylinderFlatCircle_moment_zero hα,wholeCylinderFlatCircle_moment_zero hα]
  simp

theorem filledCylinderFlatRobinData_first_zero_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) (sine : Bool) :
    continuousAngularMomentCLM sine 1
      (sourceToContinuousCLM α (filledCylinderFlatRobinData_positive hα hα1 hc hcritical ha hδ hδ1 f).val.1)=0 := by
  change continuousAngularMomentCLM sine ((0+1 : ℕ) : ℤ)
    (sourceToContinuousCLM α (wholeCylinderFlatRobinData hα hα1
      (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1 f) _ c a).val.1)=0
  rw [wholeCylinderFlatRobinData_moment hα hα1 _ _ c a sine 0]
  simp only [Nat.zero_add,Nat.cast_one]
  rw [filledCylinderFlatGlobal_first_source_zero_positive hα hα1.le hc hcritical ha hδ hδ1 f sine]
  simp [wholeLineFlatGreenFirst,wholeLineFlatGreen,expRightTail,expLeftTail]

def filledCylinderFlatCorrectionBoundaryJet_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) : CircleC2Jet α :=
  circleRobinC2Jet hα hα1 (by linarith : 0≤c)
    (filledCylinderFlatRobinData_positive hα hα1 hc hcritical ha hδ hδ1 f)
    (filledCylinderFlatRobinData_mean_zero_positive hα hα1 hc hcritical ha hδ hδ1 f)


theorem norm_filledCylinderFlatCorrectionBoundaryJet_le_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) :
    ‖filledCylinderFlatCorrectionBoundaryJet_positive hα hα1 hc hcritical ha hδ hδ1 f‖≤
      circleRobinC2Constant α c*‖filledCylinderFlatRobinData_positive hα hα1 hc hcritical ha hδ hδ1 f‖ :=
  norm_circleRobinC2Jet_le hα hα1 (by linarith : 0≤c) _ _


end Steklov.Realization.Analytic
