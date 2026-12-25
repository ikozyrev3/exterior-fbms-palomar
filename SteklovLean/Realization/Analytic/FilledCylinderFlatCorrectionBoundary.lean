module

public import SteklovLean.Realization.Analytic.FilledCylinderFlatRadialHessian
public import SteklovLean.Realization.Analytic.FilledCylinderFlatRobinData
public import SteklovLean.Realization.Analytic.Holder.CircleRobinNorms

@[expose] public section

/-! Genuine C2,alpha boundary trace of the actual Robin correction. The
constructed jet is identified with the concrete correction series. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_b5ad5355_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

theorem filledCylinderFlatRobinData_mean_zero {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) :
    continuousAngularMomentCLM false 0
      (sourceToContinuousCLM α (filledCylinderFlatRobinData hα hα1 hc hd ha hδ hδ1 f).val.1)=0 := by
  change continuousAngularMomentCLM false 0
    (wholeCylinderFlatCircle (filledCylinderHigherFlatGlobalSource hα hα1.le hc hd ha hδ hδ1 f) true a-
      c • wholeCylinderFlatCircle (filledCylinderHigherFlatGlobalSource hα hα1.le hc hd ha hδ hδ1 f) false a)=0
  rw [map_sub,map_smul,wholeCylinderFlatCircle_moment_zero hα,wholeCylinderFlatCircle_moment_zero hα]
  simp

theorem filledCylinderFlatRobinData_first_zero {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) (sine : Bool) :
    continuousAngularMomentCLM sine 1
      (sourceToContinuousCLM α (filledCylinderFlatRobinData hα hα1 hc hd ha hδ hδ1 f).val.1)=0 := by
  change continuousAngularMomentCLM sine ((0+1 : ℕ) : ℤ)
    (sourceToContinuousCLM α (wholeCylinderFlatRobinData hα hα1
      (filledCylinderHigherFlatGlobalSource hα hα1.le hc hd ha hδ hδ1 f) _ c a).val.1)=0
  rw [wholeCylinderFlatRobinData_moment hα hα1 _ _ c a sine 0]
  simp only [Nat.zero_add,Nat.cast_one]
  rw [filledCylinderFlatGlobal_first_source_zero hα hα1.le hc hd ha hδ hδ1 f sine]
  simp [wholeLineFlatGreenFirst,wholeLineFlatGreen,expRightTail,expLeftTail]

def filledCylinderFlatCorrectionBoundaryJet {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) : CircleC2Jet α :=
  circleRobinC2Jet hα hα1 (by linarith : 0≤c)
    (filledCylinderFlatRobinData hα hα1 hc hd ha hδ hδ1 f)
    (filledCylinderFlatRobinData_mean_zero hα hα1 hc hd ha hδ hδ1 f)


theorem norm_filledCylinderFlatCorrectionBoundaryJet_le {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) :
    ‖filledCylinderFlatCorrectionBoundaryJet hα hα1 hc hd ha hδ hδ1 f‖≤
      circleRobinC2Constant α c*‖filledCylinderFlatRobinData hα hα1 hc hd ha hδ hδ1 f‖ :=
  norm_circleRobinC2Jet_le hα hα1 (by linarith : 0≤c) _ _


end Steklov.Realization.Analytic
