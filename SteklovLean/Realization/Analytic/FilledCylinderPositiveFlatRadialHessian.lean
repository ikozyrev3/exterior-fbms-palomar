module

public import SteklovLean.Realization.Analytic.FilledCylinderPositiveFlatReconstruction
public import SteklovLean.Realization.Analytic.NeckGlobalSymmetricDefectHolderSource
public import SteklovLean.Realization.Analytic.WholeCylinderFlatShift

@[expose] public section

/-! Exact positive-c flat reconstruction of the original Green field. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Set Holder Neck MeasureTheory
local instance localInstance_89db56f4_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem filledCylinderFlatGlobal_first_source_zero_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) (sine : Bool) :
    globalSourceMomentBounded (filledCylinderHigherFlatGlobalSource_positive hα hα1 hc hcritical ha hδ hδ1 f) sine 1=0 := by
  ext t
  exact filledCylinderHigherFlatGlobalSource_moment_low_positive hα hα1 hc hcritical ha hδ hδ1 f sine 1 (by omega) t

theorem filledCylinderFlatParticularSum_eq_wholeCircle_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) (p : FilledCylinder a) :
    filledCylinderFlatParticularSum_positive hα hα1 hc hcritical ha hδ hδ1 f p=
      wholeCylinderFlatCircle (filledCylinderHigherFlatGlobalSource_positive hα hα1 hc hcritical ha hδ hδ1 f) false p.1.val p.2 := by
  have h := wholeCylinderFlatCircle_eq_shifted hα
    (filledCylinderHigherFlatGlobalSource_positive hα hα1 hc hcritical ha hδ hδ1 f)
    (filledCylinderFlatGlobal_first_source_zero_positive hα hα1 hc hcritical ha hδ hδ1 f) p.1.val p.2
  exact h.symm


def filledCylinderFlatRadialHessianSource_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) : Source GlobalAngularCylinder α :=
  globalSymmetricPoissonDefectSource hα hα1
    (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1 f)

theorem filledCylinderFlatRadialHessianSource_values_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) (p : GlobalAngularCylinder) :
    values (filledCylinderFlatRadialHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f) p=
      globalSymmetricPoissonDefect (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1 f) p.1 p.2 :=
  values_globalSymmetricPoissonDefectSource hα hα1 _ p


end Steklov.Realization.Analytic
