module

public import SteklovLean.Realization.Analytic.FilledCylinderFlatReconstruction
public import SteklovLean.Realization.Analytic.NeckGlobalSymmetricDefectHolderSource
public import SteklovLean.Realization.Analytic.WholeCylinderFlatShift

@[expose] public section

/-! Actual closed-end radial second derivatives of the concrete flat
particular sum and their same-exponent Holder integral representative. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Set Holder Neck
local instance localInstance_a661b0d8_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem filledCylinderFlatGlobal_first_source_zero {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) (sine : Bool) :
    globalSourceMomentBounded (filledCylinderHigherFlatGlobalSource hα hα1 hc hd ha hδ hδ1 f) sine 1=0 := by
  ext t
  exact filledCylinderHigherFlatGlobalSource_moment_low hα hα1 hc hd ha hδ hδ1 f sine 1 (by omega) t

theorem filledCylinderFlatParticularSum_eq_wholeCircle {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) (p : FilledCylinder a) :
    filledCylinderFlatParticularSum hα hα1 hc hd ha hδ hδ1 f p=
      wholeCylinderFlatCircle (filledCylinderHigherFlatGlobalSource hα hα1 hc hd ha hδ hδ1 f) false p.1.val p.2 := by
  have h := wholeCylinderFlatCircle_eq_shifted hα
    (filledCylinderHigherFlatGlobalSource hα hα1 hc hd ha hδ hδ1 f)
    (filledCylinderFlatGlobal_first_source_zero hα hα1 hc hd ha hδ hδ1 f) p.1.val p.2
  exact h.symm


def filledCylinderFlatRadialHessianSource {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) : Source GlobalAngularCylinder α :=
  globalSymmetricPoissonDefectSource hα hα1
    (filledCylinderHigherFlatGlobalSource hα hα1.le hc hd ha hδ hδ1 f)

theorem filledCylinderFlatRadialHessianSource_values {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) (p : GlobalAngularCylinder) :
    values (filledCylinderFlatRadialHessianSource hα hα1 hc hd ha hδ hδ1 f) p=
      globalSymmetricPoissonDefect (filledCylinderHigherFlatGlobalSource hα hα1.le hc hd ha hδ hδ1 f) p.1 p.2 :=
  values_globalSymmetricPoissonDefectSource hα hα1 _ p


end Steklov.Realization.Analytic
