module

public import SteklovLean.Realization.Analytic.FilledCylinderPositiveFlatCorrectionRobin

@[expose] public section

/-! Actual positive-c Robin data and closed boundary regularity of the
same flat correction; no modal or regularity conclusion is an input. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Set Holder Neck MeasureTheory
local instance localInstance_c83b89fc_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def filledCylinderFlatRobinData_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) : CircleC1Jet α :=
  wholeCylinderFlatRobinData hα hα1
    (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1 f)
    (fun t => filledCylinderHigherFlatGlobalSource_moment_low_positive hα hα1.le hc hcritical ha hδ hδ1 f false 0 (by omega) t) c a

theorem filledCylinderFlatCorrectionAmplitude_eq_data_moment_positive
    {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (hw : zeroField a=c)
    (f : FilledCylinderSource a α) (sine : Bool) (k : ℕ) :
    filledCylinderFlatCorrectionAmplitude_positive hα hα1.le hc hcritical ha hδ hδ1 f sine k=
      2*continuousAngularMomentCLM sine ((k+2 : ℕ) : ℤ)
        (sourceToContinuousCLM α (filledCylinderFlatRobinData_positive hα hα1 hc hcritical ha hδ hδ1 f).val.1)/
          (((k+2 : ℕ) : ℝ)+c) :=
  filledCylinderFlatCorrectionAmplitude_eq_robin_moment_positive hα hα1 hc hcritical ha hδ hδ1 hw f sine k


end Steklov.Realization.Analytic
