module

public import SteklovLean.Realization.Analytic.FilledCylinderFlatCorrectionRobin

@[expose] public section

/-! The actual C1,alpha boundary forcing and its exact relation to the
Robin correction coefficients. Frequency decay is a consequence, not an
input replacement for the remaining boundary Schauder estimate. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck
local instance localInstance_5df0147b_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

def filledCylinderFlatRobinData {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) : CircleC1Jet α :=
  wholeCylinderFlatRobinData hα hα1
    (filledCylinderHigherFlatGlobalSource hα hα1.le hc hd ha hδ hδ1 f)
    (fun t => filledCylinderHigherFlatGlobalSource_moment_low hα hα1.le hc hd ha hδ hδ1 f false 0 (by omega) t) c a

theorem filledCylinderFlatCorrectionAmplitude_eq_data_moment
    {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (hw : zeroField a=c) (hcritical : d=1-2*c^2)
    (f : FilledCylinderSource a α) (sine : Bool) (k : ℕ) :
    filledCylinderFlatCorrectionAmplitude hα hα1.le hc hd ha hδ hδ1 f sine k=
      2*continuousAngularMomentCLM sine ((k+2 : ℕ) : ℤ)
        (sourceToContinuousCLM α (filledCylinderFlatRobinData hα hα1 hc hd ha hδ hδ1 f).val.1)/
          (((k+2 : ℕ) : ℝ)+c) :=
  filledCylinderFlatCorrectionAmplitude_eq_robin_moment hα hα1 hc hd ha hδ hδ1 hw hcritical f sine k


end Steklov.Realization.Analytic
