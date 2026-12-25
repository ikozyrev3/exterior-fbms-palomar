module

public import SteklovLean.Realization.Analytic.FilledCylinderFlatCorrectionAngularHolder
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonSecondJointHolder

@[expose] public section

/-! Actual closed-end radial and mixed Hessians of the original correction,
represented by genuine joint same-exponent Holder sources. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_c8e803c5_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

def filledCylinderFlatCorrectionRadialHessianSource {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) : FilledCylinderSource a α :=
  nonexpandingSourcePullback (filledCylinderZeroShift a) (lipschitzWith_filledCylinderZeroShift a)
    (poissonSecondRadialJointHolderCLM hα1
      (filledCylinderFlatCorrectionBoundaryJet hα hα1 hc hd ha hδ hδ1 f))

def filledCylinderFlatCorrectionMixedHessianSource {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) : FilledCylinderSource a α :=
  nonexpandingSourcePullback (filledCylinderZeroShift a) (lipschitzWith_filledCylinderZeroShift a)
    (poissonMixedJointHolderCLM hα hα1
      (filledCylinderFlatCorrectionBoundaryJet hα hα1 hc hd ha hδ hδ1 f))

section
variable {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (hw : zeroField a=c) (hcritical : d=1-2*c^2)
    (f : FilledCylinderSource a α)
include hw hcritical


end


end Steklov.Realization.Analytic
