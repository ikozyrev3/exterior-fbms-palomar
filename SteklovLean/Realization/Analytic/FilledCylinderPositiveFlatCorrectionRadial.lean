module

public import SteklovLean.Realization.Analytic.FilledCylinderPositiveFlatCorrectionPoisson
public import SteklovLean.Realization.Analytic.Holder.ShiftedPoissonClosedDerivatives

@[expose] public section

/-! Actual closed-end Poisson correction derivatives for every positive c.
The boundary jet is constructed from the original Green correction. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Set Holder Neck MeasureTheory
local instance localInstance_c045b132_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def filledCylinderFlatCorrectionContinuation_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α)
    (θ : AddCircle (2*Real.pi)) (t : ℝ) : ℝ :=
  filledCylinderFlatCorrection_positive hα hα1.le hc hcritical ha hδ hδ1 f (halfLineRetraction a t,θ)

section
variable {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (hw : zeroField a=c)
    (f : FilledCylinderSource a α)
include hw hcritical

theorem filledCylinderFlatCorrectionContinuation_eq_logPoisson_positive {t : ℝ} (ht : a≤t)
    (θ : AddCircle (2*Real.pi)) :
    filledCylinderFlatCorrectionContinuation_positive hα hα1 hc hcritical ha hδ hδ1 f θ t=
      logarithmicPoissonValue
        (filledCylinderFlatCorrectionBoundaryJet_positive hα hα1 hc hcritical ha hδ hδ1 f).val.1 (t-a) θ := by
  unfold filledCylinderFlatCorrectionContinuation_positive
  have hr : halfLineRetraction a t=(⟨t,ht⟩ : Ici a) := Subtype.ext (halfLineRetraction_eq ht)
  rw [hr]
  exact (filledCylinderFlatCorrection_eq_Poisson_positive hα hα1 hc hcritical ha hδ hδ1 hw f ht θ).symm

theorem hasDerivWithinAt_filledCylinderFlatCorrectionContinuation_positive {t : ℝ} (ht : a≤t)
    (θ : AddCircle (2*Real.pi)) :
    HasDerivWithinAt (filledCylinderFlatCorrectionContinuation_positive hα hα1 hc hcritical ha hδ hδ1 f θ)
      (halfCylinderPoissonJetRadial (filledCylinderFlatCorrectionBoundaryJet_positive hα hα1 hc hcritical ha hδ hδ1 f)
        ((⟨t-a,sub_nonneg.mpr ht⟩ : Ici (0 : ℝ)),θ)) (Ici a) t := by
  apply (hasDerivWithinAt_shiftedPoissonValue
    (filledCylinderFlatCorrectionBoundaryJet_positive hα hα1 hc hcritical ha hδ hδ1 f) ht θ).congr
  · intro x hx
    exact filledCylinderFlatCorrectionContinuation_eq_logPoisson_positive hα hα1 hc hcritical ha hδ hδ1 hw f hx θ
  · exact filledCylinderFlatCorrectionContinuation_eq_logPoisson_positive hα hα1 hc hcritical ha hδ hδ1 hw f ht θ


end

end Steklov.Realization.Analytic
