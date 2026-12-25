module

public import SteklovLean.Realization.Analytic.FilledCylinderFlatCorrectionPoisson
public import SteklovLean.Realization.Analytic.Holder.ShiftedPoissonClosedDerivatives

@[expose] public section

/-! Genuine closed-end radial derivatives of the original correction,
including the derivative at the Robin boundary itself. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_cb7d29cc_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

def filledCylinderFlatCorrectionContinuation {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α)
    (θ : AddCircle (2*Real.pi)) (t : ℝ) : ℝ :=
  filledCylinderFlatCorrection hα hα1.le hc hd ha hδ hδ1 f (halfLineRetraction a t,θ)

section
variable {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (hw : zeroField a=c) (hcritical : d=1-2*c^2)
    (f : FilledCylinderSource a α)
include hw hcritical

theorem filledCylinderFlatCorrectionContinuation_eq_logPoisson {t : ℝ} (ht : a≤t)
    (θ : AddCircle (2*Real.pi)) :
    filledCylinderFlatCorrectionContinuation hα hα1 hc hd ha hδ hδ1 f θ t=
      logarithmicPoissonValue
        (filledCylinderFlatCorrectionBoundaryJet hα hα1 hc hd ha hδ hδ1 f).val.1 (t-a) θ := by
  unfold filledCylinderFlatCorrectionContinuation
  have hr : halfLineRetraction a t=(⟨t,ht⟩ : Ici a) := Subtype.ext (halfLineRetraction_eq ht)
  rw [hr]
  exact (filledCylinderFlatCorrection_eq_Poisson hα hα1 hc hd ha hδ hδ1 hw hcritical f ht θ).symm

theorem hasDerivWithinAt_filledCylinderFlatCorrectionContinuation {t : ℝ} (ht : a≤t)
    (θ : AddCircle (2*Real.pi)) :
    HasDerivWithinAt (filledCylinderFlatCorrectionContinuation hα hα1 hc hd ha hδ hδ1 f θ)
      (halfCylinderPoissonJetRadial (filledCylinderFlatCorrectionBoundaryJet hα hα1 hc hd ha hδ hδ1 f)
        ((⟨t-a,sub_nonneg.mpr ht⟩ : Ici (0 : ℝ)),θ)) (Ici a) t := by
  apply (hasDerivWithinAt_shiftedPoissonValue
    (filledCylinderFlatCorrectionBoundaryJet hα hα1 hc hd ha hδ hδ1 f) ht θ).congr
  · intro x hx
    exact filledCylinderFlatCorrectionContinuation_eq_logPoisson hα hα1 hc hd ha hδ hδ1 hw hcritical f hx θ
  · exact filledCylinderFlatCorrectionContinuation_eq_logPoisson hα hα1 hc hd ha hδ hδ1 hw hcritical f ht θ


end
end Steklov.Realization.Analytic
