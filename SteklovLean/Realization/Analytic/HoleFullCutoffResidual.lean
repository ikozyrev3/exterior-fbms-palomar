module

public import SteklovLean.Realization.Analytic.HoleFixedCutoffResidual
public import SteklovLean.Realization.Analytic.HolePoissonLowerOrderResidual

@[expose] public section

/-! Exact full polar drift/potential residual of the actual fixed-cutoff seed. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder MeasureTheory Set
local instance localInstance_057055d2_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def holePolarOperatorValue {α : ℝ≥0} (br bθ V : Source (AddCircle (2*Real.pi)) α)
    (u : ℝ → AddCircle (2*Real.pi) → ℝ) (r θ : ℝ) : ℝ :=
  deriv (fun s => deriv (fun x => u x (θ : AddCircle (2*Real.pi))) s) r+
    deriv (fun x => u x (θ : AddCircle (2*Real.pi))) r/r+
    deriv (fun φ : ℝ => deriv (fun ψ : ℝ => u r (ψ : AddCircle (2*Real.pi))) φ) θ/r^2+
    values br (θ : AddCircle (2*Real.pi))*deriv (fun x => u x (θ : AddCircle (2*Real.pi))) r+
    values bθ (θ : AddCircle (2*Real.pi))/r*deriv (fun φ : ℝ => u r (φ : AddCircle (2*Real.pi))) θ+
    values V (θ : AddCircle (2*Real.pi))*u r (θ : AddCircle (2*Real.pi))

def holeFullCutoffResidualSource {R r : ℝ} (hR : 0<R) (hr : R≤r)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (br bθ V : Source (AddCircle (2*Real.pi)) α) : Source (AddCircle (2*Real.pi)) α :=
  holeFixedCutoffResidualSource hR hr hα hα1 f+
    (filledRadialCutoffDerivative 0 r) • holePoissonLowerOrderSource hR hr hα hα1 f br bθ V+
    (filledRadialCutoffDerivative 1 r) • sourceProduct br (holePoissonValueSource hR hr hα1.le f)

theorem holeFullCutoffResidualSource_values {R r : ℝ} (hR : 0<R) (hr : R<r)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (br bθ V : Source (AddCircle (2*Real.pi)) α) (θ : ℝ) :
    values (holeFullCutoffResidualSource hR hr.le hα hα1 f br bθ V) (θ : AddCircle (2*Real.pi))=
      holePolarOperatorValue br bθ V (holeFixedCutoffValue R f.val.1) r θ := by
  have hd : deriv (fun x => holeFixedCutoffValue R f.val.1 x (θ : AddCircle (2*Real.pi))) r=
      filledRadialCutoffDerivative 1 r*holeExteriorPoissonValue R f.val.1 r (θ : AddCircle (2*Real.pi))+
        filledRadialCutoffDerivative 0 r*values (holeExteriorPoissonRadialSource hR hr.le hα hα1 f) (θ : AddCircle (2*Real.pi)) :=
    ((filledRadialCutoffDerivative_hasDerivAt 0 r).mul
      (holeExteriorPoissonValue_hasDerivAt hR hr hα hα1 f (θ : AddCircle (2*Real.pi)))).deriv
  have ha : deriv (fun φ : ℝ => holeFixedCutoffValue R f.val.1 r (φ : AddCircle (2*Real.pi))) θ=
      filledRadialCutoffDerivative 0 r*values (holeExteriorPoissonAngularSource hR hr.le hα1.le f) (θ : AddCircle (2*Real.pi)) :=
    ((holeExteriorPoissonValue_angle_hasDerivAt hR hr.le hα1.le f θ).const_mul (filledRadialCutoffDerivative 0 r)).deriv
  unfold holePolarOperatorValue
  rw [holeFixedCutoffValue_polar_residual hR hr hα hα1 f θ,hd,ha]
  unfold holeFullCutoffResidualSource holePoissonLowerOrderSource
  change values (holeFixedCutoffResidualSource hR hr.le hα hα1 f) (θ : AddCircle (2*Real.pi))+
    filledRadialCutoffDerivative 0 r*(values br (θ : AddCircle (2*Real.pi))*
      values (holeExteriorPoissonRadialSource hR hr.le hα hα1 f) (θ : AddCircle (2*Real.pi))+
      (1/r)*(values bθ (θ : AddCircle (2*Real.pi))*values (holeExteriorPoissonAngularSource hR hr.le hα1.le f) (θ : AddCircle (2*Real.pi)))+
      values V (θ : AddCircle (2*Real.pi))*values (holePoissonValueSource hR hr.le hα1.le f) (θ : AddCircle (2*Real.pi)))+
    filledRadialCutoffDerivative 1 r*(values br (θ : AddCircle (2*Real.pi))*values (holePoissonValueSource hR hr.le hα1.le f) (θ : AddCircle (2*Real.pi)))=_
  rw [holePoissonValueSource_values]
  unfold holeFixedCutoffValue
  ring


end Steklov.Realization.Analytic
