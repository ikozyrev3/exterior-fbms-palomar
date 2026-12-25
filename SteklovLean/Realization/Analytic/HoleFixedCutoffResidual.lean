module

public import SteklovLean.Realization.Analytic.FilledRadialCutoff
public import SteklovLean.Realization.Analytic.HolePoissonCutoffResidual

@[expose] public section

/-! The actual fixed smooth cutoff has a uniformly O(R) angular residual. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder MeasureTheory Set
local instance localInstance_475e54c9_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩


def holeFixedCutoffResidualSource {R r : ℝ} (hR : 0<R) (hr : R≤r)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α) :
    Source (AddCircle (2*Real.pi)) α :=
  holePoissonCutoffResidualSource hR hr hα hα1 f
    (filledRadialCutoffDerivative 1 r) (filledRadialCutoffDerivative 2 r)


def holeFixedCutoffValue (R : ℝ) (f : C(AddCircle (2*Real.pi),ℝ))
    (r : ℝ) (θ : AddCircle (2*Real.pi)) : ℝ :=
  filledRadialCutoffDerivative 0 r*holeExteriorPoissonValue R f r θ

theorem holeFixedCutoffValue_polar_residual {R r : ℝ} (hR : 0<R) (hr : R<r)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α) (θ : ℝ) :
    deriv (fun s => deriv (fun x => holeFixedCutoffValue R f.val.1 x (θ : AddCircle (2*Real.pi))) s) r+
      deriv (fun x => holeFixedCutoffValue R f.val.1 x (θ : AddCircle (2*Real.pi))) r/r+
      deriv (fun φ : ℝ => deriv (fun ψ : ℝ => holeFixedCutoffValue R f.val.1 r
        (ψ : AddCircle (2*Real.pi))) φ) θ/r^2=
      values (holeFixedCutoffResidualSource hR hr.le hα hα1 f) (θ : AddCircle (2*Real.pi)) :=
  holePoisson_radial_cutoff_residual hR hr hα hα1 f
    (filledRadialCutoffDerivative 0) (filledRadialCutoffDerivative 1) (filledRadialCutoffDerivative 2 r)
    (fun s _ => filledRadialCutoffDerivative_hasDerivAt 0 s)
    (filledRadialCutoffDerivative_hasDerivAt 1 r) θ


theorem holeFixedCutoffValue_boundary {R : ℝ} (hR : 0<R) (hR1 : R≤1)
    (f : C(AddCircle (2*Real.pi),ℝ)) (θ : AddCircle (2*Real.pi)) :
    holeFixedCutoffValue R f R θ=f θ := by
  have hc : filledRadialCutoffDerivative 0 R=1 := by
    change filledRadialCutoffProfile R=1
    apply filledRadialCutoffProfile.one_of_mem_closedBall
    simpa [Metric.mem_closedBall,Real.dist_eq,filledRadialCutoffProfile,abs_of_pos hR] using hR1
  simp only [holeFixedCutoffValue,hc,one_mul,holeExteriorPoissonValue,
    div_self hR.ne',Real.log_one,logarithmicPoissonValue,neg_zero,Real.exp_zero]
  simp [circlePoissonFamily]

end Steklov.Realization.Analytic
