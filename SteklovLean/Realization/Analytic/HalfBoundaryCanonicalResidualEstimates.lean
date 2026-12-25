module

public import SteklovLean.Realization.Analytic.HalfBoundaryCorrectionCLM
public import SteklovLean.Realization.Analytic.HoleResidualEndMass

@[expose] public section

/-! Integrability and the sharp logarithmic mass bound for the SAME
canonical linear residual, not an independently chosen source. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory
local instance localInstance_5841f7fb_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩
section
variable {d R : ℝ} {α : ℝ≥0} (hd0 : FilledPole d) (hd : d≤1/2)
    (t : Ici (filledDoublingA d)) (θ0 : ℝ) (hcentre : t.val=filledDoublingA d)
    (hR : 0<R) (hR1 : R≤1) (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
local notation "q" => halfBoundaryCompactResidualCLM hd0 hd t θ0 hcentre hR hR1 hα hα1

theorem halfBoundaryCompactResidual_integrable (f : CircleMeanZeroC2Jet α) :
    Integrable (fun z : ℂ ↦ |values (q f).val z|) volume := by
  have hc := (halfBoundaryResidualCLM_spec hd0.le hd t θ0 hcentre hR hR1 hα hα1 f).2.2.2.2.1
  simpa only [Real.norm_eq_abs] using
    ((values (q f).val).continuous.integrable_of_hasCompactSupport hc).norm

theorem halfBoundaryCompactResidual_mass_le (f : CircleMeanZeroC2Jet α) :
    (∫ z in filledDoublingComplexEndDomain d (filledDoublingScale d t.val) (t.val,θ0),
      |values (q f).val z| ∂volume)≤
      Real.pi*holeResidualSharpCompactConstant α*R*‖f‖+
        (2+|Real.log R|/Real.log 2)*(4*Real.pi*holeGlobalMetricResidualConstant α*R*‖f‖) := by
  have h := halfBoundaryResidualCLM_spec hd0.le hd t θ0 hcentre hR hR1 hα hα1 f
  exact holeResidual_end_mass_le hd0.le hd t θ0 hR hR1 hα hα1 f.val
    (circleMeanZeroC2Jet_integral_zero f) (q f).val h.1 h.2.2.2.2.2.2.1 h.2.2.1


end
end Steklov.Realization.Analytic
