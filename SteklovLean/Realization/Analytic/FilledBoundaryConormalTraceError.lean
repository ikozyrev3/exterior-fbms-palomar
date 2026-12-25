module

public import SteklovLean.Realization.Analytic.FilledBoundaryNormalIdentity
public import SteklovLean.Realization.Analytic.FilledPhysicalCutConormal

@[expose] public section

/-! Actual induced-metric conormal error on the closed retained half-cut,
controlled by the compatible correction field and the metric variation. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_859ddb5f_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩


section
variable {d δ R : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (hδ : 0≤δ) (hδ1 : δ≤1) (C : ℝ) (U : FilledC2HolderJet (filledDoublingA d) α)
    (hRobin : ∀ θ, filledWeightedEndRobin (filledDoublingC d) δ C U θ=0)
    (t0 : Ici (filledDoublingA d)) (ht0 : t0.val=filledDoublingA d) (θ0 : ℝ)
    (hR : 0<R) (hR1 : R≤1) (f : CircleC2Jet α)
local notation "k" => filledDoublingScale d t0.val
local notation "hk" => filledDoublingScale_pos hd0 hd t0.property
local notation "hklo" => le_trans (filledDoublingC_lower hd) (filledDoublingScale_lower hd0 hd t0.property)
local notation "W" => filledNativeBoundaryCircleNormalJet hd0 hd hα hα1.le hδ hδ1 C U hRobin hk hklo hR.le hR1 θ0

include ht0

theorem filledHalfLift_conormal_compatible_field (θ : AddCircle (2*Real.pi))
    (hcos : 0≤circleCosine (2*Real.pi) 1 θ) :
    filledPhysicalCutScaledConormalTrace d k (t0.val,θ0) θ R
      (filledPeriodizedHomogeneousSeed hd hα1.le hδ hδ1 t0 θ0 R f C U)=
      (k/filledDoublingScale d (filledPhysicalRadialCurve k (t0.val,θ0) θ R).1)*
        (values (poissonNormalHolderCLM hα hα1 f).val.1 θ+values (W).val.1 θ) := by
  rw [filledPhysicalCutScaledConormalTrace_factor]
  have he := filledHalfLift_normal_error_is_compatible_trace hd0 hd hα hα1.le hδ hδ1 C U hRobin
    t0 ht0 θ0 hR hR1 hα1 f θ hcos
  rw [sub_eq_iff_eq_add] at he
  rw [he,add_comm (values (W).val.1 θ)]


end
end Steklov.Realization.Analytic
