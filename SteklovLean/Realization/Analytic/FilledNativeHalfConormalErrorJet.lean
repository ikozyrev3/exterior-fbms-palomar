module

public import SteklovLean.Realization.Analytic.FilledHalfConormalErrorC1
public import SteklovLean.Realization.Analytic.HoleConormalErrorSmallness
public import SteklovLean.Realization.Analytic.NeckHalfC1Restriction

@[expose] public section

/-! Actual induced-metric conormal error on the WHOLE closed half-cut,
as a compatible C1 Holder jet. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_2059c941_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩
section
variable {d δ R : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (hδ : 0≤δ) (hδ1 : δ≤1) (C : ℝ) (U : FilledC2HolderJet (filledDoublingA d) α)
    (hRobin : ∀ θ, filledWeightedEndRobin (filledDoublingC d) δ C U θ=0)
    (t : Ici (filledDoublingA d)) (hcentre : t.val=filledDoublingA d) (θ0 : ℝ)
    (hR : 0<R) (hR1 : R≤1) (f : CircleC2Jet α)
local notation "k" => filledDoublingScale d t.val
local notation "hk" => filledDoublingScale_pos hd0 hd t.property
local notation "hklo" => le_trans (filledDoublingC_lower hd) (filledDoublingScale_lower hd0 hd t.property)
local notation "V" => filledNativeBoundaryCircleValueJet hd0 hd hα hα1.le hδ hδ1 C U hRobin hk hklo hR.le hR1 θ0
local notation "W" => filledNativeBoundaryCircleNormalJet hd0 hd hα hα1.le hδ hδ1 C U hRobin hk hklo hR.le hR1 θ0
local notation "N" => poissonNormalHolderCLM hα hα1 f

def filledNativeHalfConormalErrorJet : HalfIntervalC1Jet α :=
  halfCircleC1RestrictionCLM α
    (filledHalfConormalErrorC1Jet hd0 hd hα hα1 hδ hδ1 C U hRobin t θ0 hR hR1 f)

include hcentre in
theorem filledNativeHalfConormalErrorJet_value (x : NeckHalfAngle) :
    (filledNativeHalfConormalErrorJet hd0 hd hα hα1 hδ hδ1 C U hRobin t θ0 hR hR1 f).val.1 x=
      filledPhysicalCutScaledConormalTrace d k (t.val,θ0) (x.val : AddCircle (2*Real.pi)) R
        (filledPeriodizedHomogeneousSeed hd hα1.le hδ hδ1 t θ0 R f C U)-
        values (N).val.1 (x.val : AddCircle (2*Real.pi)) := by
  exact filledHalfConormalErrorC1Jet_value hd0 hd hα hα1 hδ hδ1 C U hRobin
    t hcentre θ0 hR hR1 f _
    (by rw [circleFirstCosine_real]; exact Real.cos_nonneg_of_mem_Icc x.property)

theorem filledNativeHalfConormalErrorJet_norm_le {L : ℝ}
    (htrace : ‖V‖+‖W‖≤holeBoundaryTraceErrorBound α δ L d t.val R ‖f‖) :
    ‖filledNativeHalfConormalErrorJet hd0 hd hα hα1 hδ hδ1 C U hRobin t θ0 hR hR1 f‖≤
      holeConormalErrorBound α δ L d t.val R ‖f‖ := by
  have hW : ‖W‖≤holeBoundaryTraceErrorBound α δ L d t.val R ‖f‖ := by
    linarith [norm_nonneg V]
  have hPN : ‖N‖≤|poissonNormalHolderConstant α| *‖f‖ :=
    ((poissonNormalHolderCLM hα hα1).le_opNorm f).trans
      (mul_le_mul_of_nonneg_right ((norm_poissonNormalHolderCLM_le hα hα1).trans (le_abs_self _)) (norm_nonneg f))
  have hb := norm_filledHalfConormalErrorC1Jet_le hd0 hd hα hα1 hδ hδ1 C U hRobin t θ0 hR hR1 f
  exact (norm_halfCircleC1RestrictionCLM_apply_le α _).trans
    (hb.trans (add_le_add
      (mul_le_mul_of_nonneg_left (add_le_add hPN hW) (by positivity : 0≤256*(1+2*Real.exp 2)*R)) hW))

end
end Steklov.Realization.Analytic
