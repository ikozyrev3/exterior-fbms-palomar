module

public import SteklovLean.Realization.Analytic.FilledNativeBoundaryCircle
public import SteklovLean.Realization.Analytic.HalfCutBoundaryDomain
public import SteklovLean.Realization.Analytic.NeckHalfC1Restriction
public import SteklovLean.Realization.Analytic.NeckHalfNeumannC2

@[expose] public section

/-! Genuine compatible C2/C1 half-cut error jets of the SAME native
correction. Restrictions retain endpoints; the normal reading is the
actual one-sided radial derivative of the corrected scalar lift. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_2b7ce4e8_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩
section
variable {d δ k R : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1)
    (hδ : 0≤δ) (hδ1 : δ≤1) (C : ℝ) (U : FilledC2HolderJet (filledDoublingA d) α)
    (hRobin : ∀ θ, filledWeightedEndRobin (filledDoublingC d) δ C U θ=0)
    (hk : 0<k) (hklo : 1/2≤k) (hR : 0≤R) (hR1 : R≤1) (θ0 : ℝ)
local notation "V" => filledNativeBoundaryCircleValueJet hd0 hd hα hα1 hδ hδ1 C U hRobin hk hklo hR hR1 θ0
local notation "W" => filledNativeBoundaryCircleNormalJet hd0 hd hα hα1 hδ hδ1 C U hRobin hk hklo hR hR1 θ0

def filledNativeHalfCutValueErrorJet : HalfIntervalC2Jet α :=
  -(halfCircleC2RestrictionCLM α V)

def filledNativeHalfCutNormalErrorJet : HalfIntervalC1Jet α :=
  halfCircleC1RestrictionCLM α W

theorem filledNativeHalfCutErrorJets_pair_norm_le :
    ‖filledNativeHalfCutValueErrorJet hd0 hd hα hα1 hδ hδ1 C U hRobin hk hklo hR hR1 θ0‖+
      ‖filledNativeHalfCutNormalErrorJet hd0 hd hα hα1 hδ hδ1 C U hRobin hk hklo hR hR1 θ0‖≤
      320*filledPhysicalScaledPatchC2Norm d hk (filledDoublingA d+3,θ0) R
        (filledBoundaryCirclePatch d k θ0)
        (filledNativeShiftedNeumannJet hd0 hd hα hα1 hδ hδ1 C U hRobin 3) := by
  unfold filledNativeHalfCutValueErrorJet filledNativeHalfCutNormalErrorJet
  rw [norm_neg]
  exact (add_le_add (norm_halfCircleC2RestrictionCLM_apply_le α V)
    (norm_halfCircleC1RestrictionCLM_apply_le α W)).trans
      (filledNativeBoundaryCircleJets_pair_norm_le hd0 hd hα hα1 hδ hδ1 C U hRobin hk hklo hR hR1 θ0)

theorem filledNativeHalfCutValueErrorJet_reading (x : NeckHalfAngle) :
    (filledNativeHalfCutValueErrorJet hd0 hd hα hα1 hδ hδ1 C U hRobin hk hklo hR hR1 θ0).val.1 x=
      -filledNativeOmegaCorrection hd hα1 hδ hδ1 C U
        (filledPhysicalRadialCurve k (filledDoublingA d,θ0) (x.val : AddCircle (2*Real.pi)) R) := by
  change -((V).val.1 (x.val : AddCircle (2*Real.pi)))=_
  congr 1
  exact filledNativeBoundaryCircleValueJet_reading hd0 hd hα hα1 hδ hδ1 C U hRobin hk hklo hR hR1 θ0 _
    (by rw [circleFirstCosine_real]; exact Real.cos_nonneg_of_mem_Icc x.property)

end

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

include hcentre in
theorem filledHalfLift_half_value_error_is_jet (x : NeckHalfAngle) :
    let hend := holePolarPoint_half_mem_end hk hR.le (t.val,θ0) hcentre x
    let p := filledDoublingPhysicalEndCylinderMap d k (t.val,θ0)
      ⟨holePolarPoint R 1 (x.val : AddCircle (2*Real.pi)),hend⟩
    filledHomogeneousQuotient hd hα1.le hδ hδ1 t θ0 R f C U p-
      f.val.1 (x.val : AddCircle (2*Real.pi))=
      (filledNativeHalfCutValueErrorJet hd0 hd hα hα1.le hδ hδ1 C U hRobin hk hklo hR.le hR1 θ0).val.1 x := by
  let hend := holePolarPoint_half_mem_end hk hR.le (t.val,θ0) hcentre x
  let p := filledDoublingPhysicalEndCylinderMap d k (t.val,θ0)
    ⟨holePolarPoint R 1 (x.val : AddCircle (2*Real.pi)),hend⟩
  have hr := filledNativeQuotientCorrection_real hd0 hd hα1.le hδ hδ1 C U p.1
    (filledPhysicalRadialCurve k (t.val,θ0) (x.val : AddCircle (2*Real.pi)) R).2
  change filledNativeQuotientCorrection hd hα1.le hδ hδ1 C U p=
    filledNativeOmegaCorrection hd hα1.le hδ hδ1 C U
      (filledPhysicalRadialCurve k (t.val,θ0) (x.val : AddCircle (2*Real.pi)) R) at hr
  have hcurve : filledPhysicalRadialCurve k (t.val,θ0) (x.val : AddCircle (2*Real.pi)) R=
      filledPhysicalRadialCurve k (filledDoublingA d,θ0) (x.val : AddCircle (2*Real.pi)) R := by
    exact congrArg (fun base : ℝ×ℝ => filledPhysicalRadialCurve k base (x.val : AddCircle (2*Real.pi)) R)
      (Prod.ext hcentre rfl)
  dsimp only
  rw [filledHomogeneousQuotient_cut_values hd0 hd hα1.le hδ hδ1 t θ0 hR hR1 f C U _ hend,
    sub_sub_cancel_left,filledNativeHalfCutValueErrorJet_reading]
  exact congrArg (fun v : ℝ => -v) (hr.trans (congrArg _ hcurve))


end
end Steklov.Realization.Analytic
