module

public import SteklovLean.Realization.Analytic.HalfCutNeumannTraces
public import SteklovLean.Realization.Analytic.LogPoleCompatibleIntrinsicTrace
public import SteklovLean.Realization.Analytic.LogPoleRegularTrace

@[expose] public section

/-! (eq:monopole) at the own cut, half centres: the logarithmic field with cut radius `R` equals `log R + K` on the cut up
to `O*(R)`, and its scaled conormal derivative is `-1` up to `O*(R)`, where `K` does not depend on `R`. -/

noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set Interface
local instance localInstance_70140fba_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

section
variable {d δ : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
  (hδ : 0 < δ) (hδ1 : δ < 1) (t : Ici (filledDoublingA d)) (θ0 : ℝ)

/-- The regular constant `K_jj` of the monopole at its own centre: minus the regular value of the correction. -/
def logPoleOwnConstant : ℝ :=
  -logPoleRegularValue hd0 hd hα hα1 hδ hδ1 t θ0
    ((⟨filledDoublingA d, le_refl (filledDoublingA d)⟩ : Ici (filledDoublingA d)), (θ0 : AddCircle (2 * Real.pi)))

/-- The constant in the trace errors of the monopole. -/
def logPoleTraceConstant (δ L d t : ℝ) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) : ℝ :=
  320 * (512 * (4000 * (logPoleJetBound δ L d hα1 + logPoleRegularRate δ L d t (filledDoublingA d + 3) hα1)))

/-- **(eq:monopole) at the own cut.** -/
theorem logPoleHomogeneousField_own_traces (hcentre : t.val = filledDoublingA d) {L : ℝ}
    (ht : t.val ≤ filledDoublingT d + L) {R : ℝ} (hR : 0 < R) (hR1 : R < 1) :
    HalfCutNeumannTraces α d t.val θ0 R (logPoleHomogeneousField hd0 hd hα hα1 hδ hδ1 t θ0 hR hR1.le)
      (fun _ => Real.log R + logPoleOwnConstant hd0 hd hα hα1 hδ hδ1 t θ0) (fun _ => -1)
      ((256 * (1 + 2 * Real.exp 2) + 1) * (logPoleTraceConstant δ L d t.val hα1.le * (R * (1 + |Real.log R|) ^ 3)) +
        64 * (1 + 2 * Real.exp 2) * R) := by
  let z := logPoleFilledCorrection hd0 hd hα hα1 hδ hδ1 t θ0 hR hR1.le
  let hB := logPoleFilledCorrection_robin hd0 hd hα hα1 hδ hδ1 t θ0 hR hR1.le
  let hk := filledDoublingScale_pos hd0.le hd t.property
  let hklo := le_trans (filledDoublingC_lower hd) (filledDoublingScale_lower hd0.le hd t.property)
  let K := logPoleRegularValue hd0 hd hα hα1 hδ hδ1 t θ0
    ((⟨filledDoublingA d, le_refl (filledDoublingA d)⟩ : Ici (filledDoublingA d)), (θ0 : AddCircle (2 * Real.pi)))
  let VC := filledNativeBoundaryCircleValueJet hd0.le hd hα hα1.le hδ.le hδ1.le z.1 z.2 hB hk hklo hR.le hR1.le θ0
  let WC := filledNativeBoundaryCircleNormalJet hd0.le hd hα hα1.le hδ.le hδ1.le z.1 z.2 hB hk hklo hR.le hR1.le θ0
  have hmain : ‖VC - circleC2ConstantJet α K‖ + ‖WC‖ ≤
      logPoleTraceConstant δ L d t.val hα1.le * (R * (1 + |Real.log R|) ^ 3) :=
    logPoleCorrection_trace_sub_regularValue_le hd0 hd hα hα1 hδ hδ1 t θ0 hcentre ht hk hklo θ0 hR hR1.le
  have hE := receivingNativeHalfConormalJet_norm_le hd0.le hd hα hα1.le hδ.le hδ1.le z.1 z.2 hB t θ0 hR.le hR1.le
  have hN := norm_logPoleHalfIntrinsicNormalErrorJet_le hd0 hd hα hα1 hδ hδ1 t θ0 hR hR1
  have hV : ‖halfCircleC2RestrictionCLM α (VC - circleC2ConstantJet α K)‖ ≤ ‖VC - circleC2ConstantJet α K‖ :=
    norm_halfCircleC2RestrictionCLM_apply_le α _
  refine ⟨-halfCircleC2RestrictionCLM α (VC - circleC2ConstantJet α K),
    logPoleHalfIntrinsicNormalErrorJet hd0 hd hα hα1 hδ hδ1 t θ0 hR hR1,
    (halfNeumannC2Submodule α).neg_mem (boundaryValue_sub_constant_mem_neumann hk hklo hR.le hR1.le θ0 hα hα1.le _ _ K),
    ?_, fun x => ⟨?_, ?_⟩⟩
  · rw [norm_neg]
    have hW : (256 * (1 + 2 * Real.exp 2) * R + 1) * ‖WC‖ ≤ (256 * (1 + 2 * Real.exp 2) + 1) * ‖WC‖ :=
      mul_le_mul_of_nonneg_right (by nlinarith [Real.exp_pos 2]) (norm_nonneg _)
    have hV2 : ‖VC - circleC2ConstantJet α K‖ ≤ (256 * (1 + 2 * Real.exp 2) + 1) * ‖VC - circleC2ConstantJet α K‖ :=
      le_mul_of_one_le_left (norm_nonneg _) (by nlinarith [Real.exp_pos 2])
    have hm := mul_le_mul_of_nonneg_left hmain (by positivity : 0 ≤ 256 * (1 + 2 * Real.exp 2) + 1)
    rw [mul_add] at hm
    have hE' := hE.trans hW
    linarith
  · have h := logPoleCorrectedHalfValueJet_reading hd0 hd hα hα1 hδ hδ1 t θ0 hR hR1 hcentre x
    refine h.symm.trans ?_
    change Real.log R + -(VC.val.1 (x.val : AddCircle (2 * Real.pi))) =
      (Real.log R + -K) + -(VC.val.1 (x.val : AddCircle (2 * Real.pi)) - K)
    ring
  · exact (logPoleCorrectedHalfIntrinsicNormalJet_reading hd0 hd hα hα1 hδ hδ1 t θ0 hR hR1 hcentre x).symm

end


end Steklov.Realization.Analytic
