module

public import SteklovLean.CircleFourierL2
public import SteklovLean.Realization.Analytic.NeckAngularReflectionMoments
public import SteklovLean.Realization.Analytic.NeckHalfParticular

@[expose] public section

/-! Exact surviving first-sine waist gauge of the actual reflected half particular.
The normalized half-interval integral adapter is separate from this Haar-cover identity. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Interface Set

theorem halfNeckParticularJet_first_sine_waist_gauge (χ : ForceProfileCutoff) {S : ℝ} (hS : 1 ≤ S)
    {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : HalfAngularSource S α) (g : ℝ) :
    2*continuousAngularMomentCLM true 1
      (neckSourceAngularSliceCLM α ⟨0,by linarith,by linarith⟩
        (halfNeckParticularJet χ hS hα0 hα1 q g).val.1) = g := by
  let x := halfNeckParticularData q g
  let z : Icc (-S) S := ⟨0,by linarith,by linarith⟩
  let U := gaugedFullSourceCompatibleCLM χ hS hα0 hα1 x
  let V := gaugedLowSourceCompatibleCLM χ (show 0 < S by linarith) hα1.le x
  have hp := neckAngularNeumannProjectionCLM_first_sine_moment (show 0 ≤ S by linarith) U z
  have hl := gaugedFullSourceCompatibleCLM_low_moment χ hS hα0 hα1 x z true ⟨1,by decide⟩
  let F : C(AddCircle (2*Real.pi),ℝ) := ⟨realCirclePair (2*Real.pi) 1 0 g,continuous_realCirclePair _ _ _ _⟩
  have he : neckSourceAngularSliceCLM α z V.val.1 = F := by
    ext θ
    have h := gaugedLowSourceCompatibleCLM_waist χ (show 0 < S by linarith) hα1.le x θ
    simpa only [x,halfNeckParticularData,add_zero] using! h
  have hm : continuousAngularMomentCLM true 1 F = g/2 := by
    have h := realCirclePair_moment (2*Real.pi) 1 1 (by norm_num) (by norm_num) 0 g true
    simpa only [Nat.cast_one,ite_true] using! h
  change 2*continuousAngularMomentCLM true 1
    (neckSourceAngularSliceCLM α z (neckAngularNeumannProjectionCLM (show 0 ≤ S by linarith) α U).val.1) = _
  calc
    _ = 2*continuousAngularMomentCLM true 1 (neckSourceAngularSliceCLM α z U.val.1) := congrArg (fun a : ℝ => 2*a) hp
    _ = 2*continuousAngularMomentCLM true 1 (neckSourceAngularSliceCLM α z V.val.1) := congrArg (fun a : ℝ => 2*a) hl
    _ = g := by rw [he,hm]; ring


end Steklov.Realization.Analytic.Neck
