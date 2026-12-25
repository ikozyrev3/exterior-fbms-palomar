module

public import SteklovLean.Realization.Analytic.NeckHalfHaarIntegral
public import SteklovLean.Realization.Analytic.NeckHalfWaistGauge

@[expose] public section

/-! The actual half-neck gauge with the normalized interval Fourier coefficient. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Interface Set

theorem halfNeckParticularJet_angularInvariant (χ : ForceProfileCutoff) {S : ℝ} (hS : 1 ≤ S)
    {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : HalfAngularSource S α) (g : ℝ) :
    neckC2AngularReflectionCLM (show 0 ≤ S by linarith) α (halfNeckParticularJet χ hS hα0 hα1 q g) =
      halfNeckParticularJet χ hS hα0 hα1 q g :=
  neckAngularNeumannProjectionCLM_invariant (show 0 ≤ S by linarith) α _

def halfNeckSineWaistIntegral (χ : ForceProfileCutoff) {S : ℝ} (hS : 1 ≤ S)
    {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : HalfAngularSource S α) (g : ℝ) : ℝ :=
  (2/Real.pi)*∫ x in (-(Real.pi/2))..(Real.pi/2), Real.sin x*
    values (halfNeckParticularJet χ hS hα0 hα1 q g).val.1
      (⟨0,by linarith,by linarith⟩,(x : AddCircle (2*Real.pi)))

theorem halfNeckSineWaistIntegral_eq_gauge (χ : ForceProfileCutoff) {S : ℝ} (hS : 1 ≤ S)
    {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : HalfAngularSource S α) (g : ℝ) :
    halfNeckSineWaistIntegral χ hS hα0 hα1 q g = g := by
  let U := halfNeckParticularJet χ hS hα0 hα1 q g
  let z : Icc (-S) S := ⟨0,by linarith,by linarith⟩
  let F := neckSourceAngularSliceCLM α z U.val.1
  have hU := halfNeckParticularJet_angularInvariant χ hS hα0 hα1 q g
  have hF : ∀ θ : AddCircle (2*Real.pi), F ((Real.pi : AddCircle (2*Real.pi))-θ) = F θ := by
    intro θ
    have h := congrArg (fun V : NeckC2HolderJet (show 0 ≤ S by linarith) α => values V.val.1 (z,θ)) hU
    exact h
  have hi := first_sine_coefficient_eq_half_integral F hF
  have hg := halfNeckParticularJet_first_sine_waist_gauge χ hS hα0 hα1 q g
  exact hi.symm.trans hg

end Steklov.Realization.Analytic.Neck
