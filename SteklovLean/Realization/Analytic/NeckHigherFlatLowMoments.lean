module

public import SteklovLean.Realization.Analytic.NeckFlatInteriorRadialContribution
public import SteklovLean.Realization.Analytic.NeckHolderSliceReadings
public import SteklovLean.Realization.Analytic.NeckPoissonCorrectionJetDerivatives

@[expose] public section

/-! Genuine absence of low modes for the original continued flat source and reconstructed contribution. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set
local instance localInstance_6ba96810_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem higherFlatContinuedSource_low_moment {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (q : AngularSource S α)
    (s : ℝ) (sine : Bool) (n : Fin 2) :
    continuousAngularMomentCLM sine (n.val : ℤ) (globalSourceAngularSlice
      (neckGlobalSourceExtensionCLM (show 0 ≤ S by linarith) α
        (higherAngularFlatSource hS hα0 hα1 q)) s) = 0 := by
  have hSpos : 0 < S := by linarith
  let p : Icc (-S) S := projIcc (-S) S (by linarith) s
  let F : C(AddCircle (2*Real.pi),ℝ) := ⟨fun θ => angularHighSource q (p,θ),
    (continuous_angularHighSource q).comp (continuous_const.prodMk continuous_id)⟩
  let U : C(AddCircle (2*Real.pi),ℝ) := ⟨fun θ => higherAngularSum hSpos.le q (p,θ),
    (continuous_higherAngularSum hSpos q).comp (continuous_const.prodMk continuous_id)⟩
  have he : globalSourceAngularSlice
      (neckGlobalSourceExtensionCLM (show 0 ≤ S by linarith) α
        (higherAngularFlatSource hS hα0 hα1 q)) s = F-(2*neckPotential p.val) • U := by
    ext θ
    change values (higherAngularFlatSource hS hα0 hα1 q) (p,θ) = _
    rw [higherAngularFlatSource_values]
    rfl
  rw [he,map_sub,map_smul]
  change angularMoment (2*Real.pi) (fun θ => angularHighSource q (p,θ)) sine (n.val : ℤ)-
    (2*neckPotential p.val)*angularMoment (2*Real.pi) (fun θ => higherAngularSum hSpos.le q (p,θ)) sine (n.val : ℤ) = 0
  rw [angularHighSource_low_moment q p sine n.val n.isLt,
    higherAngularHeight_low_moment hSpos q p sine n.val n.isLt,mul_zero,sub_zero]

theorem globalSymmetricPoissonDefect_low_of_source {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (q : Source GlobalAngularCylinder α) (s : ℝ) (sine : Bool) (n : Fin 2)
    (hq : ∀ t, continuousAngularMomentCLM sine (n.val : ℤ) (globalSourceAngularSlice q t) = 0) :
    continuousAngularMomentCLM sine (n.val : ℤ) (globalSymmetricPoissonDefect q s) = 0 := by
  unfold globalSymmetricPoissonDefect
  rw [map_smul,map_add]
  change (1/2 : ℝ)*(_+_) = 0
  rw [globalPoissonRadialDefectBochner_moment_eq_original hα0,
    globalPoissonRadialDefectBochner_moment_eq_original hα0,
    angularMoment_globalPoissonRadialDefectIntegral_zero_of_source hα0 q s sine n.val hq,
    angularMoment_globalPoissonRadialDefectIntegral_zero_of_source hα0 (globalReflectionSource q) (-s) sine n.val
      (fun t => by rw [globalSourceAngularSlice_reflection]; exact hq (-t))]
  ring

theorem higherFlatInteriorRadialContribution_low_moment {S δ s : ℝ}
    (hS : 1 ≤ S) (hδ : 0 < δ) (hs : s ∈ Icc (-S+δ) (S-δ))
    {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1)
    (q : AngularSource S α) (sine : Bool) (n : Fin 2) :
    continuousAngularMomentCLM sine (n.val : ℤ)
      (globalFlatInteriorRadialContribution S
        (neckGlobalSourceExtensionCLM (show 0 ≤ S by linarith) α
          (higherAngularFlatSource hS hα0 hα1 q)) s) = 0 := by
  unfold globalFlatInteriorRadialContribution
  rw [map_sub,globalFlatBoundaryHessianCircle_low_moment (show 0 < S by linarith) hδ hs,
    globalSymmetricPoissonDefect_low_of_source hα0 _ s sine n
      (fun t => higherFlatContinuedSource_low_moment hS hα0 hα1 q t sine n),sub_zero]

end Steklov.Realization.Analytic.Neck
