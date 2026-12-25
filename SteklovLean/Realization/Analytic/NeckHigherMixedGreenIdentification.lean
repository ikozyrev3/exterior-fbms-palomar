module

public import SteklovLean.Realization.Analytic.NeckGlobalPoissonMixedGreen
public import SteklovLean.Realization.Analytic.NeckHigherFlatLowMoments

@[expose] public section

/-! Original finite-neck first radial coefficients identify the mixed integral and its exact boundary correction. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic.Neck
open Holder Set
local instance localInstance_0d413f82_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem angularParticularMode_half_first_eq_finiteFlatGreen {S s : ℝ} (hS : 1 ≤ S)
    (hs : s ∈ Ioo (-S) S) {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1)
    (q : AngularSource S α) (sine : Bool) (k : ℕ) :
    deriv (angularParticularMode (show 0 ≤ S by linarith) q sine (k+2)) s/2 =
      finiteFlatGreenFirst ((k+2 : ℕ) : ℝ) S (higherFlatMomentSource hS hα0 hα1 q sine (k+2)) s := by
  have hu := angularParticularMode_c2 (show 0 ≤ S by linarith) q sine (k+2) (by omega)
  have he : (fun x => angularParticularMode (show 0 ≤ S by linarith) q sine (k+2) x/2) =ᶠ[𝓝 s]
      finiteFlatGreen ((k+2 : ℕ) : ℝ) S (higherFlatMomentSource hS hα0 hα1 q sine (k+2)) := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with x hx
    exact angularParticularMode_eq_finiteFlatGreen hS hα0 hα1 q sine k x ⟨hx.1.le,hx.2.le⟩
  have h := he.deriv_eq
  rw [((hu.differentiable (by norm_num) s).hasDerivAt.div_const 2).deriv,
    (hasDerivAt_finiteFlatGreen (by positivity) S _ s).deriv] at h
  exact h

theorem higherMixedMoment_eq_integral_sub_boundary {S s : ℝ} (hS : 1 ≤ S)
    (hs : s ∈ Ioo (-S) S) {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1)
    (q : AngularSource S α) (sine : Bool) (k : ℕ) :
    (if sine then -((k+2 : ℕ) : ℝ) else ((k+2 : ℕ) : ℝ))*
      (deriv (angularParticularMode (show 0 ≤ S by linarith) q (!sine) (k+2)) s/2) =
      continuousAngularMomentCLM sine ((k+2 : ℕ) : ℤ)
        (globalPoissonMixedDefectBochner
          (neckGlobalSourceExtensionCLM (show 0 ≤ S by linarith) α (higherAngularFlatSource hS hα0 hα1 q)) s) -
      (if sine then -((k+2 : ℕ) : ℝ) else ((k+2 : ℕ) : ℝ))*
        flatBoundaryCorrectionFirst ((k+2 : ℕ) : ℝ) S
          (wholeLineFlatGreen ((k+2 : ℕ) : ℝ) (higherFlatMomentSource hS hα0 hα1 q (!sine) (k+2)) (-S))
          (wholeLineFlatGreen ((k+2 : ℕ) : ℝ) (higherFlatMomentSource hS hα0 hα1 q (!sine) (k+2)) S) s := by
  rw [angularParticularMode_half_first_eq_finiteFlatGreen hS hs hα0 hα1 q (!sine) k,
    globalPoissonMixedDefectBochner_moment_eq_GreenFirst hα0 _ s sine (by omega : 0 < k+2)]
  dsimp only [finiteFlatGreenFirst,higherFlatMomentSource]
  ring

theorem higherMixedBochner_low_moment {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (q : AngularSource S α)
    (s : ℝ) (sine : Bool) (n : Fin 2) :
    continuousAngularMomentCLM sine (n.val : ℤ)
      (globalPoissonMixedDefectBochner
        (neckGlobalSourceExtensionCLM (show 0 ≤ S by linarith) α (higherAngularFlatSource hS hα0 hα1 q)) s) = 0 :=
  globalPoissonMixedDefectBochner_zero_of_source hα0 _ s sine n.val
    (fun t => higherFlatContinuedSource_low_moment hS hα0 hα1 q t (!sine) n)

end Steklov.Realization.Analytic.Neck
