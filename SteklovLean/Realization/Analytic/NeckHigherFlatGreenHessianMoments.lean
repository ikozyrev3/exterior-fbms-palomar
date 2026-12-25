module

public import SteklovLean.Realization.Analytic.NeckGlobalSymmetricPoissonDefect
public import SteklovLean.Realization.Analytic.NeckHigherFlatGreenIdentification

@[expose] public section

/-! Original modal second derivatives equal the genuine symmetric integral minus boundary correction. -/
noncomputable section
open scoped NNReal BoundedContinuousFunction Topology
namespace Steklov.Realization.Analytic.Neck
open Holder Set
local instance localInstance_e1d5111e_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem finiteFlatGreen_second_deriv_eq {k : ℝ} (hk : 0 < k) (S : ℝ) (q : ℝ →ᵇ ℝ) (s : ℝ) :
    deriv (deriv (finiteFlatGreen k S q)) s = deriv (deriv (wholeLineFlatGreen k q)) s -
      k^2*flatBoundaryCorrection k S (wholeLineFlatGreen k q (-S)) (wholeLineFlatGreen k q S) s := by
  have hf := finiteFlatGreen_equation hk S q s
  have hw := wholeLineFlatGreen_equation hk q s
  change deriv (deriv (finiteFlatGreen k S q)) s-k^2*(wholeLineFlatGreen k q s-
    flatBoundaryCorrection k S (wholeLineFlatGreen k q (-S)) (wholeLineFlatGreen k q S) s) = q s at hf
  linarith only [hf,hw]


theorem angularParticularMode_half_second_deriv_eq_finiteFlatGreen {S : ℝ}
    (hS : 1 ≤ S) {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1)
    (q : AngularSource S α) (sine : Bool) (k : ℕ) (s : ℝ) (hs : s ∈ Ioo (-S) S) :
    deriv (deriv (fun t => angularParticularMode (show 0 ≤ S by linarith) q sine (k+2) t/2)) s =
      deriv (deriv (finiteFlatGreen ((k+2 : ℕ) : ℝ) S
        (higherFlatMomentSource hS hα0 hα1 q sine (k+2)))) s := by
  have he : (fun t => angularParticularMode (show 0 ≤ S by linarith) q sine (k+2) t/2) =ᶠ[𝓝 s]
      finiteFlatGreen ((k+2 : ℕ) : ℝ) S (higherFlatMomentSource hS hα0 hα1 q sine (k+2)) := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
    exact angularParticularMode_eq_finiteFlatGreen hS hα0 hα1 q sine k t ⟨ht.1.le,ht.2.le⟩
  exact he.deriv.deriv_eq

theorem angularParticularMode_half_second_deriv_eq_Poisson {S : ℝ}
    (hS : 1 ≤ S) {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1)
    (q : AngularSource S α) (sine : Bool) (k : ℕ) (s : ℝ) (hs : s ∈ Ioo (-S) S) :
    deriv (deriv (fun t => angularParticularMode (show 0 ≤ S by linarith) q sine (k+2) t/2)) s =
      continuousAngularMomentCLM sine ((k+2 : ℕ) : ℤ)
        (globalSymmetricPoissonDefect
          (neckGlobalSourceExtensionCLM (show 0 ≤ S by linarith) α
            (higherAngularFlatSource hS hα0 hα1 q)) s) -
      ((k+2 : ℕ) : ℝ)^2 * flatBoundaryCorrection ((k+2 : ℕ) : ℝ) S
        (wholeLineFlatGreen ((k+2 : ℕ) : ℝ) (higherFlatMomentSource hS hα0 hα1 q sine (k+2)) (-S))
        (wholeLineFlatGreen ((k+2 : ℕ) : ℝ) (higherFlatMomentSource hS hα0 hα1 q sine (k+2)) S) s := by
  rw [angularParticularMode_half_second_deriv_eq_finiteFlatGreen hS hα0 hα1 q sine k s hs,
    finiteFlatGreen_second_deriv_eq (by positivity),
    globalSymmetricPoissonDefect_moment_eq_second_deriv hα0 _ s sine (by omega : 0 < k+2)]
  rfl

end Steklov.Realization.Analytic.Neck
