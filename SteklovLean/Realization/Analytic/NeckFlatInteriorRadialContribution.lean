module

public import SteklovLean.Realization.Analytic.NeckFlatBoundaryHessianMoments
public import SteklovLean.Realization.Analytic.NeckHigherFlatGreenHessianMoments

@[expose] public section

/-! A genuine continuous interior contribution with the original higher modal Hessians. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set
local instance localInstance_4fb0bb41_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def globalFlatInteriorRadialContribution {α : ℝ≥0} (S : ℝ) (q : Source GlobalAngularCylinder α)
    (s : ℝ) : C(AddCircle (2*Real.pi),ℝ) :=
  globalSymmetricPoissonDefect q s-globalFlatBoundaryHessianCircle S q s


theorem continuous_globalFlatInteriorRadialContribution_strip {S δ : ℝ} (hS : 0 < S)
    (hδ : 0 < δ) {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (q : Source GlobalAngularCylinder α) :
    Continuous (fun p : Icc (-S+δ) (S-δ) × AddCircle (2*Real.pi) =>
      globalFlatInteriorRadialContribution S q p.1.val p.2) := by
  change Continuous (fun p : Icc (-S+δ) (S-δ) × AddCircle (2*Real.pi) =>
    globalSymmetricPoissonDefect q p.1.val p.2-globalFlatBoundaryHessianCircle S q p.1.val p.2)
  exact ((continuous_globalSymmetricPoissonDefect hα0 q).comp
    (show Continuous (fun p : Icc (-S+δ) (S-δ) × AddCircle (2*Real.pi) => (p.1.val,p.2)) by fun_prop)).sub
    (continuous_globalFlatBoundaryHessianCircle_strip hS hδ q)

theorem higherAngularHalfMode_second_eq_interiorContribution {S δ s : ℝ}
    (hS : 1 ≤ S) (hδ : 0 < δ) (hs : s ∈ Icc (-S+δ) (S-δ))
    {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1)
    (q : AngularSource S α) (sine : Bool) (k : ℕ) :
    deriv (deriv (fun t => angularParticularMode (show 0 ≤ S by linarith) q sine (k+2) t/2)) s =
      continuousAngularMomentCLM sine ((k+2 : ℕ) : ℤ)
        (globalFlatInteriorRadialContribution S
          (neckGlobalSourceExtensionCLM (show 0 ≤ S by linarith) α
            (higherAngularFlatSource hS hα0 hα1 q)) s) := by
  unfold globalFlatInteriorRadialContribution
  rw [map_sub,globalFlatBoundaryHessianCircle_moment (show 0 < S by linarith) hδ hs]
  exact angularParticularMode_half_second_deriv_eq_Poisson hS hα0 hα1 q sine k s
    ⟨by linarith [hs.1],by linarith [hs.2]⟩

end Steklov.Realization.Analytic.Neck
