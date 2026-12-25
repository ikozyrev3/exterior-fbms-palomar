module

public import SteklovLean.Realization.Finite.BoundaryCubicPhysicalAssembly
public import SteklovLean.Realization.Finite.BoundarySquarePhysicalClosedHolder
public import SteklovLean.Realization.Finite.BoundaryWeightedSquareAllJets
public import SteklovLean.Realization.Finite.NativeQuadraticPhysical

@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

/-- A vanishing smooth native coefficient times the actual centered square
series has the required weighted open and closed-side regularity. -/
theorem boundarySquare_vanishingWeight_native_quadratic_jets
    (f : ℝ × ℝ → ℝ) (hf : ContDiffAt ℝ ∞ f 0) (hf0 : f 0 = 0) :
    let P : ℝ × ℝ → ℝ := fun q => f q*(boundaryDampedSquareSeries q.1 q.2-boundaryDampedSquareSeries 0 0)
    NativeQuadraticJets P ∧ NativePuncturedSmooth P := by
  dsimp only
  exact ⟨boundaryDampedSquareSeries_centered_vanishingWeight_allJets f hf hf0,
    boundaryDampedSquareSeries_weighted_punctured_halfPlane_contDiffWithin f hf⟩

/-- The centered square series with any vanishing smooth native coefficient
has the full physical quadratic-logarithmic Hölder rate in a given inverse. -/
theorem boundarySquare_vanishingWeight_fixedPhysical_closed_holder
    {c : ℝ} (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) (θ : ℝ)
    (g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ)
    (hg : ContDiffAt ℝ ∞ (nativeBoundaryPhysicalInverse c θ g) 0)
    (hg0 : nativeBoundaryPhysicalInverse c θ g 0 = 0)
    (hgeom : ∀ᶠ x : ℝ × ℝ in 𝓝 0,
      nativeBoundaryHorizontal c θ (nativeBoundaryPhysicalInverse c θ g x) = x ∧
      (0 ≤ (nativeBoundaryPhysicalInverse c θ g x).1 ↔ 0 ≤ x.1) ∧
      (0 < (nativeBoundaryPhysicalInverse c θ g x).1 ↔ 0 < x.1))
    (f : ℝ × ℝ → ℝ) (hf : ContDiffAt ℝ ∞ f 0) (hf0 : f 0 = 0)
    (k : ℕ) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    let W := fun z : ℂ => nativeBoundaryPhysicalInverse c θ g (z.re,z.im)
    let P := fun z : ℂ => f (W z)*(boundaryDampedSquareSeries (W z).1 (W z).2-boundaryDampedSquareSeries 0 0)
    PhysicalQuadraticLogHolder k α P := by
  dsimp only
  let F : ℝ × ℝ → ℝ := fun q => f q*(boundaryDampedSquareSeries q.1 q.2-boundaryDampedSquareSeries 0 0)
  obtain ⟨hjets,hclosed⟩ := boundarySquare_vanishingWeight_native_quadratic_jets f hf hf0
  obtain ⟨B,hB,hP⟩ := nativeQuadratic_physical_jets F hjets hc hc1 θ g hg hg0
    (hgeom.mono (fun _ hx => ⟨hx.1,hx.2.2⟩)) (k+1)
  have hs := nativeQuadratic_physical_halfAnnulus_contDiff F hclosed hc hc1 θ g hg hg0
    (hgeom.mono (fun _ hx => ⟨hx.1,hx.2.1⟩)) (k+1)
  exact halfPlane_allJets_closed_holder k hB hα hα1 hP hs


end SteklovLean.Realization.Finite
