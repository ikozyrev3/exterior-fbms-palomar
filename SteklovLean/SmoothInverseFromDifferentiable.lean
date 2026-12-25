module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

@[expose] public section

/-! # Smoothness of an already constructed differentiable inverse

For an open partial homeomorphism, differentiability in both directions
proves invertibility of its actual derivative. Smoothness of the forward map
therefore upgrades the same inverse, without selecting a different chart.
This is the local analytic step needed to upgrade regular-end charts.
-/
noncomputable section
open Filter
open scoped ContDiff Topology
namespace SteklovLean.SmoothInverseFromDifferentiable

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [CompleteSpace E] in
/-- Coordinate representatives need only be inverse near their base points;
no globally bundled open partial homeomorphism is required. -/
theorem derivative_inverse_of_eventuallyEq (f : E → F) (g : F → E) {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (f x))
    (hleft : g ∘ f =ᶠ[𝓝 x] id) (hright : f ∘ g =ᶠ[𝓝 (f x)] id) :
    (fderiv ℝ g (f x)).comp (fderiv ℝ f x) = ContinuousLinearMap.id ℝ E ∧
    (fderiv ℝ f x).comp (fderiv ℝ g (f x)) = ContinuousLinearMap.id ℝ F := by
  have hx : g (f x) = x := hleft.self_of_nhds
  constructor
  · exact ((hg.hasFDerivAt.comp x hf.hasFDerivAt).congr_of_eventuallyEq
      hleft.symm).unique (hasFDerivAt_id x)
  · have hf' : HasFDerivAt f (fderiv ℝ f x) (g (f x)) := by
      rw [hx]
      exact hf.hasFDerivAt
    exact ((hf'.comp (f x) hg.hasFDerivAt).congr_of_eventuallyEq
      hright.symm).unique (hasFDerivAt_id (f x))

/-- Smoothness of the actual coordinate inverse follows from the two local
inverse identities. The inverse produced by Mathlib is used only to prove
regularity of `g`, not to replace the geometrically prescribed map. -/
theorem contDiffAt_inverse_of_eventuallyEq (f : E → F) (g : F → E) {x : E}
    {n : WithTop ℕ∞} (hn : n ≠ 0) (hf : ContDiffAt ℝ n f x)
    (hdf : DifferentiableAt ℝ f x) (hdg : DifferentiableAt ℝ g (f x))
    (hleft : g ∘ f =ᶠ[𝓝 x] id) (hright : f ∘ g =ᶠ[𝓝 (f x)] id) :
    ContDiffAt ℝ n g (f x) := by
  obtain ⟨hl, hr⟩ := derivative_inverse_of_eventuallyEq f g hdf hdg hleft hright
  let L := ContinuousLinearEquiv.equivOfInverse'
    (fderiv ℝ f x) (fderiv ℝ g (f x)) hr hl
  have hL : (L : E →L[ℝ] F) = fderiv ℝ f x := by
    ext v
    rfl
  have hf' : HasFDerivAt f (L : E →L[ℝ] F) x := by
    rw [hL]
    exact hdf.hasFDerivAt
  have heq : g =ᶠ[𝓝 (f x)] hf.localInverse hf' hn :=
    (hf.hasStrictFDerivAt' hf' hn).localInverse_unique hleft
  exact (hf.to_localInverse hf' hn).congr_of_eventuallyEq heq


end SteklovLean.SmoothInverseFromDifferentiable


