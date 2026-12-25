module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import SteklovLean.ImmersionCoordinates

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.ImmersionInducedMetric
end SteklovLean.ImmersionInducedMetric
namespace SteklovLean.ImmersionPullbackMetric
end SteklovLean.ImmersionPullbackMetric

@[expose] public section

/-!
# Changing the ambient Euclidean frame of a genuine immersion

An affine Euclidean isometry preserves the actual immersion property and the
induced metric. Translations are retained in position and disappear only after
differentiation. No common frame for different regular ends is assumed.
-/

noncomputable section

open Manifold Set
open scoped ContDiff Manifold

namespace SteklovLean.ImmersionEuclideanFrame

open ImmersionCoordinates ImmersionInducedMetric ImmersionPullbackMetric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M]

theorem frame_contMDiff (e : Ambient3 ≃ᵃⁱ[ℝ] Ambient3) (n : WithTop ℕ∞) :
    ContMDiff 𝓘(ℝ, Ambient3) 𝓘(ℝ, Ambient3) n e :=
  e.toAffineIsometry.toContinuousAffineMap.contDiff.contMDiff

theorem postcompose_at {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : M → Ambient3} {p : M}
    (h : IsImmersionAtOfComplement V I 𝓘(ℝ, Ambient3) 2 f p)
    (e : Ambient3 ≃ᵃⁱ[ℝ] Ambient3) :
    IsImmersionAtOfComplement V I 𝓘(ℝ, Ambient3) 2 (e ∘ f) p := by
  let ψ := e.symm.toHomeomorph.toOpenPartialHomeomorph.trans h.codChart
  have hsource : ψ.source = e.symm ⁻¹' h.codChart.source := by
    simp [ψ]
  have htarget : ψ.target = h.codChart.target := by
    simp [ψ]
  have hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Ambient3) 2 Ambient3 := by
    apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    · change ContMDiffOn _ _ 2 (h.codChart ∘ e.symm) ψ.source
      apply (contMDiffOn_of_mem_maximalAtlas h.codChart_mem_maximalAtlas).comp
        (frame_contMDiff e.symm 2).contMDiffOn
      intro z hz
      exact (show z ∈ e.symm ⁻¹' h.codChart.source from hsource ▸ hz)
    · change ContMDiffOn _ _ 2 (e ∘ h.codChart.symm) ψ.target
      rw [htarget]
      exact (frame_contMDiff e 2).comp_contMDiffOn
        (contMDiffOn_symm_of_mem_maximalAtlas h.codChart_mem_maximalAtlas)
  refine IsImmersionAtOfComplement.mk_of_charts h.equiv h.domChart ψ
    h.mem_domChart_source ?_ h.domChart_mem_maximalAtlas hψ ?_ ?_
  · rw [hsource]
    simpa using h.mem_codChart_source
  · intro q hq
    change e (f q) ∈ ψ.source
    rw [hsource]
    simpa using h.source_subset_preimage_source hq
  · intro y hy
    simpa [ψ, Function.comp_def, OpenPartialHomeomorph.extend] using h.writtenInCharts hy

/-- Postcomposition by an affine Euclidean isometry preserves the genuine
Mathlib immersion property, using transformed codomain charts. -/
theorem isImmersion_postcompose (F : C2Immersion (M := M) I)
    (e : Ambient3 ≃ᵃⁱ[ℝ] Ambient3) :
    IsImmersion I 𝓘(ℝ, Ambient3) 2 (e ∘ F.toFun) := by
  have h : IsImmersionOfComplement F.isImmersion.complement I 𝓘(ℝ, Ambient3) 2
      (e ∘ F.toFun) := fun p ↦
    postcompose_at (F.isImmersion.isImmersionOfComplement_complement p) e
  exact h.isImmersion


end SteklovLean.ImmersionEuclideanFrame


