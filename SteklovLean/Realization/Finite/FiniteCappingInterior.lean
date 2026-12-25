module

public import SteklovLean.Realization.Finite.BoundaryAttachmentInterior
public import SteklovLean.Realization.Finite.FiniteBoundaryCapping

@[expose] public section

/-! The original interior as an open part of the actual finite disk cap. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology Manifold
namespace SteklovLean.Realization.Finite
variable {N : Type*} [TopologicalSpace N] [T2Space N] {b : ℕ} {D : Set N}
  (A : BoundaryCircleParametrization N b D)

theorem finiteCapInterior_isOpenEmbedding :
    IsOpenEmbedding (fun x : ↥(Dᶜ) => finiteCapOriginal A x) := by
  have hclosed : IsClosed (range A.map) := (isCompact_range A.continuous).isClosed
  have h := BoundaryAttachment.originalInterior_isOpenEmbedding
    A.map (finiteCapBoundary b) A.injective (finiteCapBoundary_injective b) hclosed
  change IsOpenEmbedding (fun x : ↥((range A.map)ᶜ) => finiteCapOriginal A x) at h
  rw [A.range_eq] at h
  exact h


end SteklovLean.Realization.Finite


