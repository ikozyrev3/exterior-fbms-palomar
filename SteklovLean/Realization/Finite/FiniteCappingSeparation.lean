module

public import SteklovLean.Realization.Finite.CompactBoundaryAttachment
public import SteklovLean.Realization.Finite.FiniteBoundaryCapping

@[expose] public section

/-! Separation and closed embeddings for the actual finite disk cap. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
namespace SteklovLean.Realization.Finite
variable {N : Type*} [TopologicalSpace N] [T2Space N] {b : ℕ} {D : Set N}
  (A : BoundaryCircleParametrization N b D)

theorem finiteCapOriginal_isClosedEmbedding : IsClosedEmbedding (finiteCapOriginal A) :=
  BoundaryAttachment.original_isClosedEmbedding A.map (finiteCapBoundary b)
    A.injective (finiteCapBoundary_injective b) A.continuous (finiteCapBoundary_continuous b)

theorem finiteCapDisks_isClosedEmbedding :
    IsClosedEmbedding (fun p : Fin b × BoundaryCapDisk => finiteCapDisk A p.1 p.2) :=
  BoundaryAttachment.attached_isClosedEmbedding A.map (finiteCapBoundary b)
    A.injective (finiteCapBoundary_injective b) A.continuous (finiteCapBoundary_continuous b)

theorem finiteCap_hausdorff [CompactSpace N] : T2Space (FiniteBoundaryCap A) :=
  BoundaryAttachment.hausdorff A.map (finiteCapBoundary b)
    A.injective (finiteCapBoundary_injective b) A.continuous (finiteCapBoundary_continuous b)


end SteklovLean.Realization.Finite


