module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import SteklovLean.Realization.Finite.ArticlePunctureLimit
public import SteklovLean.Realization.Finite.ArticleTypeRank
public import SteklovLean.Realization.Finite.BoundaryAttachmentTransport
public import SteklovLean.Realization.Finite.CircleFamilyDecomposition

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.FinitePunctureCompactness
end SteklovLean.FinitePunctureCompactness
namespace SteklovLean.FinitePunctureHausdorff
end SteklovLean.FinitePunctureHausdorff

@[expose] public section

noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder isCompact_time_truncation)
open FinitePunctureCompactness FinitePunctureHausdorff
open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureOpenCharts

open scoped Cardinal

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [T2Space Y] [T2Space Z] {i : X → Y} {j : X → Z} {b c : ℕ}

omit [TopologicalSpace X] in
theorem cap_transport_image (D : Set X) (e : Y ≃ₜ Z) (he : ∀ x, e (i x) = j x)
    (A : BoundaryCircleParametrization Y b (i '' D))
    (B : BoundaryCircleParametrization Z c (j '' D)) :
    Nonempty (FiniteBoundaryCap A ≃ₜ FiniteBoundaryCap B) := by
  have eq : e '' (i '' D) = j '' D := by
    rw [image_image]
    exact congrArg (· '' D) (show e ∘ i = j from funext he)
  let u := (e.image (i '' D)).trans (Homeomorph.setCongr eq)
  let h := (boundaryCircleHomeomorph A).trans (u.trans (boundaryCircleHomeomorph B).symm)
  have eh (p) : e (A.map p) = B.map (h p) := by
    exact congrArg Subtype.val ((boundaryCircleHomeomorph B).apply_symm_apply
      (u (boundaryCircleHomeomorph A p))).symm
  exact ⟨BoundaryAttachment.transportHomeomorph A.map (finiteCapBoundary b)
    A.injective (finiteCapBoundary_injective b) B.map (finiteCapBoundary c)
    B.injective (finiteCapBoundary_injective c) h e (circleFamilyDiskExtension h)
    eh (circleFamilyDiskExtension_boundary h)⟩

def markedCapRank (D : Set X) (n : ℕ) :=
  ∀ (N : Type) [TopologicalSpace N] [CompactSpace N] [T2Space N] (f : X → N),
    IsEmbedding f → DenseRange f → punctureCharts f →
    ∀ (m : ℕ) (A : BoundaryCircleParametrization N m (f '' D)),
      firstRationalRank (FiniteBoundaryCap A) = ↑n

theorem markedCapRank_iff [CompactSpace Y] (D : Set X) (hi : IsEmbedding i)
    (hd : DenseRange i) (hp : punctureCharts i)
    (A : BoundaryCircleParametrization Y b (i '' D)) (n : ℕ) :
    markedCapRank D n ↔ firstRationalRank (FiniteBoundaryCap A) = ↑n := by
  refine ⟨fun h => h Y i hi hd hp b A,?_⟩
  intro h N _ _ _ f hf hd' hp' m B
  obtain ⟨e,he⟩ := punctureCharts.compare hf hd' hi hd hp' hp
  obtain ⟨u⟩ := cap_transport_image D e he B A
  exact (firstRationalRank_homeomorph u).trans h


omit [T2Space Y] in
theorem cap_rank_congr {S T : Set Y} (h : S = T) (n : ℕ) (m : ℕ)
    (g : ∀ A : BoundaryCircleParametrization Y m S, firstRationalRank (FiniteBoundaryCap A) = ↑n) :
    ∀ A : BoundaryCircleParametrization Y m T, firstRationalRank (FiniteBoundaryCap A) = ↑n := by
  subst T
  exact g

omit [T2Space Y] in
theorem markedCapRank.transport {D : Set X} {E : Set Y} {n : ℕ}
    (h : markedCapRank D n) (e : X ≃ₜ Y) (he : e '' D = E) : markedCapRank E n := by
  intro N _ _ _ f hf hd hp m A
  have eq : range (f ∘ e) = range f := e.surjective.range_comp f
  have hp' : punctureCharts (f ∘ e) := by unfold punctureCharts; rw [eq]; exact hp
  have hd' : DenseRange (f ∘ e) := by
    intro z
    rw [eq]
    exact hd z
  have hD : (f ∘ e) '' D = f '' E := by rw [image_comp,he]
  have g := h N (f ∘ e) (hf.comp e.isEmbedding) hd' hp' m
  exact cap_rank_congr hD n m g A

end SteklovLean.Realization.Finite.BridgeScale
