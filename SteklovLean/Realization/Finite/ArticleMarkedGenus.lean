module

public import SteklovLean.Realization.Finite.ArticleIntrinsicRank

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

open Manifold Bundle
open scoped Manifold ContDiff

theorem markedCapRank_iff_of_image {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] {i : X → Y} {D : Set X} {S : Set Y} {b : ℕ}
    (hi : IsEmbedding i) (hd : DenseRange i) (hp : punctureCharts i)
    (he : i '' D = S) (A : BoundaryCircleParametrization Y b S) (n : ℕ) :
    markedCapRank D n ↔ firstRationalRank (FiniteBoundaryCap A) = ↑n := by
  subst S
  exact markedCapRank_iff D hi hd hp A n

variable {M N : Type} {J : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace 2) M] [ChartedSpace (EuclideanHalfSpace 2) N]
  [IsManifold (𝓡∂ 2) ∞ M] [IsManifold (𝓡∂ 2) ∞ N] {ℓ b : ℕ}
  {g : ContMDiffRiemannianMetric (𝓡∂ 2) 1 (EuclideanSpace ℝ (Fin 2))
    (fun x : M ↦ TangentSpace (𝓡∂ 2) x)}
  (A : FiniteConformalCompactification M N J ℓ g)
  (B : BoundaryCircleParametrization N b ((𝓡∂ 2).boundary N))


end SteklovLean.Realization.Finite.BridgeScale
