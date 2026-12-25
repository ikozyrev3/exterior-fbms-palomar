module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Topology.ShrinkingLemma
public import SteklovLean.Realization.Finite.ActualCompactCapAttachment
public import SteklovLean.Realization.Finite.IntrinsicOrientedNormal
public import SteklovLean.TransferredOriginalMetric

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.PhysicalBoundaryCapHausdorff
end SteklovLean.PhysicalBoundaryCapHausdorff

@[expose] public section

/-! Finite total intrinsic curvature of the ACTUAL smooth finite physical cap.
The compact core is explicitly constructed from the original immersion radius;
no compact-complement, regular-end or target-curvature hypothesis is assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Bundle Manifold MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace SteklovLean.Realization.Finite.CapFiniteCurvature
open PhysicalBoundaryCapPushout PhysicalBoundaryCapHausdorff FinitePhysicalBoundaryCaps
open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionPullbackMetric
open HigherCodimensionStandardExteriorFBMS (standardBasis)
universe u
variable {M : Type u} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {b : ℕ} (rim : (𝓡∂ 2).boundary M ≃ₜ RimFamily (fun _ : Fin b ↦ (1 : ℝ)))

/-- Transparent name for the SAME genuine TopCat pushout of the original
physical boundary and the actual finite closed disk family. -/
abbrev Carrier := attached
  (⟨Subtype.val,continuous_subtype_val⟩ : C((𝓡∂ 2).boundary M,M))
  (finiteCapSeam (fun _ : Fin b ↦ (1 : ℝ)) rim)

/-- Literal original inclusion, without changing carrier or coordinates. -/
abbrev originalMap : M → Carrier rim := oldInclusion
  (⟨Subtype.val,continuous_subtype_val⟩ : C((𝓡∂ 2).boundary M,M))
  (finiteCapSeam (fun _ : Fin b ↦ (1 : ℝ)) rim)


variable (F : C2Immersion 3 (M := M) (𝓡∂ 2)) (S : ArticleExteriorMinimalSurface F)


variable [MeasurableSpace (Carrier rim)] [BorelSpace (Carrier rim)]
  [SecondCountableTopology (Carrier rim)] [T2Space (Carrier rim)]
  [ChartedSpace (ℝ × ℝ) (Carrier rim)] [IsManifold 𝓘(ℝ,ℝ × ℝ) ∞ (Carrier rim)]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,ℝ × ℝ) ∞ (ℝ × ℝ)
    (fun p : Carrier rim ↦ TangentSpace 𝓘(ℝ,ℝ × ℝ) p))
  (ho : ContMDiff (𝓡∂ 2) 𝓘(ℝ,ℝ × ℝ) ∞ (originalMap rim))
  (hMetric : ∀ x : M, ∀ v w : TangentSpace (𝓡∂ 2) x,
    g.inner (originalMap rim x)
      (mfderiv (𝓡∂ 2) 𝓘(ℝ,ℝ × ℝ) (originalMap rim) x v)
      (mfderiv (𝓡∂ 2) 𝓘(ℝ,ℝ × ℝ) (originalMap rim) x w) = pullbackInner F x v w)
  (hOrig : ∀ x : M, (𝓡∂ 2).IsInteriorPoint x →
    TransferredOriginalMetric.ChartDataAt (𝓡∂ 2) (originalMap rim) (originalMap rim x))
include ho hMetric hOrig


end SteklovLean.Realization.Finite.CapFiniteCurvature


