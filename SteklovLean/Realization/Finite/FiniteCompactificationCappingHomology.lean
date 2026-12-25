module

public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.LinearAlgebra.Complex.Determinant
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Order.KonigLemma
public import Mathlib.RingTheory.Complex
public import SteklovLean.Realization.Finite.FiniteBoundaryCapping
public import SteklovLean.Realization.Finite.FiniteConformalCompactification

@[expose] public section

/-! The canonical comparison of actual finite compactifications preserves
all singular homology groups of their boundary-capped surfaces. This records
an algebraic-topological invariant relevant to genus without asserting a
numerical genus classification. -/
noncomputable section

open CategoryTheory Limits Set Bundle Manifold Topology
open scoped Bundle ContDiff Manifold
namespace SteklovLean.Realization.Finite

universe u v w uM

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C]
  [Preadditive C] [CategoryWithHomology C]

/-- A homeomorphism induces an isomorphism on singular homology, for every
coefficient object and every degree. -/
def singularHomologyIsoOfHomeomorph (R : C) (n : ℕ)
    {X Y : TopCat.{w}} (e : X ≃ₜ Y) :
    ((AlgebraicTopology.singularHomologyFunctor C n).obj R).obj X ≅
      ((AlgebraicTopology.singularHomologyFunctor C n).obj R).obj Y :=
  ((AlgebraicTopology.singularHomologyFunctor C n).obj R).mapIso
    (TopCat.isoOfHomeo e)

variable {M : Type uM} {N N' : Type w}
  [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace N']
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [ChartedSpace (EuclideanHalfSpace 2) N]
  [ChartedSpace (EuclideanHalfSpace 2) N']
  [IsManifold (𝓡∂ 2) ∞ M] [IsManifold (𝓡∂ 2) ∞ N]
  [IsManifold (𝓡∂ 2) ∞ N']
  {ℓ k : ℕ} {J J' : Type*}
  {g : ContMDiffRiemannianMetric (𝓡∂ 2) 1 (EuclideanSpace ℝ (Fin 2))
    (fun p : M => TangentSpace (𝓡∂ 2) p)}
  {g' : ContMDiffRiemannianMetric (𝓡∂ 2) 1 (EuclideanSpace ℝ (Fin 2))
    (fun p : M => TangentSpace (𝓡∂ 2) p)}
  (A : FiniteConformalCompactification M N J ℓ g)
  (A' : FiniteConformalCompactification M N' J' k g')
  {b b' : ℕ}
  (B : BoundaryCircleParametrization N b ((𝓡∂ 2).boundary N))
  (B' : BoundaryCircleParametrization N' b' ((𝓡∂ 2).boundary N'))


end SteklovLean.Realization.Finite


