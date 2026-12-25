module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import Mathlib.Topology.ShrinkingLemma
public import SteklovLean.Realization.Finite.FiniteCompactificationCappingHomology

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open CategoryTheory Set Bundle Manifold Topology
open scoped Bundle ContDiff Manifold
namespace SteklovLean.Realization.Finite
universe w uM uJ

/-- Cardinal dimension avoids assigning rank zero to an infinite-dimensional space. -/
def firstRationalRank (X : Type w) [TopologicalSpace X] : Cardinal.{w} :=
  Module.rank ℚ (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} ℚ) 1).obj
    (ModuleCat.of ℚ (ULift.{w} ℚ))).obj (TopCat.of X))

theorem firstRationalRank_homeomorph {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : firstRationalRank X = firstRationalRank Y := by
  let i := singularHomologyIsoOfHomeomorph (C := ModuleCat.{w} ℚ)
    (ModuleCat.of ℚ (ULift.{w} ℚ)) 1 (X := TopCat.of X) (Y := TopCat.of Y) e
  exact i.toLinearEquiv.rank_eq

variable {M : Type uM} {N N' : Type w}
  [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace N']
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [ChartedSpace (EuclideanHalfSpace 2) N]
  [ChartedSpace (EuclideanHalfSpace 2) N']
  [IsManifold (𝓡∂ 2) ∞ M] [IsManifold (𝓡∂ 2) ∞ N]
  [IsManifold (𝓡∂ 2) ∞ N']
  {ℓ k : ℕ} {J : Type uJ} {J' : Type*}
  {g : ContMDiffRiemannianMetric (𝓡∂ 2) 1 (EuclideanSpace ℝ (Fin 2))
    (fun p : M => TangentSpace (𝓡∂ 2) p)}
  {g' : ContMDiffRiemannianMetric (𝓡∂ 2) 1 (EuclideanSpace ℝ (Fin 2))
    (fun p : M => TangentSpace (𝓡∂ 2) p)}
  (A : FiniteConformalCompactification M N J ℓ g)
  (A' : FiniteConformalCompactification M N' J' k g')
  {b b' : ℕ}
  (B : BoundaryCircleParametrization N b ((𝓡∂ 2).boundary N))
  (B' : BoundaryCircleParametrization N' b' ((𝓡∂ 2).boundary N'))

/-- The homological genus criterion on the closed orientable capping.
Equality with a natural cardinal entails finiteness as well as parity. -/
def CappedGenus {X : Type w} [TopologicalSpace X] {D : Set X} {n : ℕ}
    (P : BoundaryCircleParametrization X n D) (γ : ℕ) : Prop :=
  firstRationalRank (FiniteBoundaryCap P) = ↑(2 * γ : ℕ)


end SteklovLean.Realization.Finite


