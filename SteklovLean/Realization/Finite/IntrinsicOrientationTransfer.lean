module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Complex.Determinant
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Order.KonigLemma
public import Mathlib.RingTheory.Complex
public import Mathlib.Tactic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.ShrinkingLemma
public import SteklovLean.ImmersionPullbackMetric
public import SteklovLean.PhysicalCapSeamMap

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.FinitePunctureTopology
end SteklovLean.FinitePunctureTopology
namespace SteklovLean.FinitePunctureValueGluing
end SteklovLean.FinitePunctureValueGluing

@[expose] public section

/-! Smooth orientation transfer through the actual differential equivalence. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Bundle Manifold Topology
open scoped ContDiff Manifold
namespace SteklovLean.Realization.Finite.IntrinsicOrientationTransfer
variable {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace 2) N] [IsManifold (𝓡∂ 2) ∞ N]

/-- Any fixed model orientation yields genuine smooth source tangent bases
on the full source tangent frame domain, including its centre.
Neither a source orientation nor a smooth frame family is supplied. -/
theorem exists_source_frame (p₀ : N) (o : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)) :
    ∃ b : ∀ q : N, Module.Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) q),
      (∀ q (hq : q ∈ (trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡∂ 2)) p₀).baseSet),
        Orientation.map (Fin 2)
          ((trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡∂ 2)) p₀).continuousLinearEquivAt
            ℝ q hq).toLinearEquiv (b q).orientation = o) ∧
      ∀ k : Fin 2, ContMDiffOn (𝓡∂ 2) ((𝓡∂ 2)).tangent ∞
        (fun q ↦ (⟨q,b q k⟩ : TangentBundle (𝓡∂ 2) N))
        (trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡∂ 2)) p₀).baseSet := by
  classical
  let t := trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡∂ 2)) p₀
  let B := o.someBasis (by simp)
  let L (q : N) : (EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] TangentSpace (𝓡∂ 2) q :=
    if h : q ∈ t.baseSet then (t.continuousLinearEquivAt ℝ q h).symm
    else (ImmersionPullbackMetric.tangentModelEquiv (I := (𝓡∂ 2)) q).symm
  let b (q : N) := B.map (L q).toLinearEquiv
  have hcoef (q : N) (hq : q ∈ t.baseSet) (k : Fin 2) :
      (t ⟨q,b q k⟩).2 = B k := by
    have he := congrFun (t.continuousLinearEquivAt_apply ℝ q hq) (b q k)
    rw [← he]
    change (t.continuousLinearEquivAt ℝ q hq) (L q (B k)) = B k
    simp only [L,dite_eq_left hq,ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨b,?_,?_⟩
  · intro q hq
    change q ∈ t.baseSet at hq
    rw [show (b q).orientation =
        Orientation.map (Fin 2) (L q).toLinearEquiv B.orientation from
      Module.Basis.orientation_map B (L q).toLinearEquiv]
    have hL : L q = (t.continuousLinearEquivAt ℝ q hq).symm := by
      simp only [L,dite_eq_left hq]
    rw [hL]
    change (Orientation.map (Fin 2) (t.continuousLinearEquivAt ℝ q hq).toLinearEquiv)
      ((Orientation.map (Fin 2) (t.continuousLinearEquivAt ℝ q hq).toLinearEquiv).symm
        B.orientation) = o
    rw [Equiv.apply_symm_apply]
    exact o.someBasis_orientation _
  · intro k
    apply t.contMDiffOn_section_baseSet_iff.mpr
    apply contMDiffOn_const.congr
    intro q hq
    exact hcoef q hq k


open PhysicalCapSeamMap
variable {P : Type*} [TopologicalSpace P]
  [ChartedSpace Plane P] [IsManifold 𝓘(ℝ,Plane) ∞ P]


open FinitePunctureValueGluing FinitePunctureTopology
variable {M J : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]


end SteklovLean.Realization.Finite.IntrinsicOrientationTransfer


