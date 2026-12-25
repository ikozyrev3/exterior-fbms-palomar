module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.ConvergenceOnBall
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Complex.Determinant
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.RingTheory.Complex
public import Mathlib.Tactic
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.ChartOverlap

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Realization.Finite.PhysicalBoundaryWalk
end SteklovLean.Realization.Finite.PhysicalBoundaryWalk
namespace SteklovLean.Realization.Finite.PhysicalGraphDarts
end SteklovLean.Realization.Finite.PhysicalGraphDarts
namespace SteklovLean.Realization.Finite.PhysicalWalkPath
end SteklovLean.Realization.Finite.PhysicalWalkPath
namespace SteklovLean.Realization.Finite.PhysicalWalkTrace
end SteklovLean.Realization.Finite.PhysicalWalkTrace

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set Topology
namespace SteklovLean.Realization.Finite.PhysicalWalkCircle
open PhysicalGraphDarts PhysicalBoundaryWalk PhysicalWalkTrace PhysicalWalkPath
variable {M J : Type*} [TopologicalSpace M]

/-- Close the true unit-interval loop on the standard circle. Only the two
parameter endpoints are identified; other parameter visits remain separate. -/
def closedPathCircle {x : M} (γ : Path x x) : AddCircle (1 : ℝ) → M :=
  AddCircle.liftIco 1 0 γ.extend

theorem closedPathCircle_continuous {x : M} (γ : Path x x) : Continuous (closedPathCircle γ) := by
  exact AddCircle.liftIco_zero_continuous (by simp) γ.extend.continuous.continuousOn

/-- Literal original loop reading on the whole closed unit interval. -/
theorem closedPathCircle_apply {x : M} (γ : Path x x) (t : unitInterval) :
    closedPathCircle γ (t.val : AddCircle (1 : ℝ)) = γ t := by
  by_cases ht : t.val < 1
  · exact (AddCircle.liftIco_zero_coe_apply ⟨t.property.1,ht⟩).trans (γ.extend_apply t.property)
  · have HE : t = 1 := Subtype.ext (le_antisymm t.property.2 (not_lt.mp ht))
    subst t
    change AddCircle.liftIco 1 0 γ.extend ((1 : ℝ) : AddCircle (1 : ℝ)) = γ 1
    rw [AddCircle.coe_period]
    have H0 := AddCircle.liftIco_zero_coe_apply (p := (1 : ℝ)) (f := γ.extend) (x := 0) (by norm_num : (0 : ℝ) ∈ Ico 0 1)
    simpa only [AddCircle.coe_zero,Path.extend_zero,Path.target] using H0

/-- This circle map is surjective onto EXACTLY the true loop image. -/
theorem closedPathCircle_range {x : M} (γ : Path x x) : range (closedPathCircle γ) = range γ := by
  apply Set.Subset.antisymm
  · rintro y ⟨z,rfl⟩
    have Hz : z ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ico 0 (0+1) := by
      rw [AddCircle.coe_image_Ico_eq]
      exact mem_univ z
    obtain ⟨t,ht,rfl⟩ := Hz
    change AddCircle.liftIco 1 0 γ.extend (t : AddCircle (1 : ℝ)) ∈ range γ
    rw [AddCircle.liftIco_coe_apply ht,← Path.extend_range]
    exact mem_range_self t
  · rintro y ⟨t,rfl⟩
    exact ⟨(t.val : AddCircle (1 : ℝ)),closedPathCircle_apply γ t⟩


end SteklovLean.Realization.Finite.PhysicalWalkCircle


