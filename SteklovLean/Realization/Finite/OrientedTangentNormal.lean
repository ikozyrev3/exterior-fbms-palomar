module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Tactic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import SteklovLean.Realization.Finite.ExteriorTarget

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.HigherCodimensionImmersionCoordinates
end SteklovLean.HigherCodimensionImmersionCoordinates
namespace SteklovLean.HigherCodimensionImmersionInducedMetric
end SteklovLean.HigherCodimensionImmersionInducedMetric
namespace SteklovLean.HigherCodimensionImmersionNormalProjection
end SteklovLean.HigherCodimensionImmersionNormalProjection

@[expose] public section

/-! Normalized cross products of genuine oriented tangent frames. This is
local algebra for the orientability construction, not an assumption of a
normal field or a global normal-existence theorem. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set
open scoped ContDiff Manifold RealInnerProductSpace Matrix
namespace SteklovLean.Realization.Finite

/-- Actual Euclidean cross product, transported through the linear equivalence
between Euclidean 3-space and its coordinate functions. -/
def articleAmbientCross (u v : ExteriorAmbient) : ExteriorAmbient :=
  WithLp.toLp 2 (crossProduct (WithLp.ofLp u) (WithLp.ofLp v))

theorem articleAmbientCross_inner_left (u v : ExteriorAmbient) :
    inner ℝ u (articleAmbientCross u v) = 0 := by
  simpa [articleAmbientCross, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using
    dot_self_cross (WithLp.ofLp u) (WithLp.ofLp v)

theorem articleAmbientCross_inner_right (u v : ExteriorAmbient) :
    inner ℝ v (articleAmbientCross u v) = 0 := by
  simpa [articleAmbientCross, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using
    dot_cross_self (WithLp.ofLp u) (WithLp.ofLp v)

theorem articleAmbientCross_ne_zero (u v : ExteriorAmbient)
    (hi : LinearIndependent ℝ ![u, v]) : articleAmbientCross u v ≠ 0 := by
  have hr := hi.map' (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap
    (LinearMap.ker_eq_bot.mpr (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).injective)
  have hraw : LinearIndependent ℝ ![WithLp.ofLp u, WithLp.ofLp v] := by
    have he : ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap ∘ ![u, v]) =
        ![WithLp.ofLp u, WithLp.ofLp v] := by
      ext i
      fin_cases i <;> rfl
    rw [he] at hr
    exact hr
  intro hz
  have he := congrArg (WithLp.ofLp) hz
  exact (crossProduct_ne_zero_iff_linearIndependent.mpr hraw) he

/-- The determinant controls the actual cross product under arbitrary
changes of the two tangent vectors. -/
theorem articleAmbientCross_change_frame (u v : ExteriorAmbient) (a b c d : ℝ) :
    articleAmbientCross (a • u + b • v) (c • u + d • v) =
      (a * d - b * c) • articleAmbientCross u v := by
  ext i
  fin_cases i <;> simp [articleAmbientCross, cross_apply] <;> ring


open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionInducedMetric
open HigherCodimensionImmersionNormalProjection
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M]


end SteklovLean.Realization.Finite


