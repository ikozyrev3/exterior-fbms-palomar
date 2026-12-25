module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Complex.AbelLimit
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Tactic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.MetricSpace.HolderNorm
public import SteklovLean.Realization.Finite.ExteriorTarget

@[expose] public section

/-! The horizontal and vertical frame in the raw sphere chart. -/
noncomputable section
set_option autoImplicit false
open scoped BigOperators RealInnerProductSpace
namespace SteklovLean.Realization.Finite
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Horizontal coordinate inclusion for the Section 6 vertical chart. -/
def sphereChartHorizontalInclusion : Plane →ₗᵢ[ℝ] ExteriorAmbient where
  toLinearMap :=
    { toFun := fun x => WithLp.toLp 2 ![x 0, x 1, 0]
      map_add' := by
        intro x y
        apply PiLp.ext
        intro i
        fin_cases i <;> simp
      map_smul' := by
        intro a x
        apply PiLp.ext
        intro i
        fin_cases i <;> simp }
  norm_map' := by
    intro x
    have h : ‖WithLp.toLp 2 ![x 0, x 1, (0 : ℝ)]‖^2 = ‖x‖^2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      simp [Fin.sum_univ_succ]
    change ‖WithLp.toLp 2 ![x 0, x 1, (0 : ℝ)]‖ = ‖x‖
    nlinarith [norm_nonneg (WithLp.toLp 2 ![x 0, x 1, (0 : ℝ)]), norm_nonneg x]

/-- The vertical unit vector in the raw chart. -/
def sphereChartVertical : ExteriorAmbient := EuclideanSpace.single 2 1

theorem sphereChartVertical_norm : ‖sphereChartVertical‖ = 1 := by
  simp [sphereChartVertical]

theorem sphereChartHorizontalInclusion_orthogonal (w : Plane) :
    inner ℝ (sphereChartHorizontalInclusion w) sphereChartVertical = 0 := by
  rw [PiLp.inner_apply]
  simp [sphereChartHorizontalInclusion, sphereChartVertical,
    EuclideanSpace.single, PiLp.single_apply]


end SteklovLean.Realization.Finite


