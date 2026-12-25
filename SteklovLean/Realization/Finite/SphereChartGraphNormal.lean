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
public import SteklovLean.Realization.Finite.ArticleGraphChangeCore
public import SteklovLean.Realization.Finite.SphereChartAlgebra

@[expose] public section

/-! The canonical unit normal to a graph in the literal sphere chart. -/
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace
namespace SteklovLean.Realization.Finite
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Positive vertical orientation in the conformal chart. -/
def sphereChartGraphNormal (Y : ExteriorAmbient)
    (I : Plane →ₗᵢ[ℝ] ExteriorAmbient) (e : ExteriorAmbient) (g : Plane) : ExteriorAmbient :=
  (fderiv ℝ sphereChart Y)
    ((sphereChartDenom Y / Real.sqrt (1 + ‖g‖^2)) • (-(I g) + e))

/-- The actual sphere-chart normal has unit Euclidean length. -/
theorem sphereChartGraphNormal_norm
    (Y : ExteriorAmbient) (I : Plane →ₗᵢ[ℝ] ExteriorAmbient)
    (e : ExteriorAmbient) (g : Plane)
    (hd : 0 < sphereChartDenom Y) (he : ‖e‖ = 1)
    (hIe : ∀ w : Plane, inner ℝ (I w) e = 0) :
    ‖sphereChartGraphNormal Y I e g‖ = 1 := by
  have hw : 0 < Real.sqrt (1 + ‖g‖^2) := Real.sqrt_pos.2 (by positivity)
  have hw2 : (Real.sqrt (1 + ‖g‖^2))^2 = 1 + ‖g‖^2 := Real.sq_sqrt (by positivity)
  have hi : inner ℝ (I g) e = 0 := hIe g
  have hi' : inner ℝ e (I g) = 0 := by rw [real_inner_comm, hi]
  have hn : inner ℝ (-(I g) + e) (-(I g) + e) = 1 + ‖g‖^2 := by
    simp only [inner_add_left, inner_add_right, inner_neg_left, inner_neg_right,
      hi, hi', neg_zero, add_zero, zero_add, real_inner_self_eq_norm_sq, he,
      neg_neg, LinearIsometry.norm_map]
    ring
  have hh := sphereChart_fderiv_inner Y
    ((sphereChartDenom Y / Real.sqrt (1 + ‖g‖^2)) • (-(I g) + e))
    ((sphereChartDenom Y / Real.sqrt (1 + ‖g‖^2)) • (-(I g) + e)) hd.ne'
  change inner ℝ (sphereChartGraphNormal Y I e g) (sphereChartGraphNormal Y I e g) = _ at hh
  rw [real_inner_smul_left, real_inner_smul_right, hn,
    real_inner_self_eq_norm_sq] at hh
  have hs : ‖sphereChartGraphNormal Y I e g‖^2 = 1 := by
    rw [hh]
    field_simp
    nlinarith only [hw2]
  nlinarith [norm_nonneg (sphereChartGraphNormal Y I e g)]


/-- Scaling the actual chart normal by the Euclidean normal height
produces precisely the source's first-order graph displacement in the
raw chart, including the conformal conversion factor. -/
theorem sphereChartGraphNormal_firstVariation
    (Y : ExteriorAmbient) (I : Plane →ₗᵢ[ℝ] ExteriorAmbient)
    (e : ExteriorAmbient) (g : Plane) (v : ℝ) (hd : 0 < sphereChartDenom Y) :
    (v / (sphereChartDenom Y * Real.sqrt (1 + ‖g‖^2))) •
      sphereChartGraphNormal Y I e g =
      (fderiv ℝ sphereChart Y)
        (I (articleGraphChangeFirstVariation g v).1 +
          (articleGraphChangeFirstVariation g v).2 • e) := by
  have hw : 0 < Real.sqrt (1 + ‖g‖^2) := Real.sqrt_pos.2 (by positivity)
  have hw2 : (Real.sqrt (1 + ‖g‖^2))^2 = 1 + ‖g‖^2 := Real.sq_sqrt (by positivity)
  have hc : (v / (sphereChartDenom Y * Real.sqrt (1 + ‖g‖^2))) *
      (sphereChartDenom Y / Real.sqrt (1 + ‖g‖^2)) = v / (1 + ‖g‖^2) := by
    field_simp
    rw [hw2]
  unfold sphereChartGraphNormal
  rw [← map_smul, smul_smul, hc]
  congr 1
  simp only [articleGraphChangeFirstVariation, map_smul, smul_add, smul_neg]
  module

end SteklovLean.Realization.Finite


