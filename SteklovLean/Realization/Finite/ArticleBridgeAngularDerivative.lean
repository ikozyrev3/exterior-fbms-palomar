module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.NormDet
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
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Tactic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import SteklovLean.Realization.Finite.ScaledHolderConvex

@[expose] public section

/-! Angular differentiation of the actual full bridge displacement from its
catenoid. The middle graph is kept as an arbitrary actual function with its
Fréchet derivative at the sampled point. -/

noncomputable section
namespace SteklovLean.Realization.Finite
open Filter Topology


/-- The actual Hessian of a middle graph is controlled pointwise by the
weighted second-jet term of its order-six scaled-Hölder norm. -/
theorem articleBridgeMiddleGraph_hessian_norm_le_of_order_six
    (ρ α : ℝ) (B : ℝ × ℝ → ℝ) (p : ℝ × ℝ)
    (hρ : 0 < ρ)
    (hB : ScaledHolder.MemScaledHolder (Metric.ball (0 : ℝ × ℝ) ρ) 6 α ρ B)
    (hp : p ∈ Metric.ball (0 : ℝ × ℝ) ρ) :
    ‖fderiv ℝ (fderiv ℝ B) p‖ ≤
      ScaledHolder.scaledHolderNorm (Metric.ball (0 : ℝ × ℝ) ρ) 6 α ρ B /
        ρ ^ 2 := by
  let s : Set (ℝ × ℝ) := Metric.ball (0 : ℝ × ℝ) ρ
  have hBzOn := hB.2.2.2.1 p hp
  have hBz : ContDiffAt ℝ 2 B p :=
    (hBzOn.contDiffAt (Metric.isOpen_ball.mem_nhds hp)).of_le (by norm_num)
  have hjet : iteratedFDerivWithin ℝ 2 B s p = iteratedFDeriv ℝ 2 B p :=
    iteratedFDerivWithin_eq_iteratedFDeriv Metric.isOpen_ball.uniqueDiffOn hBz hp
  have hnorm : ‖fderiv ℝ (fderiv ℝ B) p‖ = ‖iteratedFDeriv ℝ 2 B p‖ := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  have hpoint : ENNReal.ofReal ‖fderiv ℝ (fderiv ℝ B) p‖ ≤
      ScaledHolder.eSupNormOn s (iteratedFDerivWithin ℝ 2 B s) := by
    rw [hnorm, ← hjet]
    exact ScaledHolder.ofReal_norm_le_eSupNormOn s
      (iteratedFDerivWithin ℝ 2 B s) p hp
  have hweighted := ScaledHolder.weighted_jet_sup_le_eScaledHolderNorm
    s 6 2 α ρ B (by norm_num)
  have hcontrol : ENNReal.ofReal (ρ ^ 2) *
      ENNReal.ofReal ‖fderiv ℝ (fderiv ℝ B) p‖ ≤
        ScaledHolder.eScaledHolderNorm s 6 α ρ B :=
    (mul_le_mul_of_nonneg_left hpoint zero_le).trans hweighted
  have hfinite : ScaledHolder.eScaledHolderNorm s 6 α ρ B < ⊤ := hB.2.2.2.2
  have hreal := ENNReal.toReal_mono hfinite.ne hcontrol
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg ρ)] at hreal
  have hnormReal : (ENNReal.ofReal ‖fderiv ℝ (fderiv ℝ B) p‖).toReal =
      ‖fderiv ℝ (fderiv ℝ B) p‖ :=
    ENNReal.toReal_ofReal (norm_nonneg (fderiv ℝ (fderiv ℝ B) p))
  rw [hnormReal] at hreal
  change ρ ^ 2 * ‖fderiv ℝ (fderiv ℝ B) p‖ ≤
    ScaledHolder.scaledHolderNorm s 6 α ρ B at hreal
  apply (le_div_iff₀ (sq_pos_of_pos hρ)).2
  nlinarith


/-- An actual order-six scaled-Hölder bound controls the derivative of a
middle graph linearly in distance from its marked point when its true first
jet vanishes there. -/
theorem articleBridgeMiddleGraph_fderiv_norm_le_of_order_six_and_vanishing
    (ρ α : ℝ) (B : ℝ × ℝ → ℝ) (p : ℝ × ℝ)
    (hρ : 0 < ρ)
    (hB : ScaledHolder.MemScaledHolder (Metric.ball (0 : ℝ × ℝ) ρ) 6 α ρ B)
    (hzero : fderiv ℝ B (0 : ℝ × ℝ) = 0)
    (hp : p ∈ Metric.ball (0 : ℝ × ℝ) ρ) :
    ‖fderiv ℝ B p‖ ≤
      (ScaledHolder.scaledHolderNorm (Metric.ball (0 : ℝ × ℝ) ρ) 6 α ρ B /
        ρ ^ 2) * ‖p‖ := by
  let s : Set (ℝ × ℝ) := Metric.ball (0 : ℝ × ℝ) ρ
  let g : (ℝ × ℝ) → ((ℝ × ℝ) →L[ℝ] ℝ) := fderiv ℝ B
  let H := fderiv ℝ g
  have hUnique : UniqueDiffOn ℝ s := Metric.isOpen_ball.uniqueDiffOn
  have hHbound (z : ℝ × ℝ) (hz : z ∈ s) :
      ‖H z‖ ≤ ScaledHolder.scaledHolderNorm s 6 α ρ B / ρ ^ 2 := by
    simpa [H, g, s] using
      articleBridgeMiddleGraph_hessian_norm_le_of_order_six ρ α B z hρ hB hz
  have hgradDiff : ∀ z ∈ s, DifferentiableAt ℝ g z := by
    intro z hz
    have hBzOn := hB.2.2.2.1 z hz
    have hBz : ContDiffAt ℝ 2 B z :=
      (hBzOn.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).of_le (by norm_num)
    exact (hBz.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hmean := (convex_ball (0 : ℝ × ℝ) ρ).norm_image_sub_le_of_norm_fderiv_le
    (f := g) (C := ScaledHolder.scaledHolderNorm s 6 α ρ B / ρ ^ 2)
    hgradDiff (by intro z hz; exact hHbound z hz)
    (Metric.mem_ball_self hρ) hp
  simpa [g, hzero, s] using hmean


end SteklovLean.Realization.Finite


