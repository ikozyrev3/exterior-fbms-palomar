module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Tactic
public import Mathlib.Topology.MetricSpace.Snowflaking
public import Mathlib.Topology.Order.IsLocallyClosed
public import SteklovLean.Realization.Analytic.NeckCoordinateTensorFields

@[expose] public section

/-! Actual Cartesian Hessian product rule, including both rank-one terms. -/
noncomputable section
open scoped ContDiff Topology
namespace Steklov.Realization.Analytic

theorem second_fderiv_mul_eq {u v : (ℝ×ℝ)→ℝ} {p : ℝ×ℝ}
    (hu : ContDiffAt ℝ 2 u p) (hv : ContDiffAt ℝ 2 v p) :
    fderiv ℝ (fderiv ℝ (fun q => u q*v q)) p=
      (u p • fderiv ℝ (fderiv ℝ v) p+(fderiv ℝ u p).smulRight (fderiv ℝ v p))+
      (v p • fderiv ℝ (fderiv ℝ u) p+(fderiv ℝ v p).smulRight (fderiv ℝ u p)) := by
  have hDu : DifferentiableAt ℝ (fderiv ℝ u) p :=
    (hu.fderiv_right (by norm_num : (1 : ℕ∞ω)+1≤2)).differentiableAt (by norm_num)
  have hDv : DifferentiableAt ℝ (fderiv ℝ v) p :=
    (hv.fderiv_right (by norm_num : (1 : ℕ∞ω)+1≤2)).differentiableAt (by norm_num)
  have hd := ((hu.differentiableAt (by norm_num)).hasFDerivAt.smul hDv.hasFDerivAt).add
    ((hv.differentiableAt (by norm_num)).hasFDerivAt.smul hDu.hasFDerivAt)
  have he : fderiv ℝ (fun q => u q*v q) =ᶠ[𝓝 p]
      (fun q => u q • fderiv ℝ v q+v q • fderiv ℝ u q) := by
    filter_upwards [hu.eventually (by norm_num),
      hv.eventually (by norm_num)] with q hqu hqv
    rw [fderiv_fun_mul (hqu.differentiableAt (by norm_num)) (hqv.differentiableAt (by norm_num))]
  exact (hd.congr_of_eventuallyEq he).fderiv

theorem norm_second_fderiv_mul_le {u v : (ℝ×ℝ)→ℝ} {p : ℝ×ℝ}
    (hu : ContDiffAt ℝ 2 u p) (hv : ContDiffAt ℝ 2 v p) :
    ‖fderiv ℝ (fderiv ℝ (fun q => u q*v q)) p‖≤
      |u p| *‖fderiv ℝ (fderiv ℝ v) p‖+
      2*‖fderiv ℝ u p‖*‖fderiv ℝ v p‖+|v p| *‖fderiv ℝ (fderiv ℝ u) p‖ := by
  rw [second_fderiv_mul_eq hu hv]
  let A := u p • fderiv ℝ (fderiv ℝ v) p
  let B := (fderiv ℝ u p).smulRight (fderiv ℝ v p)
  let C := v p • fderiv ℝ (fderiv ℝ u) p
  let D := (fderiv ℝ v p).smulRight (fderiv ℝ u p)
  have h : ‖(A+B)+(C+D)‖≤(‖A‖+‖B‖)+(‖C‖+‖D‖) :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
  dsimp only [A,B,C,D] at h
  simp only [norm_smul,Real.norm_eq_abs,ContinuousLinearMap.norm_smulRight_apply] at h
  exact h.trans_eq (by ring)

end Steklov.Realization.Analytic
