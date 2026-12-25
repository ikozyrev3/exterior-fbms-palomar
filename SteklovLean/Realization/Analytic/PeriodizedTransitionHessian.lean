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

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace Steklov.Realization.Analytic.Holder
end Steklov.Realization.Analytic.Holder

@[expose] public section

/-! Actual all-hole-domain periodized Hessian is exactly a three-term
sum on the closed original transition annulus. -/
noncomputable section
open scoped ContDiff NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter

theorem second_fderiv_fun_sum {ι : Type*} (s : Finset ι) (F : ι→(ℝ×ℝ)→ℝ) (p : ℝ×ℝ)
    (hf : ∀ n∈s, ContDiffAt ℝ 2 (F n) p) :
    fderiv ℝ (fderiv ℝ (fun q => ∑ n∈s,F n q)) p=∑ n∈s,fderiv ℝ (fderiv ℝ (F n)) p := by
  have hn : ∀ᶠ q in 𝓝 p, ∀ n∈s, ContDiffAt ℝ 2 (F n) q :=
    (eventually_all_finset s).mpr (fun n hn => (hf n hn).eventually (by norm_num))
  have he : fderiv ℝ (fun q => ∑ n∈s,F n q) =ᶠ[𝓝 p]
      (fun q => ∑ n∈s,fderiv ℝ (F n) q) := by
    filter_upwards [hn] with q hq
    exact fderiv_fun_sum (fun n hn => (hq n hn).differentiableAt (by norm_num))
  have hd := HasFDerivAt.fun_sum (fun n hn =>
    (((hf n hn).fderiv_right (by norm_num : (1:ℕ∞ω)+1≤2)).differentiableAt (by norm_num)).hasFDerivAt)
  exact (hd.congr_of_eventuallyEq he).fderiv

theorem second_fderiv_translate (F : (ℝ×ℝ)→ℝ) (a p : ℝ×ℝ) :
    fderiv ℝ (fderiv ℝ (fun q => F (q+a))) p=fderiv ℝ (fderiv ℝ F) (p+a) := by
  have he : fderiv ℝ (fun q => F (q+a))=(fun q => fderiv ℝ F (q+a)) :=
    funext (fun _ => fderiv_comp_add_right a)
  rw [he,fderiv_comp_add_right]

theorem complex_vertical_shift_cartesian (L : ℝ) (n : ℤ) (p : ℝ×ℝ) :
    Complex.equivRealProdCLM (Complex.equivRealProdCLM.symm p+(((n:ℝ)*L:ℝ):ℂ)*Complex.I)=
      p+(0,(n:ℝ)*L) := by
  apply Prod.ext
  · change p.1+((((n:ℝ)*L:ℝ):ℂ)*Complex.I).re=p.1+0
    simp
  · change p.2+((((n:ℝ)*L:ℝ):ℂ)*Complex.I).im=p.2+(n:ℝ)*L
    simp


end Steklov.Realization.Analytic
