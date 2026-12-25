module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.Harmonic.Poisson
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
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Tactic
public import Mathlib.Topology.Order.IsLocallyClosed
public import SteklovLean.Realization.Analytic.Holder.Source

@[expose] public section

/-! Weighted sources specified solely on the closed half-line. The real-line
extension used by the scalar formulas is constructed, not assumed. -/
noncomputable section
open scoped NNReal BoundedContinuousFunction
namespace Steklov.Realization.Analytic
open Set Holder

def halfLineRetraction (a : ℝ) : C(ℝ,Ici a) :=
  ⟨fun t => ⟨max a t,by change a≤max a t; exact le_max_left a t⟩,(continuous_const.max continuous_id).subtype_mk _⟩

theorem halfLineRetraction_eq {a t : ℝ} (ht : a≤t) :
    (halfLineRetraction a t).val=t := by
  change max a t=t
  exact max_eq_right ht

def filledZeroSourceExtension {a : ℝ} {α : ℝ≥0} (δ : ℝ) (f : Source (Ici a) α) (t : ℝ) : ℝ :=
  Real.exp (-δ*t)*values f (halfLineRetraction a t)

theorem continuous_filledZeroSourceExtension {a : ℝ} {α : ℝ≥0}
    (δ : ℝ) (f : Source (Ici a) α) : Continuous (filledZeroSourceExtension δ f) := by
  exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    ((values f).continuous.comp (halfLineRetraction a).continuous)

theorem filledZeroSourceExtension_weighted_values {a : ℝ} {α : ℝ≥0}
    (δ : ℝ) (f : Source (Ici a) α) (t : Ici a) :
    Real.exp (δ*t.val)*filledZeroSourceExtension δ f t.val=values f t := by
  have hr : halfLineRetraction a t.val=t := Subtype.ext (halfLineRetraction_eq t.property)
  unfold filledZeroSourceExtension
  rw [hr,← mul_assoc,← Real.exp_add,show δ*t.val+(-δ*t.val)=0 by ring,Real.exp_zero,one_mul]

theorem filledZeroSourceExtension_decay {a : ℝ} {α : ℝ≥0}
    (δ : ℝ) (f : Source (Ici a) α) (t : ℝ) :
    |filledZeroSourceExtension δ f t|≤‖values f‖*Real.exp (-δ*t) := by
  unfold filledZeroSourceExtension
  rw [abs_mul,abs_of_pos (Real.exp_pos _)]
  have h := (values f).norm_coe_le_norm (halfLineRetraction a t)
  rw [Real.norm_eq_abs] at h
  nlinarith only [mul_le_mul_of_nonneg_left h (Real.exp_pos (-δ*t)).le]


end Steklov.Realization.Analytic
