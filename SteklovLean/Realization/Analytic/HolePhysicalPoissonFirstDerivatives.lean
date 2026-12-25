module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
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
public import Mathlib.Topology.MetricSpace.Snowflaking
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonNormalInverse

@[expose] public section

/-! Actual radial and orthonormal polar angular derivatives in joint Euclidean Hölder norms. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck MeasureTheory Set
local instance localInstance_4a194777_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem holePoissonNormal_mean_zero {α : ℝ≥0} (hα : 0<(α : ℝ))
    (hα1 : (α : ℝ)<1) (f : CircleC2Jet α) :
    (∫ θ, values (poissonNormalHolderCLM hα hα1 f).val.1 θ ∂AddCircle.haarAddCircle)=0 :=
  (mem_circleMeanZeroC1Submodule_iff _).mp (poissonNormalHolderCLM_mem_meanZero hα hα1 f)

theorem holePoissonFirst_mean_zero {α : ℝ≥0} (hα1 : (α : ℝ)≤1) (f : CircleC2Jet α) :
    (∫ θ, values (circleC2FirstHolderSource hα1 f) θ ∂AddCircle.haarAddCircle)=0 := by
  have hm := angularMoment_first_coordinate_derivative f.val.1 f.val.2.1
    (circleC2Jet_first_hasDerivAt f) false 0
  simpa only [angularMoment,realAngularMode,Bool.false_eq_true,ite_false,circleCosine,
    fourier_zero,Complex.one_re,one_mul,Int.cast_zero,zero_mul,circleC2FirstHolderSource_values] using! hm


end Steklov.Realization.Analytic
