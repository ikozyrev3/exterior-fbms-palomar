module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Prod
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
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Topology.MetricSpace.Snowflaking
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonAngularMoments
public import SteklovLean.Realization.Analytic.HoleExteriorPoissonRadial
public import SteklovLean.Realization.Analytic.NeckEvenCircleC2

@[expose] public section

/-! Actual reflected Poisson values and Neumann derivatives at half-cut sides. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck MeasureTheory
local instance localInstance_dc5fc2b5_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem circlePoissonFamily_reflection (F : C(AddCircle (2*Real.pi),ℝ))
    (hF : ∀ θ, F ((Real.pi : AddCircle (2*Real.pi))-θ)=F θ)
    (q : ℝ) (θ : AddCircle (2*Real.pi)) :
    circlePoissonFamily q F ((Real.pi : AddCircle (2*Real.pi))-θ)=circlePoissonFamily q F θ := by
  by_cases hq : 0≤q ∧ q<1
  · rw [circlePoissonFamily_eq hq.1 hq.2]
    change (∫ y, circlePoissonKernel q y*F ((Real.pi : AddCircle (2*Real.pi))-θ-y)
      ∂AddCircle.haarAddCircle)=∫ y, circlePoissonKernel q y*F (θ-y) ∂AddCircle.haarAddCircle
    rw [← integral_neg_eq_self (fun y => circlePoissonKernel q y*
      F ((Real.pi : AddCircle (2*Real.pi))-θ-y)) AddCircle.haarAddCircle]
    apply integral_congr_ae
    filter_upwards [] with y
    rw [circlePoissonKernel_even]
    have he : (Real.pi : AddCircle (2*Real.pi))-θ-(-y)=
        (Real.pi : AddCircle (2*Real.pi))-(θ-y) := by abel
    rw [he,hF]
  · simp only [circlePoissonFamily,dif_neg hq,ContinuousLinearMap.id_apply,hF]

theorem holeExteriorPoissonValue_reflection {α : ℝ≥0} (f : EvenCircleC2Jet α)
    (R r : ℝ) (θ : AddCircle (2*Real.pi)) :
    holeExteriorPoissonValue R f.val.val.1 r ((Real.pi : AddCircle (2*Real.pi))-θ)=
      holeExteriorPoissonValue R f.val.val.1 r θ :=
  circlePoissonFamily_reflection _ ((mem_evenCircleC2Submodule_iff α _).mp f.property) _ θ


end Steklov.Realization.Analytic
