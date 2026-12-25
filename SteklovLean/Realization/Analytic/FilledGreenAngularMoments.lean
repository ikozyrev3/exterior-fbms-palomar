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
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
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
public import SteklovLean.Realization.Analytic.Holder.CircleOrthogonality

@[expose] public section

/-! Exact angular readings of the actual higher-mode Green tail away from its
radial diagonal. The exponential coefficient estimate justifies every
termwise Fourier reading. -/

noncomputable section
namespace Steklov.Realization.Analytic
open MeasureTheory Holder

local instance localInstance_fd9ea74b_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩


theorem angularMoment_const_zero {C : ℝ} {m : ℕ} (hm : 0 < m) (sine : Bool) :
    angularMoment (2*Real.pi) (fun _ : AddCircle (2*Real.pi) => C) sine (m : ℤ) = 0 := by
  rw [angularMoment_fourierCoeff (2*Real.pi) continuous_const sine (m : ℤ)]
  have hfun : (fun θ : AddCircle (2*Real.pi) => (C : ℂ)) =
      fun θ => ((realCirclePair (2*Real.pi) 0 C 0 θ : ℝ) : ℂ) := by
    funext θ
    simp [realCirclePair, circleCosine, circleSine]
  rw [hfun]
  unfold realCirclePair
  rw [fourierCoeff_real_mode_pair]
  have hmNat : m ≠ 0 := by omega
  simp [hmNat]


end Steklov.Realization.Analytic
