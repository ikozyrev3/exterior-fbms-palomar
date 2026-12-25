module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.AbelLimit
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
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
public import SteklovLean.Realization.Finite.ScaledHolderProducts

@[expose] public section

/-! Restriction to an open subpatch in the original scaled norm. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped ENNReal
namespace SteklovLean.Realization.Finite.ScaledHolder
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem eScaledHolderNorm_restrict_le
    {S T : Set E} (hs : IsOpen S) (ht : IsOpen T) (hst : S ⊆ T)
    (k : ℕ) (a r : ℝ) (u : E → F) :
    eScaledHolderNorm S k a r u ≤ eScaledHolderNorm T k a r u := by
  have he (j : ℕ) (x : E) (hx : x ∈ S) :
      iteratedFDerivWithin ℝ j u S x = iteratedFDerivWithin ℝ j u T x := by
    rw [iteratedFDerivWithin_of_isOpen j hs hx,
      iteratedFDerivWithin_of_isOpen j ht (hst hx)]
  have hsup (j : ℕ) : eSupNormOn S (iteratedFDerivWithin ℝ j u S) ≤
      eSupNormOn T (iteratedFDerivWithin ℝ j u T) := by
    apply iSup_le
    intro x
    change ENNReal.ofReal ‖iteratedFDerivWithin ℝ j u S x‖ ≤ _
    rw [he j x x.property]
    exact ofReal_norm_le_eSupNormOn T _ x (hst x.property)
  have hh : eHolderSeminormOn S a (iteratedFDerivWithin ℝ k u S) ≤
      eHolderSeminormOn T a (iteratedFDerivWithin ℝ k u T) := by
    apply iSup_le
    intro x
    apply iSup_le
    intro y
    change ENNReal.ofReal (‖iteratedFDerivWithin ℝ k u S x -
      iteratedFDerivWithin ℝ k u S y‖ / dist (x:E) y ^ a) ≤ _
    rw [he k x x.property, he k y y.property]
    exact ofReal_holderQuotient_le T a _ x y (hst x.property) (hst y.property)
  unfold eScaledHolderNorm
  exact add_le_add (Finset.sum_le_sum (fun j hj => mul_le_mul' le_rfl (hsup j)))
    (mul_le_mul' le_rfl hh)

theorem MemScaledHolder.restrict_open {S T : Set E}
    (hs : IsOpen S) (ht : IsOpen T) (hst : S ⊆ T)
    {k : ℕ} {a r : ℝ} {u : E → F} (hu : MemScaledHolder T k a r u) :
    MemScaledHolder S k a r u :=
  ⟨hu.1,hu.2.1,hu.2.2.1,hu.2.2.2.1.mono hst,
    (eScaledHolderNorm_restrict_le hs ht hst k a r u).trans_lt hu.2.2.2.2⟩

theorem scaledHolderNorm_restrict_le
    {S T : Set E} (hs : IsOpen S) (ht : IsOpen T) (hst : S ⊆ T)
    {k : ℕ} {a r : ℝ} {u : E → F} (hu : MemScaledHolder T k a r u) :
    scaledHolderNorm S k a r u ≤ scaledHolderNorm T k a r u :=
  ENNReal.toReal_mono hu.2.2.2.2.ne (eScaledHolderNorm_restrict_le hs ht hst k a r u)

end SteklovLean.Realization.Finite.ScaledHolder


