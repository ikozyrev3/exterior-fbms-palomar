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
public import SteklovLean.Realization.Finite.ScaledHolderNorm

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set
namespace SteklovLean.Realization.Finite.ScaledHolder
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Restrict the genuine original norm to an open subpatch. Openness
identifies both within-domain jets with the ambient jets. -/
theorem eScaledHolderNorm_open_restrict_le {s t : Set E} (hs : IsOpen s)
    (ht : IsOpen t) (hst : s ⊆ t) (k : ℕ) (a r : ℝ) (u : E → F) :
    eScaledHolderNorm s k a r u ≤ eScaledHolderNorm t k a r u := by
  have he (j : ℕ) {x : E} (hx : x ∈ s) :
      iteratedFDerivWithin ℝ j u s x = iteratedFDerivWithin ℝ j u t x :=
    (iteratedFDerivWithin_of_isOpen j hs hx).trans
      (iteratedFDerivWithin_of_isOpen j ht (hst hx)).symm
  have hsup (j : ℕ) : eSupNormOn s (iteratedFDerivWithin ℝ j u s) ≤
      eSupNormOn t (iteratedFDerivWithin ℝ j u t) := by
    apply iSup_le
    intro x
    rw [he j x.property]
    exact le_iSup (fun y : t => ENNReal.ofReal ‖iteratedFDerivWithin ℝ j u t y‖)
      ⟨x, hst x.property⟩
  have hhol (j : ℕ) : eHolderSeminormOn s a (iteratedFDerivWithin ℝ j u s) ≤
      eHolderSeminormOn t a (iteratedFDerivWithin ℝ j u t) := by
    apply iSup_le
    intro x
    apply iSup_le
    intro y
    rw [he j x.property, he j y.property]
    exact le_iSup_of_le (⟨x, hst x.property⟩ : t)
      (le_iSup (fun z : t => ENNReal.ofReal
        (‖iteratedFDerivWithin ℝ j u t (x:E) - iteratedFDerivWithin ℝ j u t z‖ /
          dist (x:E) z ^ a)) ⟨y, hst y.property⟩)
  unfold eScaledHolderNorm
  exact add_le_add (Finset.sum_le_sum (fun j _ => mul_le_mul' le_rfl (hsup j)))
    (mul_le_mul' le_rfl (hhol k))

theorem memScaledHolder_open_restrict {s t : Set E} (hs : IsOpen s)
    (ht : IsOpen t) (hst : s ⊆ t) {k : ℕ} {a r : ℝ} {u : E → F}
    (hu : MemScaledHolder t k a r u) : MemScaledHolder s k a r u :=
  ⟨hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1.mono hst,
    lt_of_le_of_lt (eScaledHolderNorm_open_restrict_le hs ht hst k a r u) hu.2.2.2.2⟩

theorem scaledHolderNorm_open_restrict_le {s t : Set E} (hs : IsOpen s)
    (ht : IsOpen t) (hst : s ⊆ t) {k : ℕ} {a r : ℝ} {u : E → F}
    (hu : MemScaledHolder t k a r u) :
    scaledHolderNorm s k a r u ≤ scaledHolderNorm t k a r u :=
  ENNReal.toReal_mono hu.2.2.2.2.ne (eScaledHolderNorm_open_restrict_le hs ht hst k a r u)

/-- Restrict the genuine scaled Holder norm to an arbitrary uniquely
differentiable subdomain. Unlike `eScaledHolderNorm_open_restrict_le`, this
also applies to closed patches with smooth boundary: the within-domain jets
are identified by `iteratedFDerivWithin_subset` using the actual
`ContDiffOn` regularity on the containing domain. -/
theorem eScaledHolderNorm_subset_le {s t : Set E} (hs : UniqueDiffOn ℝ s)
    (ht : UniqueDiffOn ℝ t) (hst : s ⊆ t) (k : ℕ) (a r : ℝ) (u : E → F)
    (hu : ContDiffOn ℝ k u t) :
    eScaledHolderNorm s k a r u ≤ eScaledHolderNorm t k a r u := by
  have he (j : ℕ) (hj : j ≤ k) {x : E} (hx : x ∈ s) :
      iteratedFDerivWithin ℝ j u s x = iteratedFDerivWithin ℝ j u t x := by
    exact iteratedFDerivWithin_subset hst hs ht (hu.of_le (by exact_mod_cast hj)) hx
  have hsup (j : ℕ) (hj : j ≤ k) :
      eSupNormOn s (iteratedFDerivWithin ℝ j u s) ≤
        eSupNormOn t (iteratedFDerivWithin ℝ j u t) := by
    unfold eSupNormOn
    apply iSup_le
    intro x
    rw [he j hj x.property]
    exact le_iSup (fun y : t => ENNReal.ofReal ‖iteratedFDerivWithin ℝ j u t y‖)
      ⟨x, hst x.property⟩
  have hhol (j : ℕ) (hj : j ≤ k) :
      eHolderSeminormOn s a (iteratedFDerivWithin ℝ j u s) ≤
        eHolderSeminormOn t a (iteratedFDerivWithin ℝ j u t) := by
    unfold eHolderSeminormOn
    apply iSup_le
    intro x
    apply iSup_le
    intro y
    rw [he j hj x.property, he j hj y.property]
    exact le_iSup_of_le (⟨x, hst x.property⟩ : t)
      (le_iSup (fun z : t => ENNReal.ofReal
        (‖iteratedFDerivWithin ℝ j u t (x:E) -
          iteratedFDerivWithin ℝ j u t z‖ / dist (x:E) z ^ a))
        ⟨y, hst y.property⟩)
  unfold eScaledHolderNorm
  apply add_le_add
  · apply Finset.sum_le_sum
    intro j hj
    exact mul_le_mul' le_rfl (hsup j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
  · exact mul_le_mul' le_rfl (hhol k (le_rfl))

/-- The actual finite scaled Holder class restricts to a uniquely
differentiable subdomain, with no extension across that subdomain's boundary
assumed. -/
theorem memScaledHolder_subset {s t : Set E} (hs : UniqueDiffOn ℝ s)
    (ht : UniqueDiffOn ℝ t) (hst : s ⊆ t) {k : ℕ} {a r : ℝ} {u : E → F}
    (hu : MemScaledHolder t k a r u) : MemScaledHolder s k a r u := by
  refine ⟨hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1.mono hst, ?_⟩
  exact lt_of_le_of_lt
    (eScaledHolderNorm_subset_le hs ht hst k a r u hu.2.2.2.1) hu.2.2.2.2

/-- The real-valued norm has the same monotonicity on uniquely
differentiable subdomains. -/
theorem scaledHolderNorm_subset_le {s t : Set E} (hs : UniqueDiffOn ℝ s)
    (ht : UniqueDiffOn ℝ t) (hst : s ⊆ t) {k : ℕ} {a r : ℝ} {u : E → F}
    (hu : MemScaledHolder t k a r u) :
    scaledHolderNorm s k a r u ≤ scaledHolderNorm t k a r u :=
  ENNReal.toReal_mono hu.2.2.2.2.ne
    (eScaledHolderNorm_subset_le hs ht hst k a r u hu.2.2.2.1)

end SteklovLean.Realization.Finite.ScaledHolder


