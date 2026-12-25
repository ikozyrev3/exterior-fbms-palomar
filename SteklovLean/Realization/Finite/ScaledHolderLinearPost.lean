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
public import Mathlib.Analysis.Calculus.TaylorIntegral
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

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
open Set
open scoped ENNReal ContDiff
namespace SteklovLean.Realization.Finite.ScaledHolder
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Postcomposition by a continuous linear map acts on all the actual
within-domain jets, with its operator norm as bound. -/
theorem eScaledHolderNorm_linear_post_le {s : Set E} (hs : UniqueDiffOn ℝ s)
    (L : F →L[ℝ] G) {k : ℕ} {a r : ℝ} {f : E → F}
    (hf : MemScaledHolder s k a r f) :
    eScaledHolderNorm s k a r (L ∘ f) ≤ ENNReal.ofReal ‖L‖ * eScaledHolderNorm s k a r f := by
  have hj (j : ℕ) (hj : j ≤ k) (x : E) (hx : x ∈ s) :
      iteratedFDerivWithin ℝ j (L ∘ f) s x =
        L.compContinuousMultilinearMap (iteratedFDerivWithin ℝ j f s x) :=
    L.iteratedFDerivWithin_comp_left
      ((hf.2.2.2.1.of_le (by exact_mod_cast hj)) x hx) hs hx le_rfl
  have hsup (j : ℕ) (hj' : j ≤ k) :
      eSupNormOn s (iteratedFDerivWithin ℝ j (L ∘ f) s) ≤
        ENNReal.ofReal ‖L‖ * eSupNormOn s (iteratedFDerivWithin ℝ j f s) := by
    apply iSup_le
    intro x
    change ENNReal.ofReal ‖iteratedFDerivWithin ℝ j (L ∘ f) s x‖ ≤ _
    rw [hj j hj' x x.property]
    calc
      _ ≤ ENNReal.ofReal (‖L‖ * ‖iteratedFDerivWithin ℝ j f s x‖) :=
        ENNReal.ofReal_le_ofReal (L.norm_compContinuousMultilinearMap_le _)
      _ ≤ _ := by
        rw [ENNReal.ofReal_mul (norm_nonneg _)]
        exact mul_le_mul' le_rfl (ofReal_norm_le_eSupNormOn s _ x x.property)
  have hhol : eHolderSeminormOn s a (iteratedFDerivWithin ℝ k (L ∘ f) s) ≤
      ENNReal.ofReal ‖L‖ * eHolderSeminormOn s a (iteratedFDerivWithin ℝ k f s) := by
    apply iSup_le
    intro x
    apply iSup_le
    intro y
    change ENNReal.ofReal
      (‖iteratedFDerivWithin ℝ k (L ∘ f) s x - iteratedFDerivWithin ℝ k (L ∘ f) s y‖ /
        dist (x:E) y ^ a) ≤ _
    rw [hj k le_rfl x x.property, hj k le_rfl y y.property]
    have he : L.compContinuousMultilinearMap (iteratedFDerivWithin ℝ k f s x) -
        L.compContinuousMultilinearMap (iteratedFDerivWithin ℝ k f s y) =
        L.compContinuousMultilinearMap
          (iteratedFDerivWithin ℝ k f s x - iteratedFDerivWithin ℝ k f s y) := by
      ext v
      exact (L.map_sub _ _).symm
    rw [he]
    calc
      _ ≤ ENNReal.ofReal ((‖L‖ *
          ‖iteratedFDerivWithin ℝ k f s x - iteratedFDerivWithin ℝ k f s y‖) / dist (x:E) y ^ a) :=
        ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (L.norm_compContinuousMultilinearMap_le _)
          (Real.rpow_nonneg dist_nonneg _))
      _ = ENNReal.ofReal ‖L‖ * ENNReal.ofReal
          (‖iteratedFDerivWithin ℝ k f s x - iteratedFDerivWithin ℝ k f s y‖ / dist (x:E) y ^ a) := by
        rw [mul_div_assoc, ENNReal.ofReal_mul (norm_nonneg _)]
      _ ≤ _ := mul_le_mul' le_rfl
        (ofReal_holderQuotient_le s a _ x y x.property y.property)
  unfold eScaledHolderNorm
  rw [mul_add, Finset.mul_sum]
  apply add_le_add
  · apply Finset.sum_le_sum
    intro j hj'
    calc
      _ ≤ ENNReal.ofReal (r^j) * (ENNReal.ofReal ‖L‖ *
          eSupNormOn s (iteratedFDerivWithin ℝ j f s)) :=
        mul_le_mul' le_rfl (hsup j (Nat.le_of_lt_succ (Finset.mem_range.mp hj')))
      _ = _ := by ring
  · calc
      _ ≤ ENNReal.ofReal (r ^ ((k:ℝ)+a)) * (ENNReal.ofReal ‖L‖ *
          eHolderSeminormOn s a (iteratedFDerivWithin ℝ k f s)) := mul_le_mul' le_rfl hhol
      _ = _ := by ring

theorem memScaledHolder_linear_post {s : Set E} (hs : UniqueDiffOn ℝ s)
    (L : F →L[ℝ] G) {k : ℕ} {a r : ℝ} {f : E → F} (hf : MemScaledHolder s k a r f) :
    MemScaledHolder s k a r (L ∘ f) :=
  ⟨hf.1,hf.2.1,hf.2.2.1,L.contDiff.comp_contDiffOn hf.2.2.2.1,
    (eScaledHolderNorm_linear_post_le hs L hf).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2.2.2.2)⟩

theorem scaledHolderNorm_linear_post_le {s : Set E} (hs : UniqueDiffOn ℝ s)
    (L : F →L[ℝ] G) {k : ℕ} {a r : ℝ} {f : E → F} (hf : MemScaledHolder s k a r f) :
    scaledHolderNorm s k a r (L ∘ f) ≤ ‖L‖ * scaledHolderNorm s k a r f := by
  have ht : ENNReal.ofReal ‖L‖ * eScaledHolderNorm s k a r f < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2.2.2.2
  simpa only [scaledHolderNorm,ENNReal.toReal_mul,ENNReal.toReal_ofReal (norm_nonneg _)] using
    ENNReal.toReal_mono ht.ne (eScaledHolderNorm_linear_post_le hs L hf)

end SteklovLean.Realization.Finite.ScaledHolder


