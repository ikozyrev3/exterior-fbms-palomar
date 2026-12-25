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
public import SteklovLean.Realization.Finite.ScaledHolderCompositionBound

@[expose] public section

/-! The chain-rule product term in the higher shifted-field estimate. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
open Set
open scoped NNReal
namespace SteklovLean.Realization.Finite
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The actual chain-rule product has the original scaled norm bounded
by the composed derivative norm and the displacement derivative norm. -/
theorem scaled_shift_chain_product_general
    {S T : Set E} (hc : Convex ℝ S) (ho : IsOpen S) (ht : IsOpen T)
    {U : E → E →L[ℝ] F} {g d : E → E} {k : ℕ} {a r ε M D : ℝ} {K : ℝ≥0}
    (hu : ScaledHolder.MemScaledHolder T k a r U)
    (hn : ScaledHolder.scaledHolderNorm T k a r U ≤ ε/r)
    (hg : ScaledHolder.MemScaledHolder S k a r g)
    (hgN : ScaledHolder.scaledHolderNorm S k a r g ≤ M)
    (hgL : LipschitzOnWith K g S)
    (hM : 0 ≤ M)
    (hmap : MapsTo g S T)
    (hd : ScaledHolder.MemScaledHolder S k a r (fderiv ℝ d))
    (hdN : ScaledHolder.scaledHolderNorm S k a r (fderiv ℝ d) ≤ D)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2*r) :
    ScaledHolder.MemScaledHolder S k a r
      (fun x => (U (g x)).comp (fderiv ℝ d x)) ∧
    ScaledHolder.scaledHolderNorm S k a r
      (fun x => (U (g x)).comp (fderiv ℝ d x)) ≤
        (ScaledHolder.productConstant k : ℝ) *
          (ScaledHolder.compositionConstant a k (M/r) (r*(K:ℝ)/r) * (ε/r)) * D := by
  let : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
  let : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
  let : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
  let : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
  have hU := hu
  have hUN := hn
  have hComp := ScaledHolder.memScaledHolder_comp hc ho.uniqueDiffOn ht.uniqueDiffOn
    (by linarith [hu.2.2.1] : 0 < 2*r) hdiam k hU hg hgL hmap
  have hCompN : ScaledHolder.scaledHolderNorm S k a r (U ∘ g) ≤
      ScaledHolder.compositionConstant a k (M/r) (r*(K:ℝ)/r) * (ε/r) := by
    have h := ScaledHolder.scaledHolderNorm_comp_le hc ho.uniqueDiffOn ht.uniqueDiffOn
      k M hU hg hgL hmap hdiam hM hgN
    apply h.trans
    exact mul_le_mul_of_nonneg_left hUN (zero_le_one.trans
      (ScaledHolder.compositionConstant_ge_one a k (div_nonneg hM hu.2.2.1.le)
        (div_nonneg (mul_nonneg hu.2.2.1.le K.coe_nonneg) hu.2.2.1.le)))
  let L := ContinuousLinearMap.compL ℝ E E F
  have hm := ScaledHolder.memScaledHolder_bilinear hc ho.uniqueDiffOn
    (by linarith [hu.2.2.1] : 0 < 2*r) hdiam k L hComp hd
  refine ⟨hm,?_⟩
  have h := ScaledHolder.scaledHolderNorm_bilinear_le hc ho.uniqueDiffOn k L hComp hd hdiam
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.norm_compL_le ℝ E E F
  have hD0 := ScaledHolder.scaledHolderNorm_nonneg S k a r (fderiv ℝ d)
  have hD' : 0 ≤ D := hD0.trans hdN
  have hP : 0 ≤ ScaledHolder.compositionConstant a k (M/r) (r*(K:ℝ)/r) :=
    zero_le_one.trans (ScaledHolder.compositionConstant_ge_one a k
      (div_nonneg hM hu.2.2.1.le)
      (div_nonneg (mul_nonneg hu.2.2.1.le K.coe_nonneg) hu.2.2.1.le))
  have heps : 0 ≤ ε := (div_nonneg_iff.mp ((ScaledHolder.scaledHolderNorm_nonneg _ _ _ _ _).trans hn)).resolve_right (by intro h; linarith [hu.2.2.1]) |>.1
  have hp := (ScaledHolder.scaledHolderNorm_nonneg _ _ _ _ _).trans hCompN
  apply h.trans
  calc
    _ ≤ (ScaledHolder.productConstant k : ℝ)*1*
        ScaledHolder.scaledHolderNorm S k a r (U ∘ g) *
          ScaledHolder.scaledHolderNorm S k a r (fderiv ℝ d) := by
      gcongr
      exact ScaledHolder.scaledHolderNorm_nonneg _ _ _ _ _
    _ ≤ (ScaledHolder.productConstant k : ℝ)*1*
        (ScaledHolder.compositionConstant a k (M/r) (r*(K:ℝ)/r)*(ε/r))*D := by
      gcongr
    _ = _ := by ring

end SteklovLean.Realization.Finite


