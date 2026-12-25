module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.ImplicitContDiff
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
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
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
public import Mathlib.LinearAlgebra.Complex.Determinant
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Order.KonigLemma
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Tactic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.MetricSpace.HolderNorm

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Realization.Finite.ScaledHolder
end SteklovLean.Realization.Finite.ScaledHolder

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder
set_option maxHeartbeats 1500000

theorem log_slope_smooth {x : ℝ} (hx : 0 < x) :
    ContDiffAt ℝ 5 (dslope Real.log 1) x := by
  by_cases h : x = 1
  · subst x
    obtain ⟨p,hp⟩ := analyticAt_log hx
    exact hp.has_fpower_series_dslope_fslope.analyticAt.contDiffAt
  apply ContDiffAt.congr_of_eventuallyEq _ (dslope_eventuallyEq_slope_of_ne Real.log h)
  change ContDiffAt ℝ 5 (fun t : ℝ => (t-1)⁻¹ • (Real.log t - Real.log 1)) x
  fun_prop (disch := first | exact sub_ne_zero.mpr h | exact hx.ne')

def catFactor (y q : ℝ) : ℝ :=
  let t := Real.sqrt (y^2-q^2)
  let u := Real.sqrt (1-q^2)
  ((1+(y+1)/(t+u))/(1+u)) * dslope Real.log 1 ((y+t)/(1+u))

theorem cat_smooth {y q : ℝ} (hy : 1/2 < y) (hq : 0 ≤ q) (hq' : q ≤ 1/8) :
    ContDiffAt ℝ 5 (fun z : ℝ × ℝ => catFactor z.1 z.2) (y,q) := by
  have ht : 0 < y^2-q^2 := by nlinarith
  have hu : 0 < 1-q^2 := by nlinarith
  have hy' : 0 < y := by linarith
  have htu := Real.sqrt_pos.2 ht
  have hlog := log_slope_smooth (show 0 < (y+Real.sqrt (y^2-q^2))/(1+Real.sqrt (1-q^2)) by positivity)
  unfold catFactor
  dsimp only
  apply ContDiffAt.mul
  · fun_prop (disch := first | exact ht.ne' | exact hu.ne' | positivity)
  · apply hlog.comp (f := fun z : ℝ × ℝ => (z.1+Real.sqrt (z.1^2-z.2^2))/(1+Real.sqrt (1-z.2^2))) (y,q)
    fun_prop (disch := first | exact ht.ne' | exact hu.ne' | positivity)


theorem cat_identity {y q : ℝ} (hy : 1/2 < y) (hq : 0 < q) (hq' : q ≤ 1/8) :
    Real.arcosh (y/q) - Real.arcosh (1/q) = (y-1)*catFactor y q := by
  let t := Real.sqrt (y^2-q^2)
  let u := Real.sqrt (1-q^2)
  have ht : 0 < y^2-q^2 := by nlinarith
  have hu : 0 < 1-q^2 := by nlinarith
  have ht' : 0 < t := Real.sqrt_pos.2 ht
  have hu' : 0 < u := Real.sqrt_pos.2 hu
  have hy' : 0 < y := by linarith
  have hs (b : ℝ) (hb : 0 ≤ b^2-q^2) :
      Real.sqrt ((b/q)^2-1) = Real.sqrt (b^2-q^2)/q := by
    rw [show (b/q)^2-1 = (b^2-q^2)/q^2 by field_simp,Real.sqrt_div hb,Real.sqrt_sq hq.le]
  have he : t-u = (y-1)*(y+1)/(t+u) := by
    apply (eq_div_iff (by positivity : t+u ≠ 0)).mpr
    have ht2 : t^2 = y^2-q^2 := Real.sq_sqrt ht.le
    have hu2 : u^2 = 1-q^2 := Real.sq_sqrt hu.le
    nlinarith
  unfold Real.arcosh
  rw [hs y ht.le,hs 1 (by simpa using hu.le),one_pow,← add_div,← add_div]
  change Real.log ((y+t)/q) - Real.log ((1+u)/q) = _
  rw [← Real.log_div (by positivity) (by positivity),div_div_div_cancel_right₀ hq.ne']
  have hd := sub_smul_dslope Real.log 1 ((y+t)/(1+u))
  rw [smul_eq_mul,Real.log_one,sub_zero] at hd
  rw [← hd]
  change _ = (y-1)*(((1+(y+1)/(t+u))/(1+u))*_)
  rw [← mul_assoc]
  congr 1
  rw [← mul_div_assoc,mul_add,mul_one,← mul_div_assoc,← he]
  field_simp
  ring

end SteklovLean.Realization.Finite.BridgeScale


