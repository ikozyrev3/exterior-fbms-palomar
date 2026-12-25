module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Complex.AbelLimit
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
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
public import Mathlib.Analysis.ODE.ExistUnique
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
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Order.KonigLemma
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Tactic
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.TietzeExtension

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

/-- The genuine damped complex phase stays at least linearly separated
from zero near the marked point, with both height and angle retained. -/
theorem dampedPhase_norm_lower {q : ℝ × ℝ} (hq : ‖q‖ ≤ 1/4) :
    ‖q‖ ≤ 2 * ‖1-(Real.exp (-q.1):ℂ)*Complex.exp ((q.2:ℂ)*Complex.I)‖ := by
  let z : ℂ := Complex.mk (-q.1) q.2
  have hzre : z.re = -q.1 := by simp [z]
  have hzim : z.im = q.2 := by simp [z]
  have hlower : ‖q‖ ≤ ‖z‖ := by
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    refine max_le ?_ ?_
    · simpa [hzre] using Complex.abs_re_le_norm z
    · simpa [hzim] using Complex.abs_im_le_norm z
  have hupper : ‖z‖ ≤ 2*‖q‖ := by
    have h1 : |q.1| ≤ ‖q‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le q
    have h2 : |q.2| ≤ ‖q‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le q
    have hh := Complex.norm_le_abs_re_add_abs_im z
    rw [hzre,hzim,abs_neg] at hh
    linarith
  have hzhalf : ‖z‖ ≤ 1/2 := by linarith
  have hrem := Complex.norm_exp_sub_one_sub_id_le (show ‖z‖ ≤ 1 by linarith)
  have htri : ‖z‖ ≤ ‖Complex.exp z-1‖ + ‖Complex.exp z-1-z‖ := by
    have hh := norm_add_le (Complex.exp z-1) (-(Complex.exp z-1-z))
    have he : (Complex.exp z-1) + -(Complex.exp z-1-z) = z := by ring
    simpa only [he,norm_neg] using hh
  have hphase : Complex.exp z-1 = -((1:ℂ)-(Real.exp (-q.1):ℂ)*Complex.exp ((q.2:ℂ)*Complex.I)) := by
    have hez : z = ((-q.1:ℝ):ℂ)+(q.2:ℂ)*Complex.I := by
      apply Complex.ext <;> simp [z]
    rw [hez,Complex.exp_add,← Complex.ofReal_exp]
    ring
  rw [hphase,norm_neg] at htri
  rw [hphase] at hrem
  nlinarith [sq_nonneg ‖z‖,mul_nonneg (norm_nonneg z) (sub_nonneg.mpr hzhalf)]

/-- The actual complex phase whose logarithm supplies both joint derivative
components of the damped square series. -/
def dampedComplexPhase (q : ℝ × ℝ) : ℂ :=
  1-(Real.exp (-q.1):ℂ)*Complex.exp ((q.2:ℂ)*Complex.I)

/-- The phase is smooth on the whole coordinate plane. -/
theorem dampedComplexPhase_contDiff : ContDiff ℝ ∞ dampedComplexPhase := by
  let z : ℝ × ℝ → ℂ := fun q => ((-q.1:ℝ):ℂ)+(q.2:ℂ)*Complex.I
  have hz : ContDiff ℝ ∞ z := by
    dsimp [z]
    exact (Complex.ofRealCLM.contDiff.comp contDiff_fst.neg).add
      ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)
  have hh : ContDiff ℝ ∞ (fun q => (1:ℂ)-Complex.exp (z q)) :=
    contDiff_const.sub ((Complex.contDiff_exp (𝕜 := ℝ)).comp hz)
  have he : dampedComplexPhase = fun q => (1:ℂ)-Complex.exp (z q) := by
    funext q
    dsimp [dampedComplexPhase,z]
    rw [Complex.exp_add,← Complex.ofReal_exp]
  rw [he]
  exact hh

/-- On the open physical side the logarithmic phase stays on the genuine
principal branch of the complex logarithm. -/
theorem dampedComplexPhase_mem_slitPlane {q : ℝ × ℝ} (hq : 0 < q.1) :
    dampedComplexPhase q ∈ Complex.slitPlane := by
  let a : ℂ := (Real.exp (-q.1):ℂ)*Complex.exp ((q.2:ℂ)*Complex.I)
  have ha : ‖a‖ < 1 := by
    dsimp [a]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
      Complex.norm_exp_ofReal_mul_I,mul_one]
    exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos hq)
  rw [Complex.mem_slitPlane_iff]
  left
  change 0 < (1-a).re
  simp only [Complex.sub_re,Complex.one_re]
  exact sub_pos.mpr ((Complex.re_le_norm a).trans_lt ha)


end SteklovLean.Realization.Finite


