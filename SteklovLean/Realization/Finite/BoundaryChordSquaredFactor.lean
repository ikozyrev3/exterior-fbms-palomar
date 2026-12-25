module

public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Complex.AbelLimit
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Order.KonigLemma
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Realization.Finite.AnnulusMetric
public import SteklovLean.Realization.Finite.LogarithmicPoleSmoothCorrection

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

/-- The literal three-dimensional catenoid chord admits an exact separation
into the flat cylinder's cosh-minus-cos factor and the vertical correction. -/
theorem annulusChord_squared_cosh_cos (c t θ : ℝ) (w : ℝ × ℝ) :
    ‖annulusPosition c (t+w.1) (θ+w.2) - annulusPosition c t θ‖^2 =
      neckScale c ^ 2 * (2 * Real.cosh (t+w.1) * Real.cosh t *
        (Real.cosh w.1 - Real.cos w.2) + w.1^2 - (Real.sinh w.1)^2) := by
  have hang (A B x y : ℝ) :
      (A * Real.cos (x+y) - B * Real.cos x)^2 +
        (A * Real.sin (x+y) - B * Real.sin x)^2 =
      A^2+B^2-2*A*B*Real.cos y := by
    rw [Real.cos_add, Real.sin_add]
    have hx := Real.sin_sq_add_cos_sq x
    have hy := Real.sin_sq_add_cos_sq y
    linear_combination A^2*(Real.sin y^2+Real.cos y^2)*hx + A^2*hy +
      B^2*hx - 2*A*B*Real.cos y*hx
  have hhyp : Real.cosh (t+w.1)^2 + Real.cosh t^2 -
      2*Real.cosh (t+w.1)*Real.cosh t*Real.cosh w.1 = -Real.sinh w.1^2 := by
    rw [Real.cosh_add]
    have ht := Real.cosh_sq_sub_sinh_sq t
    have hw := Real.cosh_sq_sub_sinh_sq w.1
    linear_combination -(Real.cosh t)^2*hw - (Real.sinh w.1)^2*ht
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [annulusPosition,annulusCoordinates,annulusRadius,annulusHeight,
    WithLp.ofLp_sub, WithLp.ofLp_toLp, Pi.sub_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num only [Matrix.cons_val, Fin.isValue]
  rw [hang]
  have hmul := congrArg (fun z : ℝ => neckScale c^2*z) hhyp
  nlinarith [hmul]


/-- The cylinder factor is exactly the squared flat distance times the
analytic normalized hyperbolic-sine factor, including at the origin. -/
theorem cylinder_cosh_cos_sinch (w : ℝ × ℝ) :
    2*(Real.cosh w.1-Real.cos w.2) =
      (w.1^2+w.2^2) * ‖poleSinch (poleComplexCoordinates w / 2)‖^2 := by
  let z : ℂ := poleComplexCoordinates w / 2
  have hz : z = ((w.1/2 : ℝ) : ℂ) + ((w.2/2 : ℝ) : ℂ)*Complex.I := by
    dsimp [z,poleComplexCoordinates]
    push_cast
    ring
  have hsinch := congrArg Complex.normSq (poleSinch_mul z)
  rw [Complex.normSq_mul] at hsinch
  have hzsq : Complex.normSq z = (w.1^2+w.2^2)/4 := by
    rw [hz,Complex.normSq_apply]
    simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
    ring
  have hsinh : Complex.normSq (Complex.sinh z) =
      (Real.sinh (w.1/2)*Real.cos (w.2/2))^2 +
      (Real.cosh (w.1/2)*Real.sin (w.2/2))^2 := by
    rw [hz,Complex.sinh_add,Complex.sinh_mul_I,Complex.cosh_mul_I,Complex.normSq_apply]
    rw [← Complex.ofReal_sinh,← Complex.ofReal_cosh,← Complex.ofReal_sin,← Complex.ofReal_cos]
    simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
    ring
  rw [hzsq,hsinh] at hsinch
  rw [Complex.sq_norm]
  have ht := Real.cosh_sq_sub_sinh_sq (w.1/2)
  have ha := Real.sin_sq_add_cos_sq (w.2/2)
  have hc : Real.cosh w.1 = Real.cosh (w.1/2)^2 + Real.sinh (w.1/2)^2 := by
    convert Real.cosh_two_mul (w.1/2) using 1 <;> congr 1 <;> ring
  have hd : Real.cos w.2 = 2*Real.cos (w.2/2)^2-1 := by
    convert Real.cos_two_mul (w.2/2) using 1 <;> congr 1 <;> ring
  rw [hc,hd]
  nlinarith [ht,ha,hsinch]


/-- Exact analytic factorization of the literal catenoid chord squared.
The second term is the vertical correction and vanishes to fourth order. -/
theorem annulusChord_squared_sinch (c t θ : ℝ) (w : ℝ × ℝ) :
    ‖annulusPosition c (t+w.1) (θ+w.2) - annulusPosition c t θ‖^2 =
      annulusRadius c t^2 *
        ((Real.cosh (t+w.1)/Real.cosh t) * (w.1^2+w.2^2) *
          ‖poleSinch (poleComplexCoordinates w / 2)‖^2 +
        w.1^2 * (1-‖poleSinch (w.1 : ℂ)‖^2) / Real.cosh t^2) := by
  have hreal : Real.sinh w.1^2 = w.1^2 * ‖poleSinch (w.1 : ℂ)‖^2 := by
    have hh := congrArg Complex.normSq (poleSinch_mul (w.1 : ℂ))
    rw [Complex.normSq_mul,Complex.normSq_ofReal,← Complex.ofReal_sinh,
      Complex.normSq_ofReal] at hh
    rw [Complex.sq_norm]
    nlinarith [hh]
  have hh := annulusChord_squared_cosh_cos c t θ w
  have hcyl := cylinder_cosh_cos_sinch w
  rw [hreal] at hh
  rw [hh]
  dsimp [annulusRadius]
  have hn := (Real.cosh_pos t).ne'
  field_simp
  linear_combination neckScale c^2 * Real.cosh (t+w.1) * Real.cosh t * hcyl


end SteklovLean.Realization.Finite
