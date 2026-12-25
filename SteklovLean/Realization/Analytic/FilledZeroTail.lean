module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.Conformal
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Fourier.AddCircle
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
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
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
public import Mathlib.Topology.MetricSpace.HolderNorm

@[expose] public section

/-! The actual zero-mode tail kernel from the proof of lem:filled (TeX lines
1512--1519). These estimates do not assert the filled-sheet inverse or Robin
solvability. They use the literal w=tanh and actual improper Bochner integrals. -/
noncomputable section
namespace Steklov.Realization.Analytic
open MeasureTheory Set

def filledZeroTailKernel (t x : ℝ) : ℝ :=
  Real.tanh (t+x)-Real.tanh t+x*Real.tanh t*Real.tanh (t+x)

theorem abs_filledZeroTailKernel_le (t : ℝ) {x : ℝ} (hx : 0≤x) :
    |filledZeroTailKernel t x|≤2+x := by
  have ht := (Real.abs_tanh_lt_one t).le
  have htx := (Real.abs_tanh_lt_one (t+x)).le
  have hp : |x*Real.tanh t*Real.tanh (t+x)|≤x := by
    rw [abs_mul,abs_mul,abs_of_nonneg hx]
    nlinarith [abs_nonneg (Real.tanh t),abs_nonneg (Real.tanh (t+x)),
      mul_le_mul ht htx (abs_nonneg _) zero_le_one]
  exact (abs_add_le _ _).trans (by
    have hs := (abs_sub (Real.tanh (t+x)) (Real.tanh t)).trans (add_le_add htx ht)
    change |Real.tanh (t+x)-Real.tanh t|+|x*Real.tanh t*Real.tanh (t+x)|≤2+x
    linarith)

theorem integrable_filledTailMajorant {δ : ℝ} (hδ : 0<δ) :
    IntegrableOn (fun x : ℝ => (2+x)*Real.exp (-δ*x)) (Ioi 0) := by
  have h0 := integrableOn_exp_mul_Ioi (neg_neg_of_pos hδ) (0 : ℝ)
  have h1 := integrableOn_rpow_mul_exp_neg_mul_rpow
    (s := 1) (p := 1) (b := δ) (by norm_num) (by norm_num) hδ
  have h1' : IntegrableOn (fun x : ℝ => x*Real.exp (-δ*x)) (Ioi 0) := by
    simpa only [Real.rpow_one] using h1
  have he : (fun x : ℝ => (2+x)*Real.exp (-δ*x)) =
      (fun x => 2*Real.exp (-δ*x)+x*Real.exp (-δ*x)) := by funext x; ring
  rw [he]
  exact (h0.const_mul 2).add h1'

theorem integral_filledTailMajorant {δ : ℝ} (hδ : 0<δ) :
    (∫ x : ℝ in Ioi 0, (2+x)*Real.exp (-δ*x)) = 2/δ+1/δ^2 := by
  have h0 := integrableOn_exp_mul_Ioi (neg_neg_of_pos hδ) (0 : ℝ)
  have h1 : IntegrableOn (fun x : ℝ => x*Real.exp (-δ*x)) (Ioi 0) := by
    simpa only [Real.rpow_one] using integrableOn_rpow_mul_exp_neg_mul_rpow
      (s := 1) (p := 1) (b := δ) (by norm_num) (by norm_num) hδ
  have hi := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (by norm_num) hδ
  norm_num [Real.Gamma_add_one,Real.Gamma_one,Real.rpow_natCast] at hi
  have he : (fun x : ℝ => (2+x)*Real.exp (-δ*x)) =
      (fun x => 2*Real.exp (-δ*x)+x*Real.exp (-δ*x)) := by funext x; ring
  rw [he,integral_add (h0.const_mul 2) h1,integral_const_mul]
  simp only [integral_exp_mul_Ioi (neg_neg_of_pos hδ) 0,mul_zero,Real.exp_zero]
  have hi' : (∫ x : ℝ in Ioi 0, x*Real.exp (-δ*x)) = (1/δ)^2 := by
    simpa only [neg_mul,one_div,inv_pow] using hi
  rw [hi']
  ring

theorem filledZeroTail_weighted_bound {δ A t : ℝ} (hδ : 0<δ) (hA : 0≤A)
    (q : ℝ → ℝ) (hq : Continuous q)
    (hdecay : ∀ x : ℝ, 0≤x → |q (t+x)|≤A*Real.exp (-δ*(t+x))) :
    IntegrableOn (fun x => filledZeroTailKernel t x*q (t+x)) (Ioi 0) ∧
    |∫ x : ℝ in Ioi 0, filledZeroTailKernel t x*q (t+x)| ≤
      A*Real.exp (-δ*t)*(2/δ+1/δ^2) := by
  have hb (x : ℝ) (hx : 0≤x) :
      ‖filledZeroTailKernel t x*q (t+x)‖ ≤
        (A*Real.exp (-δ*t))*((2+x)*Real.exp (-δ*x)) := by
    rw [Real.norm_eq_abs,abs_mul]
    have h := mul_le_mul (abs_filledZeroTailKernel_le t hx) (hdecay x hx)
      (abs_nonneg _) (by positivity : 0≤2+x)
    refine h.trans_eq ?_
    rw [show -δ*(t+x)=(-δ*t)+(-δ*x) by ring,Real.exp_add]
    ring
  have hg := (integrable_filledTailMajorant hδ).const_mul (A*Real.exp (-δ*t))
  have ht : Continuous Real.tanh := by
    have h := Real.continuous_sinh.div Real.continuous_cosh (fun x => (Real.cosh_pos x).ne')
    exact h.congr (fun x => (Real.tanh_eq_sinh_div_cosh (x := x)).symm)
  have htq : Continuous (fun x : ℝ => t+x) := continuous_const.add continuous_id
  have hc : Continuous (fun x => filledZeroTailKernel t x*q (t+x)) :=
    (((ht.comp htq).sub continuous_const).add
      ((continuous_id.mul continuous_const).mul (ht.comp htq))).mul (hq.comp htq)
  have ha := (ae_restrict_mem (μ := volume) measurableSet_Ioi).mono (fun x hx => hb x hx.le)
  refine ⟨hg.mono' hc.aestronglyMeasurable ha,?_⟩
  have hn := norm_integral_le_of_norm_le hg ha
  rw [integral_const_mul,integral_filledTailMajorant hδ,Real.norm_eq_abs] at hn
  exact hn


end Steklov.Realization.Analytic
