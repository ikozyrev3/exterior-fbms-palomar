module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.FDeriv.Extend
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
public import SteklovLean.Realization.Finite.ArticleInitialErrorScale

@[expose] public section

noncomputable section
open Filter Set
open scoped Topology
namespace SteklovLean.Realization.Finite

/-- The matching radius beats every inverse power of the logarithmic
scale of the zero-force parameter. -/
theorem articleMatchingRadius_log_power_tendsto (N : ℕ) :
    Tendsto (fun τ : ℝ => articleInitialErrorMatchingRadius τ * |Real.log τ|^N)
      (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun τ : ℝ => -Real.log τ / 2) (𝓝[>] 0) atTop :=
    (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).atTop_div_const
      (by norm_num : (0:ℝ) < 2)
  have hpow := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N).comp ht
  have hlim := hpow.const_mul ((5/2:ℝ)*2^N)
  rw [mul_zero] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
      with τ hτ h1
  have hp : 0 < τ := hτ
  have he : Real.exp (-(-Real.log τ/2)) = Real.sqrt τ := by
    rw [neg_div,neg_neg,← Real.log_sqrt hp.le,Real.exp_log (Real.sqrt_pos.mpr hp)]
  simp only [Function.comp_apply,articleInitialErrorMatchingRadius,articleInitialErrorRho,
    he,abs_of_nonpos (Real.log_nonpos hp.le h1.le)]
  rw [div_pow]
  field_simp

/-- Simultaneous scale window, allowing any fixed multiplicative
neighbourhood of R and any positive polynomial cutoff exponent. -/
theorem articleMatchingRadius_window (N : ℕ) (hN : 0 < N)
    {L B δ : ℝ} (hL : 1 ≤ L) (hB : 0 < B) (hδ : 0 < δ) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0,
      let s := |Real.log τ|
      let R := articleInitialErrorMatchingRadius τ
      0 < τ ∧ τ < 1 ∧ 1 ≤ s ∧ 0 < R ∧
      L*R ≤ (s^N)⁻¹/B ∧ (s^N)⁻¹/B < min δ 1 := by
  have hL' : 0 < L := by linarith
  have hδ' : 0 < min δ 1 := by positivity
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds,
    Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-1),
    Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-(2/(min δ 1*B))),
    (articleMatchingRadius_log_power_tendsto N).eventually_lt_const
      (by positivity : (0:ℝ) < 1/(L*B))] with τ hτ h1 hs ht hr
  intro s R
  have hp : 0 < τ := hτ
  have hs1 : 1 ≤ s := by unfold s; linarith [neg_le_abs (Real.log τ)]
  have hs0 : 0 < s := by linarith
  have hR : 0 < R := by unfold R articleInitialErrorMatchingRadius articleInitialErrorRho; positivity
  refine ⟨hp,h1,hs1,hR,?_,?_⟩
  · change R*s^N < 1/(L*B) at hr
    rw [le_div_iff₀ hB]
    rw [← one_div,le_div_iff₀ (by positivity)]
    linarith [(lt_div_iff₀ (by positivity : 0 < L*B)).mp hr]
  · have hlow : 2/(min δ 1*B) ≤ s := by unfold s; linarith [neg_le_abs (Real.log τ)]
    have hpow := hlow.trans (le_self_pow₀ hs1 hN.ne')
    rw [div_lt_iff₀ hB,← one_div,div_lt_iff₀ (by positivity)]
    linarith [(div_le_iff₀ (by positivity : 0 < min δ 1*B)).mp hpow]

/-- On all radii from R/L to 1 the extra logarithm costs at most one
power of the article scale. -/
theorem articleMatchingRadius_log_loss {τ r L : ℝ} (hτ : 0 < τ)
    (hs : 1 ≤ |Real.log τ|) (hL : 1 ≤ L)
    (hlo : articleInitialErrorMatchingRadius τ / L ≤ r) (hhi : r ≤ 1) :
    (1+|Real.log τ|)*(1+|Real.log r|) ≤ (4+2*Real.log L)*|Real.log τ|^2 := by
  have hL' : 0 < L := by linarith
  have hρ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have hlow : Real.sqrt τ / L ≤ r := by
    apply le_trans _ hlo
    apply div_le_div_of_nonneg_right _ hL'.le
    unfold articleInitialErrorMatchingRadius articleInitialErrorRho
    linarith
  have hr : 0 < r := (div_pos hρ hL').trans_le hlow
  have hlog := Real.log_le_log (div_pos hρ hL') hlow
  rw [Real.log_div hρ.ne' hL'.ne',Real.log_sqrt hτ.le] at hlog
  have hlogL := Real.log_nonneg hL
  have h1 : 1+|Real.log r| ≤ (2+Real.log L)*|Real.log τ| := by
    rw [abs_of_nonpos (Real.log_nonpos hr.le hhi)]
    nlinarith [neg_le_abs (Real.log τ),mul_le_mul_of_nonneg_left hs hlogL]
  calc
    _ ≤ (2*|Real.log τ|)*((2+Real.log L)*|Real.log τ|) :=
      mul_le_mul (by linarith) h1 (by positivity) (by positivity)
    _ = _ := by ring


end SteklovLean.Realization.Finite
