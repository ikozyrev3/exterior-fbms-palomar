module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Complex.AbelLimit
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.LinearAlgebra.Complex.Determinant
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Order.KonigLemma
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Tactic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.MetricSpace.HolderNorm
public import SteklovLean.Realization.Finite.ArticlePregluingGraphPatch
public import SteklovLean.Realization.Finite.SphereChartAlgebra

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! First order contact of the interpolated collar of a bridge with the sheet
graph and with the bridge tail. -/
noncomputable section
open Set Filter Topology Asymptotics
open scoped ContDiff
set_option autoImplicit false
namespace SteklovLean.Realization.Finite.BridgeScale

private abbrev Plane := ℝ × ℝ

/-- A nonnegative differentiable weight is of second order at its zeros. -/
theorem weight_flat {w : Plane → ℝ} {p : Plane} (hw : DifferentiableAt ℝ w p) (h0 : w p = 0)
    (pos : ∀ q, 0 ≤ w q) : w =o[𝓝 p] fun q => q-p := by
  have hm : IsLocalMin w p := Eventually.of_forall fun q => by rw [h0]; exact pos q
  have hd := hw.hasFDerivAt
  rw [hm.fderiv_eq_zero] at hd
  have h := hd.isLittleO
  refine h.congr_left fun q => ?_
  simp [h0]

theorem radialWeight_flat_outer {r₀ r₁ : ℝ} (h0 : 0 ≤ r₀) (h1 : r₀ < r₁) {p : Plane}
    (hp : articlePregluingRadiusSq p = r₁^2) :
    articlePregluingRadialWeight r₀ r₁ =o[𝓝 p] fun q => q-p :=
  weight_flat ((articlePregluingRadialWeight_contDiff.differentiable (by simp)) p)
    (articlePregluingRadialWeight_eq_zero_of_radiusSq_ge h0 h1 p hp.ge)
    fun q => (articlePregluingRadialWeight_mem_Icc q).1

theorem radialWeight_flat_inner {r₀ r₁ : ℝ} (h0 : 0 ≤ r₀) (h1 : r₀ < r₁) {p : Plane}
    (hp : articlePregluingRadiusSq p = r₀^2) :
    (fun q => 1 - articlePregluingRadialWeight r₀ r₁ q) =o[𝓝 p] fun q => q-p := by
  refine weight_flat (w := fun q => 1 - articlePregluingRadialWeight r₀ r₁ q) ?_ ?_ ?_
  · exact (articlePregluingRadialWeight_contDiff.differentiable (by simp) p).const_sub 1
  · change 1 - articlePregluingRadialWeight r₀ r₁ p = 0
    rw [articlePregluingRadialWeight_eq_one_of_radiusSq_le h0 h1 p hp.le,sub_self]
  · intro q
    have := (articlePregluingRadialWeight_mem_Icc (r₀ := r₀) (r₁ := r₁) q).2
    linarith

theorem radiusSq_continuous : Continuous articlePregluingRadiusSq := by
  unfold articlePregluingRadiusSq
  fun_prop

theorem flat_mul {w e : Plane → ℝ} {p : Plane} {K : Set Plane} (hw : w =o[𝓝 p] fun q => q-p)
    (he : e =O[𝓝[K] p] fun _ => (1:ℝ)) : (fun q => w q * e q) =o[𝓝[K] p] fun q => q-p := by
  have hw' : w =o[𝓝[K] p] fun q => q-p := hw.mono nhdsWithin_le_nhds
  have h := hw'.norm_right.mul_isBigO he
  simpa using h

/-- At the outer edge the collar agrees with the sheet graph to first order. -/
theorem collar_outer_contact {ρ : ℝ} (hρ : 0 < ρ) {tail plateau outer : Plane → ℝ} {p : Plane}
    {K : Set Plane} (hp : articlePregluingRadiusSq p = (4*ρ)^2)
    (h1 : plateau =O[𝓝[K] p] fun _ => (1:ℝ)) (h2 : outer =O[𝓝[K] p] fun _ => (1:ℝ)) :
    articlePregluingThreeStageInterpolation ρ tail plateau outer p = outer p ∧
    (fun q => articlePregluingThreeStageInterpolation ρ tail plateau outer q - outer q)
      =o[𝓝[K] p] fun q => q-p := by
  constructor
  · rw [articlePregluingThreeStageInterpolation_eq_outer hρ _ _ _ _ (by rw [hp]; nlinarith)]
    exact articlePregluingGraphBlend_eq_outer (by positivity) (by linarith) _ _ _ hp.ge
  · refine (flat_mul (radialWeight_flat_outer (r₀ := 3*ρ) (by positivity) (by linarith) hp)
      (h1.sub h2)).congr' ?_ EventuallyEq.rfl
    have ev : ∀ᶠ q in 𝓝 p, (2*ρ)^2 < articlePregluingRadiusSq q :=
      radiusSq_continuous.continuousAt.eventually_const_lt (by rw [hp]; nlinarith)
    filter_upwards [ev.filter_mono nhdsWithin_le_nhds] with q hq
    rw [articlePregluingThreeStageInterpolation_eq_outer hρ _ _ _ _ hq.le]
    unfold articlePregluingOuterInterpolation articlePregluingGraphBlend
    ring

/-- At the inner edge the collar agrees with the bridge tail to first order. -/
theorem collar_inner_contact {ρ : ℝ} (hρ : 0 < ρ) {tail plateau outer : Plane → ℝ} {p : Plane}
    {K : Set Plane} (hp : articlePregluingRadiusSq p = ρ^2)
    (h1 : plateau =O[𝓝[K] p] fun _ => (1:ℝ)) (h2 : tail =O[𝓝[K] p] fun _ => (1:ℝ)) :
    articlePregluingThreeStageInterpolation ρ tail plateau outer p = tail p ∧
    (fun q => articlePregluingThreeStageInterpolation ρ tail plateau outer q - tail q)
      =o[𝓝[K] p] fun q => q-p := by
  constructor
  · exact articlePregluingGraphBlend_eq_inner hρ.le (by linarith) _ _ _ hp.le
  · refine (flat_mul (radialWeight_flat_inner (r₁ := 2*ρ) hρ.le (by linarith) hp)
      (h1.sub h2)).congr' ?_ EventuallyEq.rfl
    have ev : ∀ᶠ q in 𝓝 p, articlePregluingRadiusSq q < (2*ρ)^2 :=
      radiusSq_continuous.continuousAt.eventually_lt_const (by rw [hp]; nlinarith)
    filter_upwards [ev.filter_mono nhdsWithin_le_nhds] with q hq
    rw [articlePregluingThreeStageInterpolation_eq_inner hρ _ _ _ _ hq.le]
    unfold articlePregluingInnerInterpolation articlePregluingGraphBlend
    ring

/-- The graph of a height in the sphere chart. -/
def chartGraph (h : Plane → ℝ) (q : Plane) : ExteriorAmbient :=
  sphereChart (articlePregluingVerticalGraphPoint h q)

theorem graphPoint_sub (f h : Plane → ℝ) (q : Plane) :
    articlePregluingVerticalGraphPoint f q - articlePregluingVerticalGraphPoint h q =
      (f q - h q) • EuclideanSpace.single 2 1 := by
  unfold articlePregluingVerticalGraphPoint
  rw [sub_smul]
  abel

theorem graphPoint_continuousWithinAt {h : Plane → ℝ} {K : Set Plane} {p : Plane}
    (hc : ContinuousWithinAt h K p) :
    ContinuousWithinAt (articlePregluingVerticalGraphPoint h) K p := by
  unfold articlePregluingVerticalGraphPoint
  exact ((continuous_fst.continuousWithinAt.smul continuousWithinAt_const).add
    (continuous_snd.continuousWithinAt.smul continuousWithinAt_const)).add
      (hc.smul continuousWithinAt_const)

theorem chartGraph_contact {f h : Plane → ℝ} {K : Set Plane} {p : Plane} (eq : f p = h p)
    (contact : (fun q => f q - h q) =o[𝓝[K] p] fun q => q-p) (hc : ContinuousWithinAt h K p)
    (hd : sphereChartDenom (articlePregluingVerticalGraphPoint h p) ≠ 0) :
    (fun q => chartGraph f q - chartGraph h q) =o[𝓝[K] p] fun q => q-p := by
  let P := articlePregluingVerticalGraphPoint h p
  have hst : HasStrictFDerivAt sphereChart (fderiv ℝ sphereChart P) P :=
    (sphereChart_contDiffAt_of_denom_ne P hd).hasStrictFDerivAt (by simp)
  have hf : ContinuousWithinAt f K p := by
    have h0 : Tendsto (fun q => q-p) (𝓝[K] p) (𝓝 0) := by
      have : Tendsto (fun q => q-p) (𝓝 p) (𝓝 (p-p)) := (continuous_id.sub continuous_const).tendsto p
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h1 := contact.isBigO.trans_tendsto h0
    have h2 := h1.add hc
    unfold ContinuousWithinAt
    rw [eq]
    simpa using h2
  have pf : articlePregluingVerticalGraphPoint f p = P := by
    unfold P articlePregluingVerticalGraphPoint
    rw [eq]
  have lim : Tendsto (fun q => (articlePregluingVerticalGraphPoint f q,
      articlePregluingVerticalGraphPoint h q)) (𝓝[K] p) (𝓝 (P,P)) := by
    have h1 := graphPoint_continuousWithinAt hf
    unfold ContinuousWithinAt at h1
    rw [pf] at h1
    exact h1.prodMk_nhds (graphPoint_continuousWithinAt hc)
  have big := hst.isBigO_sub.comp_tendsto lim
  refine (big.trans (IsBigO.of_bound 1 (Eventually.of_forall fun q => ?_))).trans_isLittleO contact
  simp only [Function.comp_apply,graphPoint_sub,norm_smul]
  simp


end SteklovLean.Realization.Finite.BridgeScale
