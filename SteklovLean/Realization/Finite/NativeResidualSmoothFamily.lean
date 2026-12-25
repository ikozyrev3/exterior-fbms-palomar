module

public import SteklovLean.Realization.Finite.NativeResidualFamily

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology BigOperators ContDiff NNReal
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- A continuous selected right inverse is the genuine smooth local inverse
near an invertible derivative. The local inverse and its regularity come
from Mathlib IFT; the selection itself is not assumed differentiable. -/
theorem contDiffAt_continuous_rightInverse_of_equiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {g : F → E}
    (q : F) (e : E ≃L[ℝ] F) (hf : ContDiffAt ℝ ∞ f (g q))
    (hfd : HasFDerivAt f e.toContinuousLinearMap (g q)) (hg : ContinuousAt g q)
    (hright : ∀ᶠ y in 𝓝 q, f (g y) = y) : ContDiffAt ℝ ∞ g q := by
  have hvalue := hright.self_of_nhds
  have hs := hf.hasStrictFDerivAt' hfd (by simp)
  have hleft := hg.tendsto.eventually hs.eventually_left_inverse
  have heq : g =ᶠ[𝓝 q] hs.localInverse f e (g q) := by
    filter_upwards [hright,hleft] with y hy hl
    rw [hy] at hl
    exact hl.symm
  have hlocal := hf.to_localInverse hfd (by simp)
  rw [hvalue] at hlocal
  exact hlocal.congr_of_eventuallyEq heq

/-- On ONE fixed native input ball all actual derivatives are genuine
continuous linear equivalences, by openness of the equivalence locus and
the already proved uniform closeness to the actual limiting derivative. -/
theorem polygonDoublingNativeResidualChart_fixed_ball_derivative_equiv (gamma b : ℕ)
    [NeZero gamma] [NeZero b] :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ v : DoublingInputVariations gamma b, ‖v‖ ≤ R →
        ContDiffAt ℝ ∞ (polygonDoublingNativeResidualChart gamma b d) v ∧
        ∃ e : DoublingInputVariations gamma b ≃L[ℝ] IndependentDoublingResiduals gamma b,
          HasFDerivAt (polygonDoublingNativeResidualChart gamma b d) e.toContinuousLinearMap v := by
  let S := Set.range (fun e : DoublingInputVariations gamma b ≃L[ℝ] IndependentDoublingResiduals gamma b =>
    e.toContinuousLinearMap)
  have hS : IsOpen S := ContinuousLinearEquiv.isOpen
  have hL : sourceLimitingDerivative gamma b ∈ S :=
    ⟨sourceLimitingDerivativeEquiv gamma b,sourceLimitingDerivativeEquiv_toContinuousLinearMap gamma b⟩
  obtain ⟨epsilon,hepsilon,hball⟩ := (Metric.mem_nhds_iff (α := DoublingInputVariations gamma b →L[ℝ] IndependentDoublingResiduals gamma b)).mp (hS.mem_nhds hL)
  obtain ⟨R,hR,happrox⟩ := polygonDoublingNativeResidualChart_fixed_derivative_approximation gamma b
    (epsilon/2) (half_pos hepsilon)
  refine ⟨R,hR,?_⟩
  filter_upwards [happrox] with d hd
  intro v hv
  have hs := hd v hv
  have hmem : fderiv ℝ (polygonDoublingNativeResidualChart gamma b d) v ∈ S := by
    apply hball
    change dist (fderiv ℝ (polygonDoublingNativeResidualChart gamma b d) v) (sourceLimitingDerivative gamma b) < epsilon
    have hdist : dist (fderiv ℝ (polygonDoublingNativeResidualChart gamma b d) v) (sourceLimitingDerivative gamma b) =
        ‖fderiv ℝ (polygonDoublingNativeResidualChart gamma b d) v-sourceLimitingDerivative gamma b‖ := by
      exact dist_eq_norm (fderiv ℝ (polygonDoublingNativeResidualChart gamma b d) v) (sourceLimitingDerivative gamma b)
    rw [hdist]
    linarith [hs.2]
  obtain ⟨e,he⟩ := hmem
  refine ⟨hs.1,e,?_⟩
  change e.toContinuousLinearMap = fderiv ℝ (polygonDoublingNativeResidualChart gamma b d) v at he
  have hh := hs.1.differentiableAt (by simp) |>.hasFDerivAt
  exact he.symm ▸ hh

/-- The coherently selected ORIGINAL native inverse branch is jointly
C-infinity on one fixed target ball, with actual native admissible values
and the SAME uniform inverse Lipschitz bound. No smooth-selection hypothesis
is used; local smoothness is proved from the native IFT and uniqueness. -/
theorem polygonDoublingNativeInverse_uniform_smooth_family (gamma b : ℕ) [NeZero gamma] [NeZero b] :
    ∃ r delta B C : ℝ, 0 < r ∧ 0 < delta ∧ 0 < B ∧ 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      (∀ q : IndependentDoublingResiduals gamma b, ‖q‖ < delta →
        ContDiffAt ℝ ∞ (polygonDoublingNativeInverse gamma b r d) q ∧
        ‖polygonDoublingNativeInverse gamma b r d q‖ ≤ B*‖q‖+C*(d*Real.log (1/d)) ∧
        ∃ z : AdmissibleCriticalDoublingCoordinates gamma b d,
          z.1 = polygonDoublingInputChart gamma b (polygonDoublingNativeInverse gamma b r d q) ∧
          criticalDoublingResidualMap d z = q) ∧
      (∀ q : IndependentDoublingResiduals gamma b, ‖q‖ < delta →
        ∀ q' : IndependentDoublingResiduals gamma b, ‖q'‖ < delta →
          ‖polygonDoublingNativeInverse gamma b r d q-polygonDoublingNativeInverse gamma b r d q'‖ ≤ B*‖q-q'‖) := by
  obtain ⟨r,delta0,B,hr,hdelta0,hB,hfamily⟩ := polygonDoublingNativeInverse_uniform_family gamma b
  obtain ⟨R,hR,hderiv⟩ := polygonDoublingNativeResidualChart_fixed_ball_derivative_equiv gamma b
  obtain ⟨C,hC,hzero⟩ := polygonDoublingNativeResidualChart_zero_source_rate gamma b
  let delta := min (delta0/2) (R/(4*B))
  have hdelta : 0 < delta := lt_min (by positivity) (by positivity)
  have hdelta_le : delta ≤ delta0 := (min_le_left _ _).trans (by linarith)
  have hsmall : ∀ᶠ d : ℝ in 𝓝[>] 0, C*(d*Real.log (1/d)) < min delta0 (R/(4*B)) := by
    have ht : Tendsto (fun d : ℝ => C*(d*Real.log (1/d))) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using realizationCriticalErrorScale_tendsto_zero.const_mul C
    exact ht.eventually_lt_const (lt_min hdelta0 (by positivity))
  refine ⟨r,delta,B,B*C,hr,hdelta,hB,mul_pos hB hC,?_⟩
  filter_upwards [hfamily,hderiv,hzero,hsmall] with d hd hde hz0 hsmall0
  let g := polygonDoublingNativeInverse gamma b r d
  let f := polygonDoublingNativeResidualChart gamma b d
  have hright (q : IndependentDoublingResiduals gamma b) (hq : ‖q‖ ≤ delta0) : f (g q) = q := by
    obtain ⟨z,hz,he⟩ := (hd.1 q hq).2.1
    exact (polygonDoublingNativeResidualChart_eq_native _ z hz).trans he
  have hq0 : ‖(0 : IndependentDoublingResiduals gamma b)‖ ≤ delta0 := by simpa only [norm_zero] using hdelta0.le
  have hbase : ‖f 0‖ ≤ delta0 := (hz0.trans_lt (hsmall0.trans_le (min_le_left _ _))).le
  have hbaseval : g (f 0) = 0 := by
    exact ((hd.1 (f 0) hbase).2.2 0 (Metric.mem_closedBall_self hr.le) rfl).symm
  have hg0 := hd.2 0 hq0 (f 0) hbase
  change ‖g 0-g (f 0)‖ ≤ B*‖0-f 0‖ at hg0
  rw [hbaseval,sub_zero,zero_sub,norm_neg] at hg0
  have hquant (q : IndependentDoublingResiduals gamma b) (hq : ‖q‖ < delta) :
      ‖g q‖ ≤ B*‖q‖+(B*C)*(d*Real.log (1/d)) := by
    have hqq := hd.2 q (hq.le.trans hdelta_le) 0 hq0
    change ‖g q-g 0‖ ≤ B*‖q-0‖ at hqq
    simp only [sub_zero] at hqq
    have hzero : ‖g 0‖ ≤ (B*C)*(d*Real.log (1/d)) :=
      hg0.trans ((mul_le_mul_of_nonneg_left hz0 hB.le).trans_eq (by ring))
    have hh := norm_add_le (g q-g 0) (g 0)
    rw [sub_add_cancel] at hh
    linarith
  have hsize (q : IndependentDoublingResiduals gamma b) (hq : ‖q‖ < delta) : ‖g q‖ < R := by
    have hqq := (hd.2 q (hq.le.trans hdelta_le) 0 hq0)
    change ‖g q-g 0‖ ≤ B*‖q-0‖ at hqq
    simp only [sub_zero] at hqq
    have hsum := norm_add_le (g q-g 0) (g 0)
    rw [sub_add_cancel] at hsum
    have hqsmall : ‖q‖ < R/(4*B) := hq.trans_le (min_le_right _ _)
    have hzerosmall : ‖f 0‖ < R/(4*B) := hz0.trans_lt (hsmall0.trans_le (min_le_right _ _))
    have hqmul : B*‖q‖ < R/4 := by
      have hh := (lt_div_iff₀ (by positivity : 0 < 4*B)).mp hqsmall
      nlinarith
    have hzeromul : B*‖f 0‖ < R/4 := by
      have hh := (lt_div_iff₀ (by positivity : 0 < 4*B)).mp hzerosmall
      nlinarith
    linarith
  have hlip : LipschitzOnWith ⟨B,hB.le⟩ g (Metric.closedBall 0 delta0) := by
    rw [lipschitzOnWith_iff_norm_sub_le]
    intro q hq q' hq'
    exact hd.2 q (by simpa only [Metric.mem_closedBall,dist_zero_right] using hq)
      q' (by simpa only [Metric.mem_closedBall,dist_zero_right] using hq')
  refine ⟨?_,?_⟩
  · intro q hq
    have hq0lt : ‖q‖ < delta0 := hq.trans_le hdelta_le
    have hnhds : Metric.closedBall (0 : IndependentDoublingResiduals gamma b) delta0 ∈ 𝓝 q :=
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (by simpa only [Metric.mem_ball,dist_zero_right] using hq0lt))
        Metric.ball_subset_closedBall
    have hg : ContinuousAt g q := hlip.continuousOn.continuousAt hnhds
    have hlocal : ∀ᶠ y in 𝓝 q, f (g y) = y := by
      filter_upwards [hnhds] with y hy
      exact hright y (by simpa only [Metric.mem_closedBall,dist_zero_right] using hy)
    obtain ⟨hf,e,he⟩ := hde (g q) (hsize q hq).le
    refine ⟨contDiffAt_continuous_rightInverse_of_equiv q e hf he hg hlocal,hquant q hq,(hd.1 q (hq.le.trans hdelta_le)).2.1⟩
  · intro q hq q' hq'
    exact hd.2 q (hq.le.trans hdelta_le) q' (hq'.le.trans hdelta_le)


end SteklovLean.Realization.Finite


