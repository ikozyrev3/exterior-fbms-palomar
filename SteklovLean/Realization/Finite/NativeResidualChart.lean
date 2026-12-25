module

public import SteklovLean.Realization.Finite.LimitingResidualSmoothness
public import SteklovLean.Realization.Finite.ResidualCommonNeighborhood

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology BigOperators ContDiff NNReal
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- The ACTUAL native finite residual in the original constrained source
chart. Only strict original pole membership selects the native formula;
the outside branch is never differentiated in the geometric conclusions. -/
def polygonDoublingNativeResidualChart (gamma b : ℕ) [NeZero gamma] [NeZero b] (d : ℝ)
    (v : DoublingInputVariations gamma b) : IndependentDoublingResiduals gamma b := by
  classical
  let y := polygonDoublingInputChart gamma b v
  exact if h : ∀ i, Real.artanh (realizationCriticalParameter d) < realizationCriticalHeight d+doublingOffset y i then
    independentFiniteDoublingResiduals (doublingVarsigma y) d (criticalFiniteDoublingData d y h)
    else 0

/-- Exact identity with ORIGINAL M_d on the ACTUAL moving admissible carrier. -/
theorem polygonDoublingNativeResidualChart_eq_native {gamma b : ℕ} [NeZero gamma] [NeZero b]
    {d : ℝ} (v : DoublingInputVariations gamma b) (z : AdmissibleCriticalDoublingCoordinates gamma b d)
    (hz : z.1 = polygonDoublingInputChart gamma b v) :
    polygonDoublingNativeResidualChart gamma b d v = criticalDoublingResidualMap d z := by
  have hdom : ∀ i, Real.artanh (realizationCriticalParameter d) <
      realizationCriticalHeight d+doublingOffset (polygonDoublingInputChart gamma b v) i := by
    simpa only [hz] using z.2.2.2
  rw [polygonDoublingNativeResidualChart,dite_eq_left hdom]
  unfold criticalDoublingResidualMap
  rcases z with ⟨y,hy⟩
  dsimp only at hz ⊢
  subst y
  rfl

/-- On ONE fixed original open variation ball, the ACTUAL native residual
is C-infinity and ALL its actual iterated operator derivatives differ from
M_0 by O(d log(1/d)). Native carrier membership and all derivative existence
are conclusions. No derivative of the assigned outside branch is used. -/
theorem polygonDoublingNativeResidualChart_fixed_ball_jet_difference (gamma b : ℕ)
    [NeZero gamma] [NeZero b] :
    ∃ r : ℝ, 0 < r ∧
      (∀ᶠ d : ℝ in 𝓝[>] 0, ∀ v : DoublingInputVariations gamma b, ‖v‖ < r →
        (∃ z : AdmissibleCriticalDoublingCoordinates gamma b d,
          z.1 = polygonDoublingInputChart gamma b v ∧
          polygonDoublingNativeResidualChart gamma b d v = criticalDoublingResidualMap d z) ∧
        ContDiffAt ℝ ∞ (polygonDoublingNativeResidualChart gamma b d) v) ∧
      ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
        ∀ v : DoublingInputVariations gamma b, ‖v‖ < r →
          ‖iteratedFDeriv ℝ n (polygonDoublingNativeResidualChart gamma b d) v-
            iteratedFDeriv ℝ n (sourceLimitingResidualMap gamma b) v‖ ≤ C*(d*Real.log (1/d)) := by
  obtain ⟨r,hr,hcarrier,hjets⟩ := polygonDoublingResidual_fixed_ball_allOrders_source_rate gamma b
  let E := fun d (v : DoublingInputVariations gamma b) =>
    doublingCompleteResidualError gamma b d (polygonDoublingInputChart gamma b v)
  have hgerm : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ v : DoublingInputVariations gamma b, ‖v‖ < r →
      polygonDoublingNativeResidualChart gamma b d =ᶠ[𝓝 v]
        (fun w => sourceLimitingResidualMap gamma b w+E d w) := by
    filter_upwards [hcarrier] with d hd
    intro v hv
    have hnorm : ∀ᶠ w : DoublingInputVariations gamma b in 𝓝 v, ‖w‖ < r :=
      continuous_norm.continuousAt.eventually (Iio_mem_nhds hv)
    filter_upwards [hnorm] with w hw
    obtain ⟨⟨z,hz,he⟩,hs⟩ := hd w hw.le
    rw [polygonDoublingNativeResidualChart_eq_native w z hz]
    change criticalDoublingResidualMap d z =
      limitingDoublingResidualMap gamma b (polygonDoublingInputChart gamma b w)+
        doublingCompleteResidualError gamma b d (polygonDoublingInputChart gamma b w)
    rw [he]
    abel
  refine ⟨r,hr,?_,?_⟩
  · filter_upwards [hcarrier,hgerm] with d hd hg
    intro v hv
    obtain ⟨⟨z,hz,he⟩,hs⟩ := hd v hv.le
    have hadm : DoublingCoordinatesAdmissible (polygonDoublingInputChart gamma b v) := by
      simpa only [hz] using z.2.2.1
    refine ⟨⟨z,hz,polygonDoublingNativeResidualChart_eq_native v z hz⟩,?_⟩
    exact ((sourceLimitingResidualMap_contDiffAt gamma b v hadm).add hs).congr_of_eventuallyEq (hg v hv)
  · intro n
    obtain ⟨C,hC,hbound⟩ := hjets n
    refine ⟨C,hC,?_⟩
    filter_upwards [hbound,hcarrier,hgerm] with d hd hc hg
    intro v hv
    obtain ⟨⟨z,hz,he⟩,hs⟩ := hc v hv.le
    have hadm : DoublingCoordinatesAdmissible (polygonDoublingInputChart gamma b v) := by
      simpa only [hz] using z.2.2.1
    have hlim := sourceLimitingResidualMap_contDiffAt gamma b v hadm
    rw [((hg v hv).iteratedFDeriv ℝ n).eq_of_nhds]
    rw [fun_iteratedFDeriv_add_apply (hlim.of_le (by simp)) (hs.of_le (by simp)),add_sub_cancel_left]
    exact hd v hv.le

/-- The genuine Frechet derivatives of the ACTUAL native chart maps converge
uniformly on ONE fixed open ball. This is the operator estimate required
for the fixed limiting inverse in the source Newton/implicit-function step. -/
theorem polygonDoublingNativeResidualChart_fixed_ball_fderiv_rate (gamma b : ℕ)
    [NeZero gamma] [NeZero b] :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      (∀ᶠ d : ℝ in 𝓝[>] 0, ∀ v : DoublingInputVariations gamma b, ‖v‖ < r →
        (∃ z : AdmissibleCriticalDoublingCoordinates gamma b d,
          z.1 = polygonDoublingInputChart gamma b v ∧
          polygonDoublingNativeResidualChart gamma b d v = criticalDoublingResidualMap d z) ∧
        ContDiffAt ℝ ∞ (polygonDoublingNativeResidualChart gamma b d) v) ∧
      (∀ᶠ d : ℝ in 𝓝[>] 0, ∀ v : DoublingInputVariations gamma b, ‖v‖ < r →
        ‖fderiv ℝ (polygonDoublingNativeResidualChart gamma b d) v-
          fderiv ℝ (sourceLimitingResidualMap gamma b) v‖ ≤ C*(d*Real.log (1/d))) := by
  obtain ⟨r,hr,hcarrier,hjets⟩ := polygonDoublingNativeResidualChart_fixed_ball_jet_difference gamma b
  obtain ⟨C,hC,hbound⟩ := hjets 1
  refine ⟨r,C,hr,hC,hcarrier,?_⟩
  filter_upwards [hbound,hcarrier] with d hd hc
  intro v hv
  obtain ⟨⟨z,hz,he⟩,hs⟩ := hc v hv
  have hadm : DoublingCoordinatesAdmissible (polygonDoublingInputChart gamma b v) := by
    simpa only [hz] using z.2.2.1
  have hlim := sourceLimitingResidualMap_contDiffAt gamma b v hadm
  have hh := hd v hv
  rw [← fun_iteratedFDeriv_sub_apply (hs.of_le (by simp)) (hlim.of_le (by simp)),norm_iteratedFDeriv_one] at hh
  rwa [fderiv_fun_sub (hs.differentiableAt (by simp)) (hlim.differentiableAt (by simp))] at hh

/-- For ANY prescribed positive tolerance, the actual native derivatives
stay uniformly close to the FIXED genuine limiting derivative on one
closed input ball. The radius does not depend on d. -/
theorem polygonDoublingNativeResidualChart_fixed_derivative_approximation (gamma b : ℕ)
    [NeZero gamma] [NeZero b] (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ v : DoublingInputVariations gamma b, ‖v‖ ≤ r →
        ContDiffAt ℝ ∞ (polygonDoublingNativeResidualChart gamma b d) v ∧
        ‖fderiv ℝ (polygonDoublingNativeResidualChart gamma b d) v-
          sourceLimitingDerivative gamma b‖ ≤ epsilon := by
  obtain ⟨R,C,hR,hC,hcarrier,hbound⟩ := polygonDoublingNativeResidualChart_fixed_ball_fderiv_rate gamma b
  have hlim := sourceLimitingResidualMap_contDiffAt gamma b 0 (by
    rw [polygonDoublingInputChart_zero]
    exact regularPolygonDoublingCoordinates_admissible gamma b)
  have hcont := hlim.continuousAt_fderiv (by simp : (∞ : ℕ∞ω) ≠ 0)
  obtain ⟨eta,heta,hball⟩ := Metric.continuousAt_iff.mp hcont (epsilon/2) (half_pos hepsilon)
  let r := min (R/2) (eta/2)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hsmall : ∀ᶠ d : ℝ in 𝓝[>] 0, C*(d*Real.log (1/d)) < epsilon/2 := by
    have ht : Tendsto (fun d : ℝ => C*(d*Real.log (1/d))) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using realizationCriticalErrorScale_tendsto_zero.const_mul C
    exact ht.eventually_lt_const (by positivity)
  refine ⟨r,hr,?_⟩
  filter_upwards [hcarrier,hbound,hsmall] with d hc hd hs
  intro v hv
  have hvR : ‖v‖ < R := by
    have hh := hv.trans (min_le_left (R/2) (eta/2))
    linarith
  have hveta : dist v 0 < eta := by
    rw [dist_zero_right]
    have hh := hv.trans (min_le_right (R/2) (eta/2))
    linarith
  refine ⟨(hc v hvR).2,?_⟩
  have he : ‖fderiv ℝ (sourceLimitingResidualMap gamma b) v-sourceLimitingDerivative gamma b‖ < epsilon/2 := by
    simpa only [dist_eq_norm,sourceLimitingDerivative] using hball hveta
  have hn := norm_add_le
    (fderiv ℝ (polygonDoublingNativeResidualChart gamma b d) v-fderiv ℝ (sourceLimitingResidualMap gamma b) v)
    (fderiv ℝ (sourceLimitingResidualMap gamma b) v-sourceLimitingDerivative gamma b)
  have hn' : ‖fderiv ℝ (polygonDoublingNativeResidualChart gamma b d) v-sourceLimitingDerivative gamma b‖ ≤
      ‖fderiv ℝ (polygonDoublingNativeResidualChart gamma b d) v-fderiv ℝ (sourceLimitingResidualMap gamma b) v‖+
      ‖fderiv ℝ (sourceLimitingResidualMap gamma b) v-sourceLimitingDerivative gamma b‖ := by
    convert! hn using 1
    congr 1
    abel
  linarith [hd v hvR]

/-- Actual native residuals satisfy the quantitative linear-approximation
hypothesis of Mathlib's inverse-function theorem on ONE fixed closed ball,
with the GENUINE fixed limiting derivative and any prescribed small constant. -/
theorem polygonDoublingNativeResidualChart_approximatesLinearOn (gamma b : ℕ)
    [NeZero gamma] [NeZero b] (c : ℝ≥0) (hc : 0 < c) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ApproximatesLinearOn (polygonDoublingNativeResidualChart gamma b d)
        (sourceLimitingDerivative gamma b) (Metric.closedBall 0 r) c ∧
      (∀ v ∈ Metric.closedBall (0 : DoublingInputVariations gamma b) r,
        ContDiffAt ℝ ∞ (polygonDoublingNativeResidualChart gamma b d) v) := by
  obtain ⟨r,hr,hbound⟩ := polygonDoublingNativeResidualChart_fixed_derivative_approximation gamma b c hc
  refine ⟨r,hr,?_⟩
  filter_upwards [hbound] with d hd
  have hdata (v : DoublingInputVariations gamma b) (hv : v ∈ Metric.closedBall 0 r) :=
    hd v (by simpa only [Metric.mem_closedBall,dist_zero_right] using hv)
  let g := fun v : DoublingInputVariations gamma b => polygonDoublingNativeResidualChart gamma b d v-
    sourceLimitingDerivative gamma b v
  have hdiff : ∀ v ∈ Metric.closedBall (0 : DoublingInputVariations gamma b) r,
      DifferentiableAt ℝ g v := by
    intro v hv
    exact ((hdata v hv).1.differentiableAt (by simp)).sub (sourceLimitingDerivative gamma b).differentiableAt
  have hderiv : ∀ v ∈ Metric.closedBall (0 : DoublingInputVariations gamma b) r,
      ‖fderiv ℝ g v‖ ≤ c := by
    intro v hv
    rw [fderiv_fun_sub ((hdata v hv).1.differentiableAt (by simp))
      (sourceLimitingDerivative gamma b).differentiableAt,(sourceLimitingDerivative gamma b).fderiv]
    exact (hdata v hv).2
  refine ⟨?_,fun v hv => (hdata v hv).1⟩
  intro x hx y hy
  have hh := (convex_closedBall (0 : DoublingInputVariations gamma b) r).norm_image_sub_le_of_norm_fderiv_le
    hdiff hderiv hy hx
  have he : g x-g y = polygonDoublingNativeResidualChart gamma b d x-
      polygonDoublingNativeResidualChart gamma b d y-sourceLimitingDerivative gamma b (x-y) := by
    dsimp [g]
    rw [map_sub]
    abel
  rw [he] at hh
  exact hh

end SteklovLean.Realization.Finite


