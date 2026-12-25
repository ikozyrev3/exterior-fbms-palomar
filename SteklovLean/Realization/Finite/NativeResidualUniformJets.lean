module

public import SteklovLean.Realization.Finite.NativeResidualChart

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology BigOperators ContDiff NNReal
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- EVERY original native M_d operator jet is uniformly bounded independently
of d on ONE fixed closed input ball, selected BEFORE all derivative orders.
Actual admissible carriers and genuine native smoothness hold on that ball. -/
theorem polygonDoublingNativeResidualChart_fixed_ball_uniform_jets (gamma b : ℕ)
    [NeZero gamma] [NeZero b] :
    ∃ r : ℝ, 0 < r ∧
      (∀ᶠ d : ℝ in 𝓝[>] 0, ∀ v : DoublingInputVariations gamma b, ‖v‖ ≤ r →
        (∃ z : AdmissibleCriticalDoublingCoordinates gamma b d,
          z.1 = polygonDoublingInputChart gamma b v ∧
          polygonDoublingNativeResidualChart gamma b d v = criticalDoublingResidualMap d z) ∧
        ContDiffAt ℝ ∞ (polygonDoublingNativeResidualChart gamma b d) v) ∧
      ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
        ∀ v : DoublingInputVariations gamma b, ‖v‖ ≤ r →
          ‖iteratedFDeriv ℝ n (polygonDoublingNativeResidualChart gamma b d) v‖ ≤ C := by
  obtain ⟨R,hR,hcarrier,hjet⟩ := polygonDoublingNativeResidualChart_fixed_ball_jet_difference gamma b
  obtain ⟨r0,hr0,hadm⟩ := polygonDoublingInputChart_admissible_closedBall gamma b
  let r := min r0 (R/2)
  have hr : 0 < r := lt_min hr0 (by positivity)
  have hsmall (v : DoublingInputVariations gamma b) (hv : ‖v‖ ≤ r) : ‖v‖ < R := by
    have hh := hv.trans (min_le_right r0 (R/2))
    linarith
  let K := Metric.closedBall (0 : DoublingInputVariations gamma b) r
  have hK : IsCompact K := isCompact_closedBall _ _
  have hlim (v : DoublingInputVariations gamma b) (hv : v ∈ K) :
      ContDiffAt ℝ ∞ (sourceLimitingResidualMap gamma b) v := by
    apply sourceLimitingResidualMap_contDiffAt
    apply hadm
    have hvr : ‖v‖ ≤ r := by simpa only [K,Metric.mem_closedBall,dist_zero_right] using hv
    exact hvr.trans (min_le_left r0 (R/2))
  refine ⟨r,hr,hcarrier.mono (fun d hd v hv => hd v (hsmall v hv)),?_⟩
  intro n
  have hc : ContinuousOn (fun v : DoublingInputVariations gamma b =>
      ‖iteratedFDeriv ℝ n (sourceLimitingResidualMap gamma b) v‖) K := by
    intro v hv
    have hn : Continuous (fun L : ContinuousMultilinearMap ℝ
        (fun _ : Fin n => DoublingInputVariations gamma b) (IndependentDoublingResiduals gamma b) => ‖L‖) := continuous_norm (E := ContinuousMultilinearMap ℝ
        (fun _ : Fin n => DoublingInputVariations gamma b) (IndependentDoublingResiduals gamma b))
    have hj := (hlim v hv).continuousAt_iteratedFDeriv (k := n) (by simp)
    exact (hn.continuousAt.comp hj).continuousWithinAt
  obtain ⟨M,hM⟩ := hK.bddAbove_image hc
  obtain ⟨A,hA,hbound⟩ := hjet n
  have ht : Tendsto (fun d : ℝ => A*(d*Real.log (1/d))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using realizationCriticalErrorScale_tendsto_zero.const_mul A
  refine ⟨max M 0+1,by positivity,?_⟩
  filter_upwards [hbound,ht.eventually_lt_const (by norm_num : (0 : ℝ) < 1)] with d hd hs
  intro v hv
  have he := hd v (hsmall v hv)
  have hvK : v ∈ K := by simpa only [K,Metric.mem_closedBall,dist_zero_right] using hv
  have hb := hM (mem_image_of_mem _ hvK)
  have htriangle := norm_sub_norm_le
    (iteratedFDeriv ℝ n (polygonDoublingNativeResidualChart gamma b d) v)
    (iteratedFDeriv ℝ n (sourceLimitingResidualMap gamma b) v)
  linarith [le_max_left M 0]


end SteklovLean.Realization.Finite


