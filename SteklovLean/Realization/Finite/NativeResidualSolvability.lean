module

public import SteklovLean.Realization.Finite.DoublingResidualValueLimit
public import SteklovLean.Realization.Finite.LimitingDerivativeInverse
public import SteklovLean.Realization.Finite.NativeResidualChart

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology BigOperators ContDiff NNReal
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- The ACTUAL native chart's initial residual has the source rate. -/
theorem polygonDoublingNativeResidualChart_zero_source_rate (gamma b : ℕ)
    [NeZero gamma] [NeZero b] :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ‖polygonDoublingNativeResidualChart gamma b d 0‖ ≤ C*(d*Real.log (1/d)) := by
  obtain ⟨r,C,hr,hC,hbound⟩ := polygonDoublingResidual_fixed_ball_source_rate gamma b
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound] with d hd
  obtain ⟨z,hz,he⟩ := hd 0 (by simpa only [norm_zero] using hr.le)
  rw [← polygonDoublingNativeResidualChart_eq_native 0 z hz] at he
  rw [polygonDoublingInputChart_zero,regularPolygon_limiting_residual_map_zero,sub_zero] at he
  simpa only [mul_assoc] using he

/-- Quantitative Mathlib inverse-function theorem for the ACTUAL native M_d:
one d-independent source ball maps onto one d-independent target ball,
is injective, and has a d-independent inverse Lipschitz bound. Every source
point has the original native moving admissible carrier and is C-infinity. -/
theorem polygonDoublingNativeResidualChart_uniform_inverse_balls (gamma b : ℕ)
    [NeZero gamma] [NeZero b] :
    ∃ r delta B : ℝ, 0 < r ∧ 0 < delta ∧ 0 < B ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      (∀ v ∈ Metric.closedBall (0 : DoublingInputVariations gamma b) r,
        (∃ z : AdmissibleCriticalDoublingCoordinates gamma b d,
          z.1 = polygonDoublingInputChart gamma b v ∧
          polygonDoublingNativeResidualChart gamma b d v = criticalDoublingResidualMap d z) ∧
        ContDiffAt ℝ ∞ (polygonDoublingNativeResidualChart gamma b d) v) ∧
      Set.SurjOn (polygonDoublingNativeResidualChart gamma b d) (Metric.closedBall 0 r) (Metric.closedBall 0 delta) ∧
      Set.InjOn (polygonDoublingNativeResidualChart gamma b d) (Metric.closedBall 0 r) ∧
      (∀ v ∈ Metric.closedBall (0 : DoublingInputVariations gamma b) r,
        ∀ w ∈ Metric.closedBall (0 : DoublingInputVariations gamma b) r,
          ‖v-w‖ ≤ B*‖polygonDoublingNativeResidualChart gamma b d v-
            polygonDoublingNativeResidualChart gamma b d w‖) := by
  let e := sourceLimitingDerivativeEquiv gamma b
  let N : ℝ≥0 := ‖e.symm.toContinuousLinearMap‖₊
  have hNr : 0 < (N : ℝ) := e.norm_symm_pos
  have hN : 0 < N := hNr
  let c : ℝ≥0 := N⁻¹/2
  have hc : 0 < c := by dsimp [c]; positivity
  have hsmallc : c < N⁻¹ := by dsimp [c]; exact half_lt_self (inv_pos.mpr hN)
  obtain ⟨r0,hr0,happrox⟩ := polygonDoublingNativeResidualChart_approximatesLinearOn gamma b c hc
  obtain ⟨R,hR,hcarrier,hjets⟩ := polygonDoublingNativeResidualChart_fixed_ball_jet_difference gamma b
  obtain ⟨C,hC,hzero⟩ := polygonDoublingNativeResidualChart_zero_source_rate gamma b
  let r := min r0 (R/2)
  have hr : 0 < r := lt_min hr0 (by positivity)
  have hfactor : 0 < (N : ℝ)⁻¹-(c : ℝ) := by
    have hh : (c : ℝ) < (N : ℝ)⁻¹ := by exact_mod_cast hsmallc
    linarith
  let delta := ((N : ℝ)⁻¹-(c : ℝ))*r/2
  have hdelta : 0 < delta := by dsimp [delta]; positivity
  let B : ℝ := ((N⁻¹-c)⁻¹ : ℝ≥0)
  have hB : 0 < B := by
    dsimp [B]
    exact_mod_cast (inv_pos.mpr (tsub_pos_iff_lt.mpr hsmallc))
  have hsmall : ∀ᶠ d : ℝ in 𝓝[>] 0, C*(d*Real.log (1/d)) < delta := by
    have ht : Tendsto (fun d : ℝ => C*(d*Real.log (1/d))) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using realizationCriticalErrorScale_tendsto_zero.const_mul C
    exact ht.eventually_lt_const hdelta
  refine ⟨r,delta,B,hr,hdelta,hB,?_⟩
  filter_upwards [happrox,hcarrier,hzero,hsmall] with d ha hcar hz hzs
  have hsub : Metric.closedBall (0 : DoublingInputVariations gamma b) r ⊆ Metric.closedBall 0 r0 := by
    intro v hv
    exact (Metric.mem_closedBall.mp hv).trans (min_le_left r0 (R/2))
  have happ : ApproximatesLinearOn (polygonDoublingNativeResidualChart gamma b d) e.toContinuousLinearMap
      (Metric.closedBall 0 r) c := by
    simpa only [e,sourceLimitingDerivativeEquiv_toContinuousLinearMap] using ha.1.mono_set hsub
  have hsurj := happ.surjOn_closedBall_of_nonlinearRightInverse e.toNonlinearRightInverse hr.le (Set.Subset.rfl)
  have hanti := happ.antilipschitz (Or.inr hsmallc)
  refine ⟨?_,?_,happ.injOn (Or.inr hsmallc),?_⟩
  · intro v hv
    have hvn : ‖v‖ ≤ r := by simpa only [Metric.mem_closedBall,dist_zero_right] using hv
    have hvR : ‖v‖ < R := by
      have hh := hvn.trans (min_le_right r0 (R/2))
      linarith
    exact hcar v hvR
  · intro q hq
    apply hsurj
    have hqn : ‖q‖ ≤ delta := by simpa only [Metric.mem_closedBall,dist_zero_right] using hq
    have hzn : ‖polygonDoublingNativeResidualChart gamma b d 0‖ < delta := hz.trans_lt hzs
    change dist q (polygonDoublingNativeResidualChart gamma b d 0) ≤
      ((N : ℝ)⁻¹-(c : ℝ))*r
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by dsimp [delta] at hqn hzn; linarith)
  · intro v hv w hw
    have hh := hanti.le_mul_dist ⟨v,hv⟩ ⟨w,hw⟩
    simpa only [Subtype.dist_eq,dist_eq_norm,Set.domRestrict_apply,B] using hh


end SteklovLean.Realization.Finite


