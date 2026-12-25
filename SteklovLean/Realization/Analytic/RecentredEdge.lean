module

public import SteklovLean.Realization.Analytic.EdgeHeight
public import SteklovLean.Realization.Analytic.StackingSheetNear

@[expose] public section

/-! **prop:operator, the edge in the recentred frames.** `recentred_edge_map`: the chart of the recentred frame, as a function of the coordinates of the tube of the mark, has the properties
used for the edge condition: it is close to the identity, preserves the edge and carries its conormal direction to a multiple of itself. -/
noncomputable section
open Set Metric Filter Topology Function
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale
namespace Steklov.Realization.Analytic.Collar
open Jets
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false

local notation "Par" => ℝ × ℝ
local notation "V" => ℂ × ℝ

/-- The sign of the coordinate normal to the edge under the inverse transition. -/
theorem back_side {q : Par} {y : V} (hy : (q, y) ∈ backOpen) (h : 0 ≤ y.1.re) : 0 ≤ (recentreBack q y).1.re := by
  obtain ⟨hd, hs⟩ := hy
  change 0 < sphereChartDenom (chartVec y) at hd
  let X := chartVec y
  let Z := articleHalfRecenteringQTranspose q.1 q.2 (sphereChart X)
  have X0 : X.ofLp 0 = y.1.re := (chartVec_coord y).1
  have nZ : ‖Z‖ ^ 2 - 1 = 2 * y.1.re / sphereChartDenom X := by
    rw [show ‖Z‖ = ‖sphereChart X‖ from (articleHalfRecenteringQTransposeLinearIsometryEquiv q.1 q.2).norm_map _, sphereChart_norm_sq_sub_one X hd.ne', X0]
  have e : (recentreBack q y).1.re = 2 / ‖Z + sphereChartXAxis‖ ^ 2 * (2 * y.1.re / sphereChartDenom X) := by
    rw [← nZ]; exact sphereChartInverse_axis_coord Z
  rw [e]; positivity

/-- **The inverse transition near the origin, uniformly.** -/
theorem back_uniform : ∃ s D : ℝ, 0 < s ∧ 0 ≤ D ∧ ∀ (q : Par) (y : V), ‖q‖ < s → ‖y‖ < s → (q, y) ∈ backOpen ∧ DifferentiableAt ℝ (recentreBack q) y ∧
    ‖fderiv ℝ (recentreBack q) y - ContinuousLinearMap.id ℝ V‖ ≤ 1 / 32 ∧ ‖recentreBack q y - y‖ ≤ D * ‖q‖ ∧
    (y.1.re = 0 → ∃ k : ℝ, fderiv ℝ (recentreBack q) y (1, 0) = k • ((1, 0) : V)) := by
  obtain ⟨oO, sO, zO⟩ := back_joint
  obtain ⟨r₀, δ₀, D, hr₀, hδ₀, hD, near, -⟩ := recentre_uniform one_pos
  obtain ⟨s₁, -, hs₁, -, -, mem, -⟩ := back_graph hr₀ le_rfl
  let F : Par × V → V := fun z => recentreBack z.1 z.2
  let I : V →L[ℝ] Par × V := ContinuousLinearMap.inr ℝ Par V
  have cF : ContinuousAt (fun z => (fderiv ℝ F z).comp I) ((0 : Par), (0 : V)) :=
    (((sO.contDiffAt (oO.mem_nhds zO)).fderiv_right (m := ∞) (by simp)).continuousAt.clm_comp continuousAt_const)
  have dF (q : Par) (y : V) (h : (q, y) ∈ backOpen) : HasFDerivAt (recentreBack q) ((fderiv ℝ F (q, y)).comp I) y := by
    have h1 : HasFDerivAt F (fderiv ℝ F (q, y)) (q, y) := ((sO.contDiffAt (oO.mem_nhds h)).differentiableAt (by simp)).hasFDerivAt
    exact HasFDerivAt.comp y (g := F) (f := fun y => (q, y)) h1 (hasFDerivAt_prodMk_right q y)
  have F0 : (fderiv ℝ F ((0 : Par), (0 : V))).comp I = ContinuousLinearMap.id ℝ V := by
    have h1 := dF 0 0 zO
    have op : IsOpen {y : V | 0 < sphereChartDenom (chartVec y)} := isOpen_lt continuous_const (sphereChartDenom_contDiff.continuous.comp chartVec.continuous)
    have ev : recentreBack 0 =ᶠ[𝓝 (0 : V)] fun y => y := by
      filter_upwards [op.mem_nhds zO.1] with y hy using back_id hy
    exact h1.unique ((hasFDerivAt_id (0 : V)).congr_of_eventuallyEq ev)
  obtain ⟨s₂, hs₂, close⟩ := Metric.eventually_nhds_iff_ball.mp (cF.eventually (Metric.ball_mem_nhds _ (show (0 : ℝ) < 1 / 32 by norm_num)))
  refine ⟨min (min s₁ s₂) δ₀, D, by positivity, hD, fun q y hq hy => ?_⟩
  simp only [lt_min_iff] at hq hy
  obtain ⟨m1, m2⟩ := mem q y hq.1.1 hy.1.1
  have d := dF q y m1
  obtain ⟨b1, b2⟩ := recentre_back m1
  refine ⟨m1, d.differentiableAt, ?_, ?_, fun y0 => ?_⟩
  · rw [d.fderiv]
    have := close (q, y) (mem_ball_zero_iff.mpr (max_lt hq.1.2 hy.1.2))
    change dist _ ((fderiv ℝ F ((0 : Par), (0 : V))).comp I) < _ at this
    rw [F0, dist_eq_norm] at this
    exact this.le
  · have := (near q hq.2.le _ m2).2.2
    rwa [b2, norm_sub_rev] at this
  · obtain ⟨k, hk⟩ := (recentre_edge b1).2.2 (back_edge m1 y0)
    have oR := recentre_joint.1
    have dR : HasFDerivAt (recentre q) (fderiv ℝ (recentre q) (recentreBack q y)) (recentreBack q y) := by
      have h1 := (recentre_joint.2.1.contDiffAt (oR.mem_nhds b1)).differentiableAt (by simp)
      exact (DifferentiableAt.comp (recentreBack q y) (g := fun z : Par × V => recentre z.1 z.2) (f := fun y => (q, y)) h1 (hasFDerivAt_prodMk_right q _).differentiableAt).hasFDerivAt
    have dB : HasFDerivAt (recentreBack q) (fderiv ℝ (recentreBack q) y) (recentre q (recentreBack q y)) := by rw [b2]; exact d.differentiableAt.hasFDerivAt
    have dc := HasFDerivAt.comp (recentreBack q y) (g := recentreBack q) (f := recentre q) dB dR
    have ev : (recentreBack q ∘ recentre q) =ᶠ[𝓝 (recentreBack q y)] fun z => z := by
      have := (Continuous.prodMk_right q : Continuous fun z : V => (q, z)).continuousAt.eventually_mem (oR.mem_nhds b1)
      filter_upwards [this] with z hz using back_recentre hz
    have e := dc.unique ((hasFDerivAt_id _).congr_of_eventuallyEq ev)
    have e1 := DFunLike.congr_fun e ((1, 0) : V)
    rw [ContinuousLinearMap.comp_apply, hk, map_smul] at e1
    change k • _ = ((1, 0) : V) at e1
    have k0 : k ≠ 0 := by
      rintro rfl
      rw [zero_smul] at e1
      have := congrArg (fun z : V => z.1.re) e1
      simp at this
    exact ⟨k⁻¹, by conv_rhs => rw [← e1, smul_smul, inv_mul_cancel₀ k0, one_smul]⟩

/-- **The recentred chart in the coordinates of the tube.** -/
theorem recentred_edge_map {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hK1 : ∀ p ∈ K, 0 < p.1 ∧ p.1 < 1) : ∃ r D : ℝ, 0 < r ∧ 0 ≤ D ∧ ∀ p ∈ K, ∀ q : Par, ‖q‖ < r →
    EdgeMap (fun y => recentreBack q (halfTube p.1 p.2 y)) r ∧ ∀ y ∈ tube true r, ‖recentreBack q (halfTube p.1 p.2 y) - y‖ ≤ D * (‖y‖ ^ 2 + ‖q‖) := by
  obtain ⟨r', M, hr', hM, bT⟩ := tube_bounds_half hK hK1
  obtain ⟨r₅, hr₅, conormal⟩ := half_tube_conormal hK hK1
  obtain ⟨s, D, hs, hD, back⟩ := back_uniform
  have M2 := hM 2
  let r := min (min r' r₅) (min (s / 3) (1 / (32 * (M 2 + 1))))
  have hr : 0 < r := by positivity
  have r1 : r ≤ s / 3 := (min_le_right _ _).trans (min_le_left _ _)
  have r2 : M 2 * r ≤ 1 / 32 := by
    have h : r ≤ 1 / (32 * (M 2 + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  refine ⟨r, M 2 + D, hr, by positivity, fun p hp q hq => ?_⟩
  have hT : TubeBounds true (halfTube p.1 p.2) r M := (bT p hp).mono hr ((min_le_left _ _).trans (min_le_left _ _))
  have con := conormal p hp r ((min_le_left _ _).trans (min_le_right _ _))
  have mT := tube_side hT le_rfl (by linarith) M2
  let T := halfTube p.1 p.2
  have hqs : ‖q‖ < s := by linarith
  have nT (y) (hy : y ∈ tube true r) : ‖T y‖ < s := by
    have h1 := tube_second hT hr M2 hy
    have h2 := mem_ball_zero_iff.mp hy.2
    have h3 : M 2 * ‖y‖ ^ 2 ≤ ‖y‖ := by
      rw [pow_two, ← mul_assoc]
      exact mul_le_of_le_one_left (norm_nonneg _) ((mul_le_mul_of_nonneg_left h2.le M2).trans (by linarith))
    have h4 := norm_le_insert' (T y) y
    linarith
  have chain (y) (hy : y ∈ tube true r) : HasFDerivWithinAt (fun y => recentreBack q (T y)) ((fderiv ℝ (recentreBack q) (T y)).comp (fderivWithin ℝ T (tube true r) y)) (tube true r) y :=
    HasFDerivAt.comp_hasFDerivWithinAt y (g := recentreBack q) (f := T) (back q _ hqs (nT y hy)).2.1.hasFDerivAt (hT.smooth.differentiableOn (by simp) y hy).hasFDerivWithinAt
  have eD (y) (hy : y ∈ tube true r) := (chain y hy).fderivWithin (tube_unique true r y hy)
  refine ⟨⟨fun y hy => (chain y hy).differentiableWithinAt, fun y hy => ?_, fun y hy y0 => ?_, fun y hy y0 => ?_, fun y hy y0 => ?_, fun y hy => ?_⟩, fun y hy => ?_⟩
  · rw [eD y hy]
    let P := fderiv ℝ (recentreBack q) (T y)
    let Q := fderivWithin ℝ T (tube true r) y
    let I := ContinuousLinearMap.id ℝ V
    have h1 : ‖P - I‖ ≤ 1 / 32 := (back q _ hqs (nT y hy)).2.2.1
    have h2 : ‖Q - I‖ ≤ 1 / 32 := (tube_deriv hT hr hy).trans ((mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hy.2).le M2).trans r2)
    have e : P.comp Q - I = (P - I).comp (Q - I) + (P - I) + (Q - I) := by
      refine ContinuousLinearMap.ext fun v => ?_
      simp [I]
    change ‖P.comp Q - I‖ ≤ _
    rw [e]
    have h3 := ((P - I).opNorm_comp_le (Q - I)).trans (mul_le_mul h1 h2 (norm_nonneg _) (by norm_num))
    have h4 := norm_add₃_le (a := (P - I).comp (Q - I)) (b := P - I) (c := Q - I)
    linarith
  · exact back_edge (back q _ hqs (nT y hy)).1 (hT.edge rfl y hy y0)
  · obtain ⟨b1, b2⟩ := recentre_back (back q _ hqs (nT y hy)).1
    have := (recentre_edge b1).2.1 y0
    rw [b2] at this
    exact tube_edge_back hT hr M2 (by linarith) hy this
  · rw [eD y hy]
    obtain ⟨k, hk⟩ := con y hy y0
    obtain ⟨l, hl⟩ := (back q _ hqs (nT y hy)).2.2.2.2 (hT.edge rfl y hy y0)
    exact ⟨k * l, by rw [ContinuousLinearMap.comp_apply, hk, map_smul, hl, smul_smul]⟩
  · exact back_side (back q _ hqs (nT y hy)).1 (mT hy)
  · have h1 := tube_second hT hr M2 hy
    have h2 := (back q _ hqs (nT y hy)).2.2.2.1
    have h3 := norm_sub_le_norm_sub_add_norm_sub (recentreBack q (T y)) (T y) y
    have h4 : 0 ≤ M 2 * ‖q‖ := by positivity
    have h5 : 0 ≤ D * ‖y‖ ^ 2 := by positivity
    change ‖recentreBack q (T y) - y‖ ≤ _
    change ‖T y - y‖ ≤ _ at h1
    linarith


end Steklov.Realization.Analytic.Collar
