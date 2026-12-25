module

public import SteklovLean.Realization.Analytic.RecentredCut
public import SteklovLean.Realization.Analytic.RingHeight

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! **prop:operator, the outer sheets in recentred frames.** `recentreBack` is the transition from the chart of the base to a recentred chart, the inverse of `recentre`.
`recentred_outer_height`: a sheet of height `f` over the base, `|f| ≤ κ`, is near a cut a graph over the tangent plane of a frame recentred by `q`, `|q| ≤ ν`, and differs
from the graph of the base by at most `C (κ + ν)` with three derivatives, up to the edge. -/
noncomputable section
open Set Metric Filter Topology Function
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph
namespace Steklov.Realization.Analytic.Collar
open Jets
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false

local notation "V" => ℂ × ℝ
local notation "Par" => ℝ × ℝ
local notation "E₃" => ExteriorAmbient

/-- The transition from the chart of the base to the recentred chart. -/
def recentreBack (q : Par) (y : V) : V := chartSplit (sphereChartInverse (articleHalfRecenteringQTranspose q.1 q.2 (sphereChart (chartVec y))))

/-- The regular set of the inverse transition. -/
def backOpen : Set (Par × V) := {z | 0 < sphereChartDenom (chartVec z.2) ∧ articleHalfRecenteringQTranspose z.1.1 z.1.2 (sphereChart (chartVec z.2)) + sphereChartXAxis ≠ 0}

theorem back_joint : IsOpen backOpen ∧ ContDiffOn ℝ ∞ (fun z : Par × V => recentreBack z.1 z.2) backOpen ∧ ((0 : Par), (0 : V)) ∈ backOpen := by
  let O₁ : Set (Par × V) := {z | 0 < sphereChartDenom (chartVec z.2)}
  have o₁ : IsOpen O₁ := isOpen_lt continuous_const (sphereChartDenom_contDiff.continuous.comp (chartVec.continuous.comp continuous_snd))
  let Y : Par × V → E₃ := fun z => articleHalfRecenteringQTranspose z.1.1 z.1.2 (sphereChart (chartVec z.2))
  have sY : ContDiffOn ℝ ∞ Y O₁ := fun z hz => by
    have hc : ContDiffAt ℝ ∞ sphereChart (chartVec z.2) := (sphereChart_contDiffAt_of_denom_ne _ (ne_of_gt hz)).of_le (by simp)
    have hW : ContDiffAt ℝ ∞ (fun z : Par × V => sphereChart (chartVec z.2)) z :=
      ContDiffAt.comp (g := sphereChart) (f := fun z : Par × V => chartVec z.2) z hc (chartVec.contDiff.contDiffAt.comp z contDiffAt_snd)
    exact (SteklovLean.Realization.Finite.BridgeScale.recentering_contDiffAt (g := fun z : Par × V => z.1) (x := z) contDiffAt_fst hW).contDiffWithinAt
  have eO : backOpen = O₁ ∩ Y ⁻¹' {X | X + sphereChartXAxis ≠ 0} := rfl
  refine ⟨?_, fun z hz => ?_, ?_, ?_⟩
  · rw [eO]
    exact sY.continuousOn.isOpen_inter_preimage o₁ (isOpen_ne_fun (continuous_id.add continuous_const) continuous_const)
  · have h1 : ContDiffAt ℝ ∞ sphereChartInverse (Y z) := (sphereChartInverse_contDiffAt_of_not_southPole _ hz.2).of_le (by simp)
    exact (chartSplit.contDiff.contDiffAt.comp z (h1.comp z (sY.contDiffAt (o₁.mem_nhds hz.1)))).contDiffWithinAt
  · change 0 < sphereChartDenom (chartVec 0); rw [map_zero]; simp [sphereChartDenom]
  · change articleHalfRecenteringQTranspose 0 0 (sphereChart (chartVec 0)) + sphereChartXAxis ≠ 0
    rw [articleHalfRecenteringQTranspose_zero_parameters, map_zero, sphereChart_zero]; exact axis_double

theorem back_id {y : V} (hy : 0 < sphereChartDenom (chartVec y)) : recentreBack 0 y = y := by
  change chartSplit (sphereChartInverse (articleHalfRecenteringQTranspose 0 0 (sphereChart (chartVec y)))) = y
  rw [articleHalfRecenteringQTranspose_zero_parameters, sphereChartInverse_leftInverse_of_denom_pos _ hy, chartSplit_vec]

theorem back_edge {q : Par} {y : V} (hy : (q, y) ∈ backOpen) (h : y.1.re = 0) : (recentreBack q y).1.re = 0 := by
  obtain ⟨hd, hs⟩ := hy
  change 0 < sphereChartDenom (chartVec y) at hd
  let X := chartVec y
  let Z := articleHalfRecenteringQTranspose q.1 q.2 (sphereChart X)
  have X0 : X.ofLp 0 = y.1.re := (chartVec_coord y).1
  have nZ : ‖Z‖ ^ 2 - 1 = 2 * y.1.re / sphereChartDenom X := by
    rw [show ‖Z‖ = ‖sphereChart X‖ from (articleHalfRecenteringQTransposeLinearIsometryEquiv q.1 q.2).norm_map _, sphereChart_norm_sq_sub_one X hd.ne', X0]
  have e : (recentreBack q y).1.re = 2 / ‖Z + sphereChartXAxis‖ ^ 2 * (2 * y.1.re / sphereChartDenom X) := by
    rw [← nZ]; exact sphereChartInverse_axis_coord Z
  rw [e, h]; simp

/-- `recentreBack` is a right inverse of `recentre`. -/
theorem recentre_back {q : Par} {y : V} (hy : (q, y) ∈ backOpen) : (q, recentreBack q y) ∈ recentreOpen ∧ recentre q (recentreBack q y) = y := by
  obtain ⟨hd, hs⟩ := hy
  change 0 < sphereChartDenom (chartVec y) at hd
  let L := articleHalfRecenteringQTransposeLinearIsometryEquiv q.1 q.2
  let X := sphereChart (chartVec y)
  let Z := L X
  change Z + sphereChartXAxis ≠ 0 at hs
  have e1 : chartVec (recentreBack q y) = sphereChartInverse Z := by
    obtain ⟨h0, h1, h2⟩ := chartVec_coord (recentreBack q y)
    ext i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have e2 : recentreFrame q (sphereChart (chartVec (recentreBack q y))) = X := by
    rw [e1, sphereChart_rightInverse Z hs]; exact L.symm_apply_apply X
  have e3 : sphereChartInverse X = chartVec y := sphereChartInverse_leftInverse_of_denom_pos _ hd
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · change 0 < sphereChartDenom (chartVec (recentreBack q y))
    have := norm_pos_iff.mpr hs
    rw [e1, sphereChartDenom_sphereChartInverse Z hs]; positivity
  · change recentreFrame q (sphereChart (chartVec (recentreBack q y))) + sphereChartXAxis ≠ 0
    rw [e2]
    intro h
    have h1 : sphereChartInverse X = 0 := by simp [sphereChartInverse, h]
    have h2 : X = sphereChartXAxis := by simp only [X]; rw [← e3, h1, sphereChart_zero]
    rw [h2] at h
    exact axis_double h
  · rw [recentre, e2, e3, chartSplit_vec]

/-- The inverse transition along a map with bounded derivatives differs from the identity by the size of the parameter. -/
theorem back_graph {r₁ B : ℝ} (hr₁ : 0 < r₁) (hB : 1 ≤ B) : ∃ s C : ℝ, 0 < s ∧ s ≤ 1 ∧ 0 ≤ C ∧ (∀ (q : Par) (y : V), ‖q‖ < s → ‖y‖ < s → (q, y) ∈ backOpen ∧ recentreBack q y ∈ ball (0 : V) r₁) ∧
    ∀ (q : Par) (ν : ℝ) (y : ℂ → V) (w : ℂ), ‖q‖ ≤ ν → 0 < ν → ν < s → ‖y w‖ < s → ContDiffAt ℝ 3 y w → (∀ j, 1 ≤ j → j ≤ 3 → ‖iteratedFDeriv ℝ j y w‖ ≤ B) →
      ContDiffAt ℝ 3 (fun w => recentreBack q (y w) - y w) w ∧ ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (fun w => recentreBack q (y w) - y w) w‖ ≤ C * ν := by
  obtain ⟨oO, sO, zO⟩ := back_joint
  let F : Par × V → V := fun z => recentreBack z.1 z.2
  have F0 : F (0, 0) = 0 := back_id (by rw [map_zero]; simp [sphereChartDenom])
  have oO' : IsOpen (backOpen ∩ F ⁻¹' ball 0 r₁) := sO.continuousOn.isOpen_inter_preimage oO isOpen_ball
  obtain ⟨t, ht, sub⟩ := Metric.isOpen_iff.mp oO' (0, 0) ⟨zO, by change F (0, 0) ∈ ball (0 : V) r₁; rw [F0]; exact mem_ball_self hr₁⟩
  let s := min (t / 2) 1
  have hs : 0 < s := by positivity
  have st : s < t := (min_le_left _ _).trans_lt (by linarith)
  have mem (z : Par × V) (hz : z ∈ closedBall (0 : Par × V) s) : z ∈ backOpen ∩ F ⁻¹' ball 0 r₁ := sub (closedBall_subset_ball st hz)
  obtain ⟨D, hD, jets⟩ := compact_jets (isCompact_closedBall (0 : Par × V) s) (fun z hz => sO.contDiffAt (oO.mem_nhds (mem z hz).1)) 4
  obtain ⟨C, hC, diff⟩ := jet_difference (X := ℂ) (Y := Par × V) (H := V) (zero_le_one.trans hD) hB
  have pair (q : Par) (y : V) (hq : ‖q‖ < s) (hy : ‖y‖ < s) : (q, y) ∈ ball (0 : Par × V) s := mem_ball_zero_iff.mpr (max_lt hq hy)
  refine ⟨s, C, hs, min_le_right _ _, hC, fun q y hq hy => mem _ (ball_subset_closedBall (pair q y hq hy)), fun q ν y w hq hν hνs hy cy bj => ?_⟩
  have z0 : ‖(0 : Par)‖ < s := by rw [norm_zero]; exact hs
  obtain ⟨d1, d2⟩ := diff (ball 0 s) F (fun w => ((0 : Par), y w)) (fun _ => (q, (0 : V))) w ν isOpen_ball (convex_ball _ _) (ball_subset_ball (min_le_right _ _))
    (fun z hz => ((sO.contDiffAt (oO.mem_nhds (mem z (ball_subset_closedBall hz)).1)).of_le (WithTop.coe_le_coe.mpr (le_top : ((4 : ℕ) : ℕ∞) ≤ ⊤))).contDiffWithinAt)
    (fun j hj z hz => jets j hj z (ball_subset_closedBall hz)) hν (hνs.le.trans (min_le_right _ _)) (pair _ _ z0 hy) (by
      rw [Prod.mk_add_mk, zero_add, add_zero]; exact pair _ _ (hq.trans_lt hνs) hy) (contDiffAt_const.prodMk cy) contDiffAt_const
    (jets_prod contDiffAt_const cy (fun j h1 _ => by
      have : iteratedFDeriv ℝ j (fun _ : ℂ => (0 : Par)) w = 0 := by simp
      rw [this, norm_zero]; exact zero_le_one.trans hB) bj) (fun j _ => by
      rcases Nat.eq_zero_or_pos j with rfl | h
      · rw [norm_iteratedFDeriv_zero]
        exact max_le hq (by rw [norm_zero]; exact hν.le)
      · rw [iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, norm_zero]; exact hν.le)
  have ev : (fun w => recentreBack q (y w) - y w) =ᶠ[𝓝 w] fun w => F ((0, y w) + (q, 0)) - F (0, y w) := by
    filter_upwards [cy.continuousAt.norm.eventually_lt continuousAt_const hy] with x hx
    have h := (mem _ (ball_subset_closedBall (pair 0 (y x) z0 hx))).1.1
    simp only [F, Prod.mk_add_mk, zero_add, add_zero]
    rw [back_id h]
  exact ⟨d1.congr_of_eventuallyEq ev, fun j hj => by rw [(ev.iteratedFDeriv ℝ j).eq_of_nhds]; exact d2 j hj⟩

end Steklov.Realization.Analytic.Collar
