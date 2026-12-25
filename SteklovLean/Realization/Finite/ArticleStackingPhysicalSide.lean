module

public import SteklovLean.Realization.Finite.ArticleStackingRobin
public import SteklovLean.Realization.Finite.BoundaryGeneralChartNeumann

@[expose] public section

/-! The recentered graph over the closed half-plane uses only physical field values. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder isCompact_time_truncation)
open FinitePunctureCompactness FinitePunctureHausdorff
open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureOpenCharts

open scoped ContDiff

theorem stack_base_side {θ : ℝ} {e : stackBaseChart}
    (ht : (0 : ℝ × ℝ) ∈ e.target) (h0 : e.symm 0 = (stackTime,θ))
    (hg : ∀ y ∈ e.target, articleAnnulusVerticalParam (4/5) θ (e.symm y) =
      (y,stackBaseHeight θ e y)) :
    ∀ᶠ x in 𝓝 (0 : ℝ × ℝ), stackTime ≤ (e.symm x).1 ↔ 0 ≤ x.1 := by
  have h := (articleHorizontalProjection_preserves_side_near_boundary
    (by norm_num : (0:ℝ)<4/5) (by norm_num) θ).self_of_nhds
  have lim : Tendsto e.symm (𝓝 0) (𝓝 (stackTime,θ)) := h0 ▸ (e.symm.continuousAt ht).tendsto
  filter_upwards [lim.eventually h,e.open_target.mem_nhds ht] with x hx hxt
  unfold articleHorizontalProjection at hx
  rw [hg x hxt] at hx
  exact hx

theorem stack_moved_side (b p : ℝ) (B H : ℝ × ℝ → ℝ)
    (hB : ContinuousAt B 0) (hH : ContinuousAt H 0) (hv : B 0 = 0) (hb : H 0 = b) :
    ∀ᶠ x in 𝓝 (0 : ℝ × ℝ), (0 ≤ (stackMoved b p B H x).1.1 ↔ 0 ≤ x.1) ∧
      ((stackMoved b p B H x).1.1 = 0 ↔ x.1 = 0) := by
  let P := b • EuclideanSpace.single (2 : Fin 3) (1:ℝ)
  let L := articleVerticalGraphLift (fun x => B x + H x)
  have e : L 0 = P := articleVerticalGraphLift_center_value _ _ (by
    change B 0 + H 0 = b
    rw [hv,hb,zero_add])
  have lim : Tendsto L (𝓝 0) (𝓝 P) := by
    rw [← e]
    exact articleVerticalProductCLM.continuous.continuousAt.tendsto.comp
      (continuousAt_id.prodMk_nhds (hB.add hH))
  have den : 0 < sphereChartDenom P := by simp [P,sphereChartDenom]; positivity
  filter_upwards [lim.eventually (articleHalfRecenteringMap_regular_near_markedPoint b p),
    (sphereChartDenom_contDiff.continuous.continuousAt.tendsto.comp lim).eventually_const_lt den]
    with x hx hd
  obtain ⟨pos,zero⟩ := articleHalfRecenteringMap_preserves_edge_side_on_regular_chart b p (L x) hd hx
  refine ⟨?_,zero⟩
  change 0 ≤ (articleHalfRecenteringMap b p (L x)).ofLp 0 ↔ 0 ≤ (L x).ofLp 0
  rw [le_iff_lt_or_eq,le_iff_lt_or_eq]
  exact or_congr pos (eq_comm.trans (zero.trans eq_comm))


end SteklovLean.Realization.Finite.BridgeScale
