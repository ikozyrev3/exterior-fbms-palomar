module

public import SteklovLean.Realization.Analytic.CentreHeight
public import SteklovLean.Realization.Analytic.CutHeight
public import SteklovLean.Realization.Analytic.HalfBase
public import SteklovLean.Realization.Analytic.StackingEdge

@[expose] public section

/-! **prop:operator, the graph of the base at the marks of the stacking.** `mark_base_tube`: the function `markBase W`, which describes the annulus over the tangent plane of a mark,
has bounded derivatives on a ball and describes the tube of the mark at height zero, for all marks at once. -/
noncomputable section
open Set Metric Filter Topology Function
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.AnnulusGraph
namespace Steklov.Realization.Analytic.Collar
open Jets
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false

local notation "Pl" => ℝ × ℝ

/-- The graph of the base has the properties of a middle graph. -/
theorem mark_base_jets {W : Pl → Pl} {δ : ℝ} (hW : marksInverse W δ) : ∃ r₀ K : ℝ, 0 < r₀ ∧ 0 ≤ K ∧ ∀ s ≤ r₀, MiddleJets s K (markBase W) := by
  obtain ⟨r, hr, sm⟩ := Metric.eventually_nhds_iff_ball.mp hW.near
  obtain ⟨D, hD, jets⟩ := compact_jets (isCompact_closedBall (0 : Pl) (r / 2)) (fun x hx => (sm x (closedBall_subset_ball (by linarith) hx)).2) 5
  obtain ⟨-, b0, b1⟩ := markBase_jet hW
  exact ⟨r / 2, D, by positivity, by linarith, fun s hs => ⟨fun x hx => (sm x (ball_subset_ball (by linarith) hx)).2.contDiffWithinAt,
    fun j hj x hx => jets j hj x (ball_subset_closedBall (ball_subset_ball hs hx)), b0, b1⟩⟩

/-- **The graph of the base describes the tube at height zero.** -/
theorem mark_base_tube {W : Pl → Pl} {δ : ℝ} (hW : marksInverse W δ) : ∃ r : ℝ, 0 < r ∧ ∀ (θ : ℝ) (y : ℂ), 0 ≤ y.re → ‖y‖ < r →
    (halfTube (4 / 5) θ (y, 0)).2 = pull (markBase W) (halfTube (4 / 5) θ (y, 0)).1 := by
  obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff_ball.mp (mark_open hW).self_of_nhds.2
  refine ⟨ε / 2, by positivity, fun θ y y0 hy => ?_⟩
  let w : Pl := (y.re / (4 / 5), y.im / (4 / 5))
  have nw : ‖w‖ < ε := by
    have k (t : ℝ) (ht : |t| ≤ ‖y‖) : |t / (4 / 5)| < ε := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 5), div_lt_iff₀ (by norm_num)]; linarith [norm_nonneg y]
    exact max_lt (k _ (Complex.abs_re_le_norm y)) (k _ (Complex.abs_im_le_norm y))
  have e := H w (by rw [hW.zero]; exact mem_ball_zero_iff.mpr nw)
  rw [half_base (by norm_num) (by norm_num) θ y0]
  change nativeBoundaryChartHeight (4 / 5) θ w = nativeBoundaryChartHeight (4 / 5) 0 (W (nativeBoundaryHorizontal (4 / 5) θ w))
  rw [nativeBoundaryHorizontal_rotate, e]
  simp only [nativeBoundaryChartHeight, articleAnnulusVerticalParam, articleActualAnnulusChart_rotate, zero_add]


end Steklov.Realization.Analytic.Collar
