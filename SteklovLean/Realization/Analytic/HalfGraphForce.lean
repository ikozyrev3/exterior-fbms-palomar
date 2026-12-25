module

public import SteklovLean.Realization.Analytic.GapForce
public import SteklovLean.Realization.Analytic.HalfTracking

@[expose] public section

/-! **lem:continuity: the outer graphs of the half bridges of the doubling and the force.** -/
noncomputable section
open scoped Topology ContDiff NNReal Manifold
open Set Filter Metric Function Manifold
namespace Steklov.Realization.Analytic
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.ForceBallField
open SteklovLean.Realization.Finite.InitialError SteklovLean.MazetMendesHalfCylinder
open SteklovLean.FraserSargentProperEmbedding (HalfCylinder)
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- **The points of the outer sheets at the boundary marks depend on the force through `referenceLift` only**, with six derivatives, also over points `x` beyond the half annulus. Over the half annulus `Z` is
the height `h.height` of every collar atlas. -/
theorem doubling_half_sheet_points_at (γ b : ℕ) [NeZero γ] [NeZero b] : ∀ᶠ d : ℝ in 𝓝[>] 0,
    let τ := referenceWaist γ b d
    ContinuousOn (referenceLift γ b d) (closedBall 0 (d ^ 2)) ∧
    ∀ F₀ ∈ closedBall (0 : IndependentDoublingForces γ b) (d ^ 2), ∀ (k : Fin 2) (j : ZMod b), ∀ x₀ : ℝ × ℝ,
      (x₀ ∈ BridgeScale.halfAnnulus (Real.sqrt τ) ∨ 19 / 10 * Real.sqrt τ < ‖x₀‖ ∧ ‖x₀‖ < 22 / 5 * Real.sqrt τ ∧
        ∃ z₀ : AdmissibleCriticalDoublingCoordinates γ b d, z₀.val = input γ b (branchRadius γ b) d F₀ ∧ let A₀ := ForceBallField.referenceData γ b d z₀
          let c := realizationCriticalParameter d
          ∃ q₀ ∈ collarSet A₀ (Real.sqrt τ), centreDistance (boundaryCylinderPoint c (A₀.boundaryAngle j)) q₀ ≤ 15 * Real.sqrt τ ∧
            collarCoord c (A₀.boundaryAngle j) (outerSheet c (doublingSheets τ d A₀ k) q₀) = x₀) →
      ∃ (W : LiftedData (ZMod γ) (ZMod b) × ℝ × ℝ → ℝ × ℝ) (Z : LiftedData (ZMod γ) (ZMod b) × ℝ × ℝ → ℝ),
        ContDiffAt ℝ 6 W (referenceLift γ b d F₀, x₀) ∧ ContDiffAt ℝ 6 Z (referenceLift γ b d F₀, x₀) ∧
        ∀ᶠ y : IndependentDoublingForces γ b × ℝ × ℝ in 𝓝[closedBall 0 (d ^ 2) ×ˢ univ] (F₀, x₀),
          ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d y.1 →
            let A := ForceBallField.referenceData γ b d z
            let c := realizationCriticalParameter d
            (∀ q ∈ collarSet A (Real.sqrt τ), centreDistance (boundaryCylinderPoint c (A.boundaryAngle j)) q ≤ 15 * Real.sqrt τ →
              collarCoord c (A.boundaryAngle j) (outerSheet c (doublingSheets τ d A k) q) = y.2 →
                collarLift (A.boundaryAngle j) q = W (referenceLift γ b d y.1, y.2) ∧ rimHeight c (A.boundaryAngle j) (outerSheet c (doublingSheets τ d A k) q) = Z (referenceLift γ b d y.1, y.2)) ∧
            (y.2 ∈ BridgeScale.halfAnnulus (Real.sqrt τ) → ∀ (r : ℝ) (h : collarAtlas A τ d r),
              collarLift (A.boundaryAngle j) (h.source k j y.2) = W (referenceLift γ b d y.1, y.2) ∧ h.height k j y.2 = Z (referenceLift γ b d y.1, y.2)) := by
  obtain ⟨δ, hδ, track⟩ := exists_half_outer_solution (U := ZMod γ) (V := ZMod b)
  obtain ⟨_, _, win⟩ := matched_normal_window γ b (δ := δ) (κ := 1) hδ one_pos
  obtain ⟨r₀, _, atlas⟩ := matched_collarAtlas γ b
  obtain ⟨_, _, _, e, he, hdata⟩ := Classical.choose_spec (estimates γ b)
  have half : ∀ᶠ d : ℝ in 𝓝[>] 0, d < 1 / 2 := nhdsWithin_le_nhds (gt_mem_nhds (by norm_num))
  filter_upwards [referenceLift_continuousOn γ b, half, self_mem_nhdsWithin, hdata, he.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num), high_centres one_pos, win, atlas,
    baseAway_separated (U := ZMod γ) (V := ZMod b) (half_pos (doublingSourceGamma_pos γ b))] with d cont h1 h0 hest hη high win atlas away
  have d0 : (0 : ℝ) < d := h0
  intro τ
  have hτ : 0 < τ := referenceWaist_pos (γ := γ) (b := b) d
  refine ⟨cont, fun F₀ hF₀ k j x₀ which => ?_⟩
  have good (F : IndependentDoublingForces γ b) (hF : ‖F‖ ≤ d ^ 2) (z : AdmissibleCriticalDoublingCoordinates γ b d) (hz : z.val = input γ b (branchRadius γ b) d F) :
      HalfGood (ForceBallField.referenceData γ b d z) (referenceLift γ b d F) τ d ∧ Real.sqrt τ ≤ δ := by
    obtain ⟨hv, -, -, -, -, low, small, -, sw, -, cb, sep, -, -⟩ := win F hF z hz
    refine ⟨⟨referenceLift_isLift γ b hz, fun j => ?_, sep, cb, fun k q hq => ?_⟩, small⟩
    · have o := ((doublingCoordinateDifference_abs_le (input γ b (branchRadius γ b) d F) (regularPolygonDoublingCoordinates γ b)).2.2.2.2.1 j).trans ((hest F hF).2.1.trans hη.le)
      change |doublingOffset (input γ b (branchRadius γ b) d F) j - 0| ≤ 1 / 2 at o
      rw [sub_zero] at o
      exact (high (realizationCriticalHeight d + doublingOffset (input γ b (branchRadius γ b) d F) j) (by rw [add_sub_cancel_left]; linarith)).1
    · have ht : (q.1 : ℝ) ≤ realizationCriticalHeight d + 2 := by
        rw [realizationCriticalHeight]
        linarith [hq.2, Real.log_nonneg ((one_le_div d0).mpr (show d ≤ 1 by linarith))]
      have h := sw q ht (away _ hv _ low q hq.1)
      unfold doublingSheets
      split <;> simpa only [abs_neg, one_mul] using h
  have ball (F : IndependentDoublingForces γ b) (h : F ∈ closedBall (0 : IndependentDoublingForces γ b) (d ^ 2)) : ‖F‖ ≤ d ^ 2 := mem_closedBall_zero_iff.mp h
  have s := Real.sqrt_pos.mpr hτ
  obtain ⟨n1, n2, z₀, hz₀, q₀, hq₀, dq, sol⟩ : 19 / 10 * Real.sqrt τ < ‖x₀‖ ∧ ‖x₀‖ < 22 / 5 * Real.sqrt τ ∧
      ∃ z₀ : AdmissibleCriticalDoublingCoordinates γ b d, z₀.val = input γ b (branchRadius γ b) d F₀ ∧ let A₀ := ForceBallField.referenceData γ b d z₀
        let c := realizationCriticalParameter d
        ∃ q₀ ∈ collarSet A₀ (Real.sqrt τ), centreDistance (boundaryCylinderPoint c (A₀.boundaryAngle j)) q₀ ≤ 15 * Real.sqrt τ ∧
          collarCoord c (A₀.boundaryAngle j) (outerSheet c (doublingSheets τ d A₀ k) q₀) = x₀ := by
    rcases which with hx₀ | h
    · obtain ⟨z₀, hz₀, -, a₀⟩ := atlas F₀ (ball F₀ hF₀)
      obtain ⟨m, dq, sol⟩ := collarAtlas.source_spec a₀ k j hx₀
      exact ⟨by linarith [(halfAnnulus_norm hx₀).1], by linarith [(halfAnnulus_norm hx₀).2], z₀, hz₀, _, m.1, dq, sol⟩
    · exact h
  obtain ⟨G₀, small⟩ := good F₀ (ball F₀ hF₀) z₀ hz₀
  obtain ⟨W, Z, cW, cZ, near⟩ := track d0 h1 hτ small _ _ k j G₀ x₀ n1 n2 _ hq₀ dq sol
  refine ⟨W, Z, cW, cZ, ?_⟩
  have t : Tendsto (fun y : IndependentDoublingForces γ b × ℝ × ℝ => (referenceLift γ b d y.1, y.2)) (𝓝[closedBall 0 (d ^ 2) ×ˢ univ] (F₀, x₀)) (𝓝 (referenceLift γ b d F₀, x₀)) := by
    refine Tendsto.prodMk_nhds ?_ ((continuous_snd.tendsto _).mono_left nhdsWithin_le_nhds)
    exact (cont F₀ hF₀).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨(continuous_fst.tendsto _).mono_left nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun y h => h.1⟩)
  filter_upwards [t.eventually near, self_mem_nhdsWithin] with y hy my z hz A c
  have pts := hy A (good y.1 (ball _ my.1) z hz).1
  refine ⟨pts, fun mx r h => ?_⟩
  obtain ⟨m, dq, sol⟩ := h.source_spec k j mx
  exact pts _ m.1 dq sol


end Steklov.Realization.Analytic
