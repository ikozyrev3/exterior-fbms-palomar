module

public import SteklovLean.Realization.Analytic.GapForce
public import SteklovLean.Realization.Analytic.OuterTracking

@[expose] public section

/-! **lem:continuity: the outer graphs of the full bridges of the doubling and the force.** -/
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

/-- **The points of the outer sheets at the full centres depend on the force through `referenceLift` only.** Near `(F₀, x₀)`, where `x₀` is in the
annulus or lies under an interior point of the shell of the actual sheet, smooth functions `W`, `Z` of `(referenceLift F, x)` give the
coordinates and the height of every point of the actual sheet in the shell of the centre over the point `x` of the tangent plane, also for `x` beyond the annulus. Over the annulus `Z` is the graph `h.graph`. -/
theorem doubling_full_sheet_points_at (γ b : ℕ) [NeZero γ] [NeZero b] : ∀ᶠ d : ℝ in 𝓝[>] 0,
    let τ := referenceWaist γ b d
    let u := realizationCriticalParameter d
    ∃ (hu : 0 < u) (hu1 : u < 1), ContinuousOn (referenceLift γ b d) (closedBall 0 (d ^ 2)) ∧
    ∀ F₀ ∈ closedBall (0 : IndependentDoublingForces γ b) (d ^ 2), ∀ (k : Fin 2) (i : ZMod γ), ∀ x₀ : ℝ × ℝ,
      (x₀ ∈ fullAnnulus (Real.sqrt τ) ∨ ∃ z₀ : AdmissibleCriticalDoublingCoordinates γ b d, z₀.val = input γ b (branchRadius γ b) d F₀ ∧ let A₀ := ForceBallField.referenceData γ b d z₀
        ∃ q₀ : HalfCylinder (Real.artanh u), fullSheetPlane hu hu1 (A₀.fullPole i).val (doublingSheets τ d A₀ k) q₀ = x₀ ∧ Real.sqrt τ / 2 < centreDistance (A₀.fullPole i).val q₀ ∧
          centreDistance (A₀.fullPole i).val q₀ < 15 * Real.sqrt τ ∧ ‖cylinderPoleCoordinates (A₀.fullPole i).val q₀‖ ≤ Real.sqrt τ) →
      ∃ (W : LiftedData (ZMod γ) (ZMod b) × ℝ × ℝ → ℝ × ℝ) (Z : LiftedData (ZMod γ) (ZMod b) × ℝ × ℝ → ℝ),
        ContDiffAt ℝ ∞ W (referenceLift γ b d F₀, x₀) ∧ ContDiffAt ℝ ∞ Z (referenceLift γ b d F₀, x₀) ∧
        ∀ᶠ y : IndependentDoublingForces γ b × ℝ × ℝ in 𝓝[closedBall 0 (d ^ 2) ×ˢ univ] (F₀, x₀),
          ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d y.1 →
            let A := ForceBallField.referenceData γ b d z
            (∀ q ∈ fullShell (A.fullPole i).val (Real.sqrt τ), fullSheetPlane hu hu1 (A.fullPole i).val (doublingSheets τ d A k) q = y.2 →
              cylinderPoleCoordinates (A.fullPole i).val q = W (referenceLift γ b d y.1, y.2) ∧
              ∀ v : ℝ × ℝ → ℝ, fullPlace hu hu1 (A.fullPole i).val (articlePregluingVerticalGraphPoint v y.2) = outerSheet u (doublingSheets τ d A k) q → v y.2 = Z (referenceLift γ b d y.1, y.2)) ∧
            (y.2 ∈ fullAnnulus (Real.sqrt τ) →
              (∀ (g : ℝ × ℝ → HalfCylinder (Real.artanh u)) (v : ℝ × ℝ → ℝ), fullSheetGraph hu hu1 (A.fullPole i).val (Real.sqrt τ) (doublingSheets τ d A k) g v →
                cylinderPoleCoordinates (A.fullPole i).val (g y.2) = W (referenceLift γ b d y.1, y.2) ∧ v y.2 = Z (referenceLift γ b d y.1, y.2)) ∧
              ∀ h : fullGraphs A τ d, h.graph hu hu1 k i y.2 = Z (referenceLift γ b d y.1, y.2)) := by
  obtain ⟨δ, hδ, hδ2, track⟩ := exists_outer_solution_at (U := ZMod γ) (V := ZMod b)
  obtain ⟨ε, hε, _, gap⟩ := matched_seam_gap γ b
  let r := min δ ε / 2
  have hm : 0 < min δ ε := lt_min hδ hε
  have hr : 0 < r := by positivity
  have r1 : r < min δ ε := half_lt_self hm
  obtain ⟨_, _, win⟩ := matched_normal_window γ b (δ := min (r / 360) (δ / 8)) (κ := 1) (by positivity) one_pos
  obtain ⟨_, _, _, e, he, hdata⟩ := Classical.choose_spec (estimates γ b)
  have half : ∀ᶠ d : ℝ in 𝓝[>] 0, d < 1 / 2 := nhdsWithin_le_nhds (gt_mem_nhds (by norm_num))
  filter_upwards [referenceLift_continuousOn γ b, half, self_mem_nhdsWithin, gap, hdata, he.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num), high_centres one_pos, win, matched_fullGraphs γ b]
    with d cont h1 h0 hgap hest hη high win graphs
  have d0 : (0 : ℝ) < d := h0
  have hn := critical_neck_lower d0 h1
  intro τ u
  have hu : 1 / 2 ≤ u := realizationCriticalParameter_ge_half h1.le
  have u0 : 0 < u := by linarith
  have hu1 : u < 1 := (realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0 : ℝ) 1 from ⟨d0, by linarith⟩)).2
  have hcrit : criticality u ≠ 0 := by rw [realizationCriticalParameter_criticality (by linarith : d ≤ 1)]; exact d0.ne'
  have hτ : 0 < τ := referenceWaist_pos (γ := γ) (b := b) d
  refine ⟨u0, hu1, cont, fun F₀ hF₀ k i x₀ which => ?_⟩
  -- the hypotheses at an arbitrary force of the ball
  have good (F : IndependentDoublingForces γ b) (hF : ‖F‖ ≤ d ^ 2) (z : AdmissibleCriticalDoublingCoordinates γ b d) (hz : z.val = input γ b (branchRadius γ b) d F) :
      IsLift (ForceBallField.referenceData γ b d z) (referenceLift γ b d F) ∧ fullSheetBounds ((ForceBallField.referenceData γ b d z).fullPole i).val (Real.sqrt τ) (doublingSheets τ d (ForceBallField.referenceData γ b d z) k) ∧
      (∀ j, Real.artanh u + 1 + δ < ((referenceLift γ b d F).1 j).1) ∧ (∀ j, j ≠ i → ∀ w : ℝ × ℝ, ‖w‖ ≤ r → OffPole ((referenceLift γ b d F).1 i + w) ((referenceLift γ b d F).1 j)) ∧ 360 * Real.sqrt τ ≤ r := by
    have L := referenceLift_isLift γ b hz
    obtain ⟨-, -, -, -, -, -, small, -, -, -, -, -, ctrl, diff⟩ := win F hF z hz
    refine ⟨L, fullSheetBounds_of ctrl diff k i, fun j => ?_, fun j hj w hw => ?_, ?_⟩
    · have o := ((doublingCoordinateDifference_abs_le (input γ b (branchRadius γ b) d F) (regularPolygonDoublingCoordinates γ b)).2.2.2.2.1 j).trans ((hest F hF).2.1.trans hη.le)
      change |doublingOffset (input γ b (branchRadius γ b) d F) j - 0| ≤ 1 / 2 at o
      rw [sub_zero] at o
      have := (high (realizationCriticalHeight d + doublingOffset (input γ b (branchRadius γ b) d F) j - δ) (abs_le.mpr ⟨by linarith [(abs_le.mp o).1], by linarith [(abs_le.mp o).2]⟩)).1
      change _ < realizationCriticalHeight d + doublingOffset (input γ b (branchRadius γ b) d F) j
      linarith
    · have s := (hgap F hF z hz).1.2 (.inl i) (.inl j) (fun e => hj (Sum.inl_injective e).symm)
      exact offPole_of_chord _ _ hε (min_le_right δ ε) (L.height i) (L.angle i) (L.height j) (L.angle j) s (hw.trans_lt r1)
    · have := small.trans (min_le_left _ _)
      linarith
  have ball (F : IndependentDoublingForces γ b) (h : F ∈ closedBall (0 : IndependentDoublingForces γ b) (d ^ 2)) : ‖F‖ ≤ d ^ 2 := mem_closedBall_zero_iff.mp h
  obtain ⟨z₀, hz₀, q₀, mq, sol₀, which⟩ : ∃ z₀ : AdmissibleCriticalDoublingCoordinates γ b d, z₀.val = input γ b (branchRadius γ b) d F₀ ∧ let A₀ := ForceBallField.referenceData γ b d z₀
      ∃ q₀ ∈ fullShell (A₀.fullPole i).val (Real.sqrt τ), fullSheetPlane u0 hu1 (A₀.fullPole i).val (doublingSheets τ d A₀ k) q₀ = x₀ ∧
        (x₀ ∈ fullAnnulus (Real.sqrt τ) ∨ (Real.sqrt τ / 2 < centreDistance (A₀.fullPole i).val q₀ ∧ centreDistance (A₀.fullPole i).val q₀ < 15 * Real.sqrt τ ∧
          ‖cylinderPoleCoordinates (A₀.fullPole i).val q₀‖ ≤ Real.sqrt τ)) := by
    rcases which with hx₀ | ⟨z₀, hz₀, q₀, sol₀, s1, s2, s3⟩
    · obtain ⟨z₀, hz₀, -, -, -, h₀, -⟩ := graphs F₀ (ball F₀ hF₀)
      obtain ⟨g₀, G₀, -⟩ := h₀.sheetGraph u0 hu1 k i
      exact ⟨z₀, hz₀, g₀ x₀, G₀.maps hx₀, G₀.plane hx₀, .inl hx₀⟩
    · exact ⟨z₀, hz₀, q₀, ⟨s1.le, s2.le⟩, sol₀, .inr ⟨s1, s2, s3⟩⟩
  obtain ⟨L₀, B₀, hi₀, off₀, size⟩ := good F₀ (ball F₀ hF₀) z₀ hz₀
  obtain ⟨W, Z, cW, cZ, near⟩ := track (τ := τ) (d := d) hu u0 hu1 hcrit hn (Real.sqrt_pos.mpr hτ) size (r1.le.trans (min_le_left _ _)) _ _ k i L₀ B₀ hi₀ off₀ q₀ mq x₀ sol₀
    (which.imp id fun h => ⟨h.1, h.2.1, h.2.2.trans_lt (by linarith [Real.sqrt_pos.mpr hτ])⟩)
  refine ⟨W, Z, cW, cZ, ?_⟩
  have t : Tendsto (fun y : IndependentDoublingForces γ b × ℝ × ℝ => (referenceLift γ b d y.1, y.2)) (𝓝[closedBall 0 (d ^ 2) ×ˢ univ] (F₀, x₀)) (𝓝 (referenceLift γ b d F₀, x₀)) := by
    refine Tendsto.prodMk_nhds ?_ ((continuous_snd.tendsto _).mono_left nhdsWithin_le_nhds)
    exact (cont F₀ hF₀).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨(continuous_fst.tendsto _).mono_left nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun y h => h.1⟩)
  filter_upwards [t.eventually near, self_mem_nhdsWithin] with y hy my z hz
  obtain ⟨L, B, hi, off, -⟩ := good y.1 (ball _ my.1) z hz
  intro A
  have pts := hy A L B hi off
  refine ⟨pts, fun mx => ?_⟩
  have key : ∀ (g : ℝ × ℝ → HalfCylinder (Real.artanh u)) (v : ℝ × ℝ → ℝ), fullSheetGraph u0 hu1 (A.fullPole i).val (Real.sqrt τ) (doublingSheets τ d A k) g v →
      cylinderPoleCoordinates (A.fullPole i).val (g y.2) = W (referenceLift γ b d y.1, y.2) ∧ v y.2 = Z (referenceLift γ b d y.1, y.2) := fun g v G => by
    obtain ⟨e1, e2⟩ := pts (g y.2) (G.maps mx) (G.plane mx)
    exact ⟨e1, e2 v (G.graph _ mx)⟩
  refine ⟨key, fun h => ?_⟩
  obtain ⟨g, G, -⟩ := h.sheetGraph u0 hu1 k i
  exact (key g _ G).2


end Steklov.Realization.Analytic
