module

public import SteklovLean.Realization.Finite.ArticleHalfRecenteringCoordinateBounds
public import SteklovLean.Realization.Finite.ArticleStackingChart

@[expose] public section

/-! The inner and outer shell cutoffs do not create extra boundary. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder isCompact_time_truncation)
open FinitePunctureCompactness FinitePunctureHausdorff
open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureOpenCharts

open Metric
open scoped ContDiff

theorem stack_frame_shift :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {ρ b p : ℝ}, 0 < ρ → ρ ≤ 1 → |b| ≤ κ*ρ → |p| ≤ κ*ρ →
      ∀ X : ExteriorAmbient, ‖X‖ ≤ 2 → ‖articleHalfRecenteringQTranspose b p X - X‖ ≤ ρ/64 := by
  let K := closedBall (0 : ℝ × ℝ) 1 ×ˢ closedBall (0 : ExteriorAmbient) 2
  have compact : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have h := articleHalfRecenteringQTranspose_joint_contDiff
  have hl := (h.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).locallyLipschitz
  obtain ⟨L,hL⟩ := hl.locallyLipschitzOn.exists_lipschitzOnWith_of_compact compact
  let κ := 1/(64*((L:ℝ)+1))
  refine ⟨κ,by unfold κ; positivity,?_⟩
  intro ρ b p hr hr1 hb hp X hx
  have hκ : κ ≤ 1 := by
    unfold κ
    rw [div_le_iff₀ (by positivity)]
    linarith [L.coe_nonneg]
  have hn : ‖(b,p)‖ ≤ κ*ρ := by simpa [Prod.norm_def] using And.intro hb hp
  have hX : X ∈ closedBall (0:ExteriorAmbient) 2 := by simpa [mem_closedBall] using hx
  have hbp : (b,p) ∈ closedBall (0:ℝ × ℝ) 1 := by
    rw [mem_closedBall,dist_zero_right]
    exact hn.trans ((mul_le_of_le_one_left hr.le hκ).trans hr1)
  have he := hL.dist_le_mul (x := ((b,p),X)) (y := ((0,0),X))
    ⟨hbp,hX⟩ ⟨mem_closedBall_self zero_le_one,hX⟩
  dsimp only at he
  rw [articleHalfRecenteringQTranspose_zero_parameters,Prod.dist_eq,dist_self,
    max_eq_left dist_nonneg,show ((0:ℝ),(0:ℝ)) = (0 : ℝ × ℝ) from rfl,dist_zero_right,
    dist_eq_norm] at he
  refine he.trans ((mul_le_mul_of_nonneg_left hn L.coe_nonneg).trans ?_)
  unfold κ
  field_simp
  linarith

theorem stack_cut_band :
    ∃ δ κ : ℝ, 0 < δ ∧ 0 < κ ∧ ∀ {ρ b p : ℝ}, 0 < ρ → ρ ≤ δ →
      |b| ≤ κ*ρ → |p| ≤ κ*ρ → ∀ (θ : Real.Angle) (x : stackCylinder) (Z : ExteriorAmbient),
      ‖Z - annulusCylinderPosition (4/5) x‖ ≤ ρ/4 →
      let D := centreDistance (boundaryCylinderPoint (4/5) θ) x
      D ≤ 16*ρ →
      let Y := stackCutFrame θ b p Z
      Y + sphereChartXAxis ≠ 0 ∧ (D ≤ 2*ρ → ¬ halfCutTest ρ Y) ∧
        (159/10*ρ ≤ D → halfCutTest ρ Y) := by
  obtain ⟨κ,hk,rot⟩ := stack_frame_shift
  obtain ⟨d,hd,proj⟩ := short_chord_projection
  refine ⟨min (d/16) (1/100000),κ,by positivity,hk,?_⟩
  intro ρ b p hr hs hb hp θ x Z hz D near Y
  obtain ⟨hd',hs'⟩ := le_min_iff.mp hs
  let c : ℝ := 4/5
  have hc : 0 < c := by norm_num [c]
  have hc1 : c < 1 := by norm_num [c]
  let t := boundaryCylinderPoint c θ
  let P := annulusCylinderPosition c t
  let W := annulusCylinderPosition c x
  let L := articleAnnulusHalfCenterFrame c θ.toReal 0
  let V := L Y
  have hP : ‖P‖ = 1 := stack_centre_unit θ
  have he : ‖W-P‖ = D := by unfold D centreDistance; rw [dist_comm,dist_eq_norm]
  change ‖Z-W‖ ≤ _ at hz
  have hZ : ‖Z‖ ≤ 2 := by
    linarith [norm_sub_norm_le Z W,norm_sub_norm_le W P]
  have hv : ‖V-Z‖ ≤ ρ/64 := by
    rw [← dist_eq_norm,← L.symm.isometry.dist_eq V Z]
    unfold V
    rw [L.symm_apply_apply,dist_eq_norm]
    exact rot hr (by linarith) hb hp (L.symm Z) (by
      let R := (articleAnnulusAzimuthRotationLinearIsometryEquiv (θ.toReal : Real.Angle)).symm.trans
        (articleHalfRecenteringQTransposeLinearIsometryEquiv (articleAnnulusBoundaryChartDisplacement c) 0)
      exact (R.norm_map Z).trans_le hZ)
  have hw : ‖V-W‖ ≤ ρ/64 + ρ/4 :=
    (norm_sub_le_norm_sub_add_norm_sub V Z W).trans (add_le_add hv hz)
  have hu : ‖V-P‖ ≤ D + ρ/64 + ρ/4 := by linarith [norm_sub_le_norm_sub_add_norm_sub V W P]
  have h0 : fullHorizontalRadius t P = 0 := by simp [P,fullHorizontalRadius]
  have hl : D ≤ 2*ρ → fullHorizontalRadius t V ≤ 3*ρ := by
    intro h
    linarith [fullHorizontalRadius_lipschitz t V P]
  have hh : 159/10*ρ ≤ D → 44/10*ρ ≤ fullHorizontalRadius t V := by
    intro h
    have ht := proj hc hc1 stack_neck t x (near.trans (by linarith))
    rw [annulusPhysicalPoleRadiusBetween_eq_actual_projection] at ht
    change 3*D ≤ 10*fullHorizontalRadius t W at ht
    rw [norm_sub_rev] at hw
    linarith [fullHorizontalRadius_lipschitz t W V]
  obtain ⟨e,r⟩ := boundary_frame_band hc hc1 θ V
  have eq : articleAnnulusInverseFrameLinear c θ.toReal 0 V = Y := L.symm_apply_apply _
  rw [eq] at e r
  have hy : ‖Y-sphereChartXAxis‖ ≤ 17*ρ := e.le.trans (hu.trans (by linarith))
  have hpos : 0 ≤ fullHorizontalRadius t V := norm_nonneg _
  obtain ⟨valid,lo,hi⟩ := half_chart_band hr hs' Y hy r
  exact ⟨valid,fun h => lo ((sq_le_sq₀ hpos (by positivity)).mpr (hl h)),
    fun h => hi ((sq_le_sq₀ (by positivity) hpos).mpr (hh h))⟩


end SteklovLean.Realization.Finite.BridgeScale
