module

public import SteklovLean.Realization.Finite.ArticleRimEndpoints
public import SteklovLean.Realization.Finite.BoundaryCriticalHeightUniform

@[expose] public section

/-! Uniform vertical control on the entire half-centre shell. -/
noncomputable section
open Set Filter Topology Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)
open ForceBallField

def rimHeight (c : ℝ) (θ : Real.Angle) (Z : ExteriorAmbient) :=
  (sphereChartInverse (rimFrame c θ Z)).ofLp 2

theorem base_rimHeight_quadratic :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ {d : ℝ}, 0 < d → d < 1/2 →
      let c := realizationCriticalParameter d
      ∀ (θ : Real.Angle) (q : HalfCylinder (Real.artanh c)),
      centreDistance (boundaryCylinderPoint c θ) q ≤ r →
      |rimHeight c θ (annulusCylinderPosition c q)| ≤
        C * centreDistance (boundaryCylinderPoint c θ) q ^ 2 := by
  obtain ⟨ε,B,hε,hB,H⟩ := criticalBranch_native_height_uniform_quadratic
  refine ⟨ε/48,B*24^2,by positivity,by positivity,?_⟩
  intro d hd hd1 c θ q hq
  let p := boundaryCylinderPoint c θ
  let w := cylinderPoleCoordinates p q
  have hw : ‖w‖ ≤ 24 * centreDistance p q := by
    have h := cylinderPoleChordSeparation_ge_flatRadius_div_three p q
    change physicalRadiusFlatDisplacement w / 3 ≤ _ at h
    have hl := ambient_chord_lower (critical_neck_lower hd hd1) p q
    unfold centreDistance
    linarith [(physicalRadiusFlatDisplacement_norm_bounds w).1]
  change centreDistance p q ≤ _ at hq
  have he : rimHeight c θ (annulusCylinderPosition c q) =
      nativeBoundaryChartHeight c θ.toReal w := by
    rw [annulusCylinderPosition_eq_canonical_lift p q]
    unfold nativeBoundaryChartHeight
    have h : Real.artanh c + w.1 = (q.1 : ℝ) := add_sub_cancel _ _
    rw [h]
    rfl
  rw [he]
  refine (H d hd hd1.le θ w (by rw [mem_ball,dist_zero_right]; linarith)).trans ?_
  have hs := (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hw)).mpr hw
  change B * ‖w‖ ^ 2 ≤ B * 24^2 * centreDistance p q ^ 2
  linarith [mul_le_mul_of_nonneg_left hs hB.le]

theorem rimHeight_lipschitz :
    ∃ r L : ℝ, 0 < r ∧ 0 < L ∧ ∀ {c : ℝ}, 0 < c → c < 1 →
      ∀ (θ : Real.Angle) (Z W : ExteriorAmbient),
      ‖W-annulusCylinderPosition c (boundaryCylinderPoint c θ)‖ ≤ r →
      ‖Z-W‖ ≤ r → |rimHeight c θ Z-rimHeight c θ W| ≤ L*‖Z-W‖ := by
  have h0 : sphereChartXAxis + sphereChartXAxis ≠ 0 := by
    intro e
    have h := congrArg (fun X : ExteriorAmbient => X.ofLp 0) e
    norm_num [sphereChartXAxis] at h
  have h : ContDiffAt ℝ 1 sphereChartInverse sphereChartXAxis :=
    (sphereChartInverse_contDiffAt_of_not_southPole _ h0).of_le le_top
  obtain ⟨K,S,hS,hK⟩ := h.exists_lipschitzOnWith
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hS
  refine ⟨r/3,(K:ℝ)+1,by positivity,by positivity,?_⟩
  intro c hc hc1 θ Z W hw hz
  let P := annulusCylinderPosition c (boundaryCylinderPoint c θ)
  have hm (X) (hx : ‖X-P‖ < r) : rimFrame c θ X ∈ S := by
    apply hb
    rw [mem_ball,dist_eq_norm_sub]
    exact lt_of_eq_of_lt (boundary_frame_band hc hc1 θ X).1 hx
  change ‖W-P‖ ≤ _ at hw
  have hZ : ‖Z-P‖ < r := by
    have ht := dist_triangle Z W P
    simp only [dist_eq_norm_sub] at ht
    linarith
  have he := hK.dist_le_mul _ (hm Z hZ) _ (hm W (by linarith))
  rw [dist_eq_norm_sub,dist_eq_norm_sub,← map_sub,rimFrame_norm] at he
  have hi := PiLp.norm_apply_le
    (sphereChartInverse (rimFrame c θ Z) - sphereChartInverse (rimFrame c θ W)) (2 : Fin 3)
  rw [Real.norm_eq_abs,PiLp.sub_apply] at hi
  exact (hi.trans he).trans (by linarith [norm_nonneg (Z-W)])

theorem small_graph_rimHeight {η : ℝ} (hη : 0 < η) :
    ∃ δ κ : ℝ, 0 < δ ∧ 0 < κ ∧ ∀ {d ρ : ℝ}, 0 < d → d < 1/2 → 0 < ρ → ρ ≤ δ →
      let c := realizationCriticalParameter d
      ∀ (θ : Real.Angle) (q : HalfCylinder (Real.artanh c))
        (f : HalfCylinder (Real.artanh c) → ℝ),
      centreDistance (boundaryCylinderPoint c θ) q ≤ 16*ρ → |f q| ≤ κ*ρ →
      |rimHeight c θ (outerSheet c f q)| ≤ η*ρ := by
  obtain ⟨r,C,hr,hC,H⟩ := base_rimHeight_quadratic
  obtain ⟨s,L,hs,hL,E⟩ := rimHeight_lipschitz
  obtain ⟨b,k,hb,hk,B⟩ := outer_sheet_shift
  let a := min 1 (η/L)
  have ha : 0 < a := by unfold a; positivity
  have ha1 : a ≤ 1 := min_le_left _ _
  have ha2 : a*L ≤ η := (le_div_iff₀ hL).mp (min_le_right _ _)
  refine ⟨min (min (r/16) (s/16)) (min b (η/(512*C))),k*a,by positivity,by positivity,?_⟩
  intro d ρ hd hd1 hρ hδ c θ q f hq hf
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  simp only [le_min_iff] at hδ
  have h₁ := H hd hd1 θ q (by linarith [hδ.1.1])
  have h₂ := mul_le_mul_of_nonneg_left ((sq_le_sq₀ dist_nonneg
    (by positivity : 0 ≤ 16*ρ)).mpr hq) hC.le
  have h₃ := (le_div_iff₀ (by positivity : 0 < 512*C)).mp hδ.2.2
  have hw : |rimHeight c θ (annulusCylinderPosition c q)| ≤ η*ρ/2 := by
    unfold centreDistance at h₁
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_right h₃ hρ.le]
  have hu : a*ρ ≤ ρ := mul_le_of_le_one_left hρ.le ha1
  have hz := B hc.1 hc.2 (mul_pos ha hρ) (hu.trans hδ.2.1) f q (by rwa [← mul_assoc])
  have he := E hc.1 hc.2 θ (outerSheet c f q) (annulusCylinderPosition c q)
    (by rw [← dist_eq_norm_sub,dist_comm]; exact hq.trans (by linarith [hδ.1.2]))
    (hz.trans (by linarith [hδ.1.2]))
  have hx := he.trans (mul_le_mul_of_nonneg_left hz hL.le)
  have ht := abs_sub_abs_le_abs_sub (rimHeight c θ (outerSheet c f q))
    (rimHeight c θ (annulusCylinderPosition c q))
  linarith only [ht,hw,hx,mul_le_mul_of_nonneg_right ha2 hρ.le,mul_pos hη hρ]

variable {U V : Type} [Fintype U] [Fintype V]


end SteklovLean.Realization.Finite.BridgeScale
