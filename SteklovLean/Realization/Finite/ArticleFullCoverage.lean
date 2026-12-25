module

public import SteklovLean.Realization.Finite.ArticleFullSheetProjection
public import SteklovLean.Realization.Finite.BridgeCylinderTangentChart

@[expose] public section

/-! Inverting the horizontal projection over a closed disk of base tangent coordinates. -/
noncomputable section
open Set Filter Topology Metric
open scoped NNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)

def fullSourceDisk {c : ℝ} (p : HalfCylinder (Real.artanh c)) (r : ℝ) (y : ℝ × ℝ) (ε : ℝ) :=
  {q | ‖cylinderPoleCoordinates p q‖ < r ∧ physicalProjectedCoordinates p q ∈ closedBall y ε}

theorem fullSourceDisk_cover :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {c : ℝ}, 0 < c → c < 1 →
    ∀ (p : HalfCylinder (Real.artanh c)) (r : ℝ) (y : ℝ × ℝ) (ε : ℝ),
      0 < r → r ≤ δ → r < (p.1 : ℝ)-Real.artanh c →
      ‖y‖ + ε < annulusRadius c p.1 * (r/4) →
      ∀ x ∈ closedBall y ε, ∃ q ∈ fullSourceDisk p r y ε, physicalProjectedCoordinates p q = x := by
  obtain ⟨δ,hδ,H⟩ := cylinder_tangent_chart_unique
  refine ⟨δ,hδ,?_⟩
  intro c hc hc1 p r y ε hr hrδ hm hy x hx
  have ha := annulusRadius_pos hc hc1 p.1
  have hmem : (annulusRadius c p.1)⁻¹ • x ∈ ball (0 : ℝ × ℝ) (r/4) := by
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),
      inv_mul_lt_iff₀ ha]
    rw [mem_closedBall,dist_eq_norm] at hx
    linarith [norm_sub_norm_le x y]
  obtain ⟨q,⟨h,_,eq,_⟩,_⟩ := H c hc hc1 p r hr hrδ hm _ hmem
  rw [smul_inv_smul₀ ha.ne'] at eq
  exact ⟨q,⟨h,eq.symm ▸ hx⟩,eq⟩

theorem fullDisk_fixed {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (p : HalfCylinder (Real.artanh c)) (r : ℝ) (y : ℝ × ℝ) (ε : ℝ)
    (f : HalfCylinder (Real.artanh c) → ℝ) (he : 0 ≤ ε)
    (hcov : ∀ x ∈ closedBall y ε, ∃ q ∈ fullSourceDisk p r y ε, physicalProjectedCoordinates p q = x)
    (hb : ∀ q ∈ fullSourceDisk p r y ε,
      ‖fullSheetPlane hc hc1 p f q - physicalProjectedCoordinates p q‖ ≤ ε)
    (hl : ∀ q ∈ fullSourceDisk p r y ε, ∀ z ∈ fullSourceDisk p r y ε,
      ‖(fullSheetPlane hc hc1 p f q - physicalProjectedCoordinates p q) -
        (fullSheetPlane hc hc1 p f z - physicalProjectedCoordinates p z)‖ ≤
        1/2 * ‖physicalProjectedCoordinates p q - physicalProjectedCoordinates p z‖) :
    ∃ q ∈ fullSourceDisk p r y ε, fullSheetPlane hc hc1 p f q = y := by
  let S := closedBall y ε
  let _ : Nonempty (HalfCylinder (Real.artanh c)) := ⟨p⟩
  choose! g hg eg using hcov
  let E := fun x => fullSheetPlane hc hc1 p f (g x) - physicalProjectedCoordinates p (g x)
  let F := fun x => y - E x
  have hm : MapsTo F S S := by
    intro x hx
    rw [mem_closedBall,dist_eq_norm,show F x - y = -E x by unfold F; abel,norm_neg]
    exact hb _ (hg x hx)
  have hf : ContractingWith (1/2 : ℝ≥0) (hm.restrict F S S) := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
    intro x z
    change dist (F x) (F z) ≤ _ * dist (x.val) (z.val)
    rw [dist_eq_norm,dist_eq_norm,show F x - F z = -(E x - E z) by unfold F; abel,norm_neg]
    have h := hl _ (hg x x.property) _ (hg z z.property)
    exact h.trans (by rw [eg x x.property,eg z z.property]; simp)
  obtain ⟨x,hx,hfix,_⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete hm hf
    (mem_closedBall_self he) (edist_ne_top _ _)
  refine ⟨g x,hg x hx,?_⟩
  change y - (fullSheetPlane hc hc1 p f (g x) - physicalProjectedCoordinates p (g x)) = x at hfix
  rw [eg x hx] at hfix
  exact Eq.trans (by abel) (sub_eq_iff_eq_add.mp hfix).symm

theorem fullSheetPlane_preimage :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
      (p : HalfCylinder (Real.artanh c)) (r : ℝ) (y : ℝ × ℝ) (ε : ℝ)
      (f : HalfCylinder (Real.artanh c) → ℝ),
      0 < r → r ≤ δ → r < (p.1 : ℝ)-Real.artanh c →
      0 ≤ ε → ‖y‖ + ε < annulusRadius c p.1 * (r/4) →
      let S := fullSourceDisk p r y ε
      (∀ q ∈ S, 3+2*|f q| < ‖annulusCylinderPosition c q‖) →
      (∀ q ∈ S, |f q| ≤ min (annulusRadius c p.1 / 16) (ε/(2*r))) →
      (∀ q ∈ S, ∀ z ∈ S, |f q - f z| * ‖cylinderPoleCoordinates p z‖ ≤
        annulusRadius c p.1 / 16 * ‖cylinderPoleCoordinates p q - cylinderPoleCoordinates p z‖) →
      ∃! q, q ∈ S ∧ fullSheetPlane hc hc1 p f q = y := by
  obtain ⟨δ₁,h₁,H₁⟩ := fullSourceDisk_cover
  obtain ⟨δ₂,h₂,H₂⟩ := physicalProjectedCoordinates_uniform_bilipschitz
  obtain ⟨δ₃,h₃,H₃⟩ := physicalProjectedCoordinates_uniform_injective
  refine ⟨min δ₁ (min δ₂ δ₃),by positivity,?_⟩
  intro c hc hc1 p r y ε f hr hrδ hm he hy S hflat hf hd
  have hcvr := H₁ hc hc1 p r y ε hr (hrδ.trans (min_le_left _ _)) hm hy
  have hr' := hrδ.trans (min_le_right _ _)
  have hb (q) (hq : q ∈ S) :
      ‖fullSheetPlane hc hc1 p f q - physicalProjectedCoordinates p q‖ ≤ ε := by
    apply (fullSheetPlane_error hc hc1 p q f (hflat q hq)).trans
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq.1.le
      (by norm_num : (0:ℝ) ≤ 2)) (abs_nonneg _)).trans
      ((le_div_iff₀ (by positivity : 0 < 2*r)).mp (le_min_iff.mp (hf q hq)).2)
  have hl (q) (hq : q ∈ S) (z) (hz : z ∈ S) :
      ‖(fullSheetPlane hc hc1 p f q - physicalProjectedCoordinates p q) -
        (fullSheetPlane hc hc1 p f z - physicalProjectedCoordinates p z)‖ ≤
        1/2 * ‖physicalProjectedCoordinates p q - physicalProjectedCoordinates p z‖ := by
    apply (fullSheetPlane_error_sub hc hc1 p q z f (hflat q hq) (hflat z hz)).trans
    have hδ := hr'.trans (min_le_left _ _)
    have hbase := (H₂ hc hc1 p q z (hq.1.le.trans hδ) (hz.1.le.trans hδ)).1
    linarith [hd q hq z hz,mul_le_mul_of_nonneg_right (le_min_iff.mp (hf q hq)).1
      (norm_nonneg (cylinderPoleCoordinates p q - cylinderPoleCoordinates p z))]
  obtain ⟨q,hq,e⟩ := fullDisk_fixed hc hc1 p r y ε f he hcvr hb hl
  refine ⟨q,⟨hq,e⟩,?_⟩
  rintro z ⟨hz,ez⟩
  have hδ := hr'.trans (min_le_right _ _)
  apply H₃ hc hc1 p (hz.1.le.trans hδ) (hq.1.le.trans hδ)
  have h := hl z hz q hq
  rw [e,ez,sub_sub_sub_comm,sub_self,zero_sub,norm_neg] at h
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  linarith [norm_nonneg (physicalProjectedCoordinates p z - physicalProjectedCoordinates p q)]

end SteklovLean.Realization.Finite.BridgeScale
