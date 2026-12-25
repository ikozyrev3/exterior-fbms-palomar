module

public import SteklovLean.Realization.Finite.ArticleCollarAttachment
public import SteklovLean.Realization.Finite.ArticleSeamDescent
public import SteklovLean.Realization.Finite.ArticleWideOpen

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Polar strip coordinates on the retained side, including the two corners. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)
open ForceBallField
private abbrev Plane := ℝ × ℝ

def bandRadius (ρ : ℝ) (t : seamHalf) := 4*ρ + t.val * (ρ/2)

theorem bandRadius_mem {ρ : ℝ} (hr : 0 < ρ) (t : seamHalf) :
    4*ρ ≤ bandRadius ρ t ∧ bandRadius ρ t < 9*ρ/2 := by
  unfold bandRadius
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg t.property.1 (by positivity))
  linarith [mul_lt_mul_of_pos_right t.property.2 hr]

theorem ray_radius {s : ℝ} (hs : 0 < s) (φ : ℝ) :
    physicalRadiusFlatDisplacement (ray φ s) = s := by
  apply (sq_eq_sq₀ (physicalRadiusFlatDisplacement_nonneg _) hs.le).mp
  rw [physicalRadiusFlatDisplacement_sq]
  exact ray_square _ _

def bandPolar {ρ : ℝ} (hr : 0 < ρ) (p : seamHalf × ↥coreAngles) : outsideBand ρ :=
  ⟨ray p.2.val (bandRadius ρ p.1),by
    have h := bandRadius_mem hr p.1
    have hs : 0 < bandRadius ρ p.1 := by linarith [h.1]
    refine ⟨mul_nonneg hs.le (Real.cos_nonneg_of_mem_Icc p.2.property),?_⟩
    rw [ray_radius hs]
    exact h⟩

theorem bandPolar_open {ρ : ℝ} (hr : 0 < ρ) : IsOpenEmbedding (bandPolar hr) := by
  let R (y : outsideBand ρ) := physicalRadiusFlatDisplacement y.val
  have pos (y) : 0 < R y := (by linarith : 0 < 4*ρ).trans_le y.property.2.1
  let g (y : outsideBand ρ) : Plane :=
    ((R y - 4*ρ)/(ρ/2),Real.arcsin (y.val.2 / R y))
  have cr : Continuous R := physicalRadiusFlatDisplacement_continuous.comp continuous_subtype_val
  have cg : Continuous g :=
    ((cr.sub continuous_const).div_const _).prodMk
      (Real.continuous_arcsin.comp ((continuous_snd.comp continuous_subtype_val).div cr
        (fun y => (pos y).ne')))
  have eq : g ∘ bandPolar hr = Prod.map Subtype.val Subtype.val := by
    funext p
    have hs : 0 < bandRadius ρ p.1 := by linarith [(bandRadius_mem hr p.1).1]
    have e : R (bandPolar hr p) = bandRadius ρ p.1 := ray_radius hs _
    change ((R (bandPolar hr p) - 4*ρ)/(ρ/2),
      Real.arcsin (bandRadius ρ p.1 * Real.sin p.2.val / R (bandPolar hr p))) = (p.1.val,p.2.val)
    rw [e,mul_div_cancel_left₀ _ hs.ne',Real.arcsin_sin p.2.property.1 p.2.property.2,
      bandRadius,add_sub_cancel_left,mul_div_cancel_right₀ _ (by positivity)]
  have he : IsEmbedding (bandPolar hr) := by
    apply IsEmbedding.of_comp _ cg
    · rw [eq]
      exact IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal
    unfold bandPolar ray bandRadius
    fun_prop
  apply he.isOpenEmbedding_of_surjective
  intro y
  let t := (R y - 4*ρ)/(ρ/2)
  have ht : t ∈ Ico (0:ℝ) 1 := by
    refine ⟨div_nonneg (sub_nonneg.mpr y.property.2.1) (by positivity),?_⟩
    apply (div_lt_iff₀ (by positivity : 0 < ρ/2)).mpr
    unfold R
    linarith [y.property.2.2]
  have hy : y.val ∈ range (collarRay (R y/4)) := by
    rw [collarRay_range (by have := pos y; positivity)]
    exact ⟨y.property.1,show R y = _ by ring⟩
  obtain ⟨a,ha⟩ := hy
  refine ⟨(⟨t,ht⟩,a),Subtype.ext ?_⟩
  have e : bandRadius ρ ⟨t,ht⟩ = 4*(R y/4) := by
    change 4*ρ + (R y - 4*ρ)/(ρ/2)*(ρ/2) = _
    rw [div_mul_cancel₀ _ (by positivity)]
    ring
  change ray a.val (bandRadius ρ ⟨t,ht⟩) = _
  rw [e]
  exact ha

theorem bandPolar_zero {ρ : ℝ} (hr : 0 < ρ) (a : coreAngles) :
    (bandPolar hr (seamOrigin,a)).val = collarRay ρ a := by
  change ray a.val (4*ρ + 0*(ρ/2)) = _
  rw [zero_mul,add_zero]
  rfl

theorem bandPolar_axis {ρ : ℝ} (hr : 0 < ρ) (t : seamHalf) (a : coreAngles) :
    (bandPolar hr (t,a)).val.1 = 0 ↔ |a.val| = Real.pi/2 := by
  have hs : 0 < bandRadius ρ t := by linarith [(bandRadius_mem hr t).1]
  change bandRadius ρ t * Real.cos a.val = 0 ↔ _
  rw [mul_eq_zero,or_iff_right hs.ne']
  constructor
  · intro he
    apply (abs_le.mpr a.property).eq_of_not_lt
    exact fun h => (Real.cos_pos_of_mem_Ioo (abs_lt.mp h)).ne' he
  intro he
  rw [← Real.cos_abs,he,Real.cos_pi_div_two]

end SteklovLean.Realization.Finite.BridgeScale
