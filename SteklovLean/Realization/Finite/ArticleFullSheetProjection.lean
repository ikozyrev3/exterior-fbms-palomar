module

public import SteklovLean.Realization.Finite.AnnulusNormalChart
public import SteklovLean.Realization.Finite.ArticleFullPlacement
public import SteklovLean.Realization.Finite.ArticlePregluingEnds
public import SteklovLean.Realization.Finite.BridgeProjectionBilipschitz
public import SteklovLean.Realization.Finite.PhysicalPoleDiskChordAdapter

@[expose] public section

/-! Coordinates of the actual auxiliary sheets in the orthonormal full frame. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)

variable {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (p q : HalfCylinder (Real.artanh c))

def fullPlane (hc : 0 < c) (hc1 : c < 1) (p : HalfCylinder (Real.artanh c)) :
    ExteriorAmbient →ₗ[ℝ] ℝ × ℝ where
  toFun Z := articlePregluingVerticalGraphProjection
    ((fullFrame hc hc1 p.1 (Real.Angle.toReal p.2)).symm Z)
  map_add' X Y := by simp [articlePregluingVerticalGraphProjection]
  map_smul' a X := by simp [articlePregluingVerticalGraphProjection]

theorem fullPlane_apply (Z : ExteriorAmbient) :
    fullPlane hc hc1 p Z =
      (inner ℝ Z (annulusTimeVector c p.1 (Real.Angle.toReal p.2)) / annulusRadius c p.1,
       inner ℝ Z (annulusAngleVector c p.1 (Real.Angle.toReal p.2)) / annulusRadius c p.1) := by
  let e := fullFrame hc hc1 p.1 (Real.Angle.toReal p.2)
  obtain ⟨X,rfl⟩ := e.surjective Z
  have H := fullAxes_components hc hc1 p.1 (Real.Angle.toReal p.2) X
  change inner ℝ (e X) _ = _ ∧ inner ℝ (e X) _ = _ ∧ _ at H
  change articlePregluingVerticalGraphProjection (e.symm (e X)) = _
  rw [e.symm_apply_apply,H.1,H.2.1,mul_div_cancel_right₀ _ (annulusRadius_pos hc hc1 _).ne',
    mul_div_cancel_right₀ _ (annulusRadius_pos hc hc1 _).ne']
  rfl

theorem fullPlane_norm_le (Z : ExteriorAmbient) : ‖fullPlane hc hc1 p Z‖ ≤ ‖Z‖ := by
  let e := fullFrame hc hc1 p.1 (Real.Angle.toReal p.2)
  change ‖articlePregluingVerticalGraphProjection (e.symm Z)‖ ≤ _
  exact (norm_prod_le_iff.mpr ⟨PiLp.norm_apply_le (e.symm Z) 0,
    PiLp.norm_apply_le (e.symm Z) 1⟩).trans (e.symm.norm_map Z).le

theorem fullPlane_base :
    fullPlane hc hc1 p (annulusCylinderPosition c q - annulusCylinderPosition c p) =
      physicalProjectedCoordinates p q := by
  let h := cylinderPoleCoordinates p q
  let θ := Real.Angle.toReal p.2
  have eq : annulusCylinderPosition c q = annulusPosition c (p.1 + h.1) (θ + h.2) := by
    rw [annulusCylinderPosition_eq_canonical_lift p q]
    rw [show (p.1 : ℝ) + h.1 = q.1 from add_sub_cancel _ _]
  have ep : annulusCylinderPosition c p = annulusPosition c p.1 θ := by
    rw [annulusCylinderPosition_eq_canonical_lift p p,cylinderPoleCoordinates_self]
    simp [θ]
  rw [fullPlane_apply,eq,ep]
  have ht : Real.cosh p.1 ≠ 0 := (Real.cosh_pos _).ne'
  have hn := (neckScale_pos hc hc1).ne'
  change (_,_) = (annulusRadius c p.1 * (physicalRadiusNormalizedCoordinates p.1 h).1,
    annulusRadius c p.1 * (physicalRadiusNormalizedCoordinates p.1 h).2)
  unfold θ
  rw [annulusDisplacement_inner_time,annulusDisplacement_inner_angle]
  unfold physicalRadiusNormalizedCoordinates annulusRadius
  simp only [Prod.mk.injEq,Real.cosh_add,Real.tanh_eq_sinh_div_cosh]
  constructor <;> field_simp

def fullSheetPlane (hc : 0 < c) (hc1 : c < 1) (p : HalfCylinder (Real.artanh c))
    (f : HalfCylinder (Real.artanh c) → ℝ) (q : HalfCylinder (Real.artanh c)) :=
  articlePregluingVerticalGraphProjection ((fullPlace hc hc1 p).symm (outerSheet c f q))

theorem fullSheetPlane_eq (f : HalfCylinder (Real.artanh c) → ℝ)
    (h : 3+2*|f q| < ‖annulusCylinderPosition c q‖) :
    fullSheetPlane hc hc1 p f q = physicalProjectedCoordinates p q +
      f q • fullPlane hc hc1 p (articleAnnulusCylinderNormal c q) := by
  have hn := articleAnnulusCylinderNormal_unit c q
  rw [real_inner_self_eq_norm_sq] at hn
  have hn' : ‖articleAnnulusCylinderNormal c q‖ = 1 := by
    nlinarith [norm_nonneg (articleAnnulusCylinderNormal c q)]
  have heq : outerSheet c f q = annulusCylinderPosition c q + f q • articleAnnulusCylinderNormal c q :=
    (AnnulusGraph.relative_flat (p := annulusCylinderPosition c q)
      (v := articleAnnulusCylinderNormal c q) (h := f q) (by rw [hn',mul_one]; exact h)).1
  change fullPlane hc hc1 p (-annulusCylinderPosition c p + outerSheet c f q) = _
  rw [heq,← add_assoc,neg_add_eq_sub,map_add,map_smul,fullPlane_base]

theorem fullPlane_normal_zero :
    fullPlane hc hc1 p (articleAnnulusCylinderNormal c p) = 0 := by
  have hp : articleAnnulusCylinderNormal c p = annulusNormal p.1 (Real.Angle.toReal p.2) := by
    have h : ((Real.Angle.toReal p.2 : ℝ) : AddCircle (2*Real.pi)) = p.2 := Real.Angle.coe_toReal _
    exact (congrArg (fun θ => articleAnnulusCylinderNormal c (p.1,θ)) h.symm).trans
      (articleAnnulusCylinderNormal_coe _ _)
  rw [fullPlane_apply,hp,annulusNormal_inner_time hc hc1,annulusNormal_inner_angle hc hc1]
  simp

include hc hc1 in
theorem fullNormal_deriv_bound (t θ : ℝ) :
    ‖annulusNormalTimeVector t θ‖ ≤ 1 ∧ ‖annulusNormalAngleVector t θ‖ ≤ 1 := by
  have hr := annulusRadius_pos hc hc1 t
  have hn := neckScale_pos hc hc1
  have ht : ‖annulusTimeVector c t θ‖ = annulusRadius c t := by
    apply (sq_eq_sq₀ (norm_nonneg _) hr.le).mp
    rw [← real_inner_self_eq_norm_sq,annulus_time_metric hc hc1]
  have ha : ‖annulusAngleVector c t θ‖ = annulusRadius c t := by
    apply (sq_eq_sq₀ (norm_nonneg _) hr.le).mp
    rw [← real_inner_self_eq_norm_sq,annulus_angle_metric hc hc1]
  rw [annulusNormalTime_shape c hc hc1,annulusNormalAngle_shape c hc hc1,
    norm_smul,norm_smul,ht,ha,norm_neg,Real.norm_eq_abs,abs_of_pos (by positivity)]
  have h : neckScale c ≤ annulusRadius c t :=
    le_mul_of_one_le_right hn.le (Real.one_le_cosh _)
  constructor <;> field_simp <;> assumption

include hc hc1 in
theorem fullNormal_lip (s t θ φ : ℝ) :
    ‖annulusNormal s θ - annulusNormal t φ‖ ≤ |s-t| + |θ-φ| := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (annulusNormal t θ) _).trans
  apply add_le_add
  · have h := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun x _ => (annulusNormal_time_derivative x θ).differentiableAt)
      (fun x _ => (annulusNormal_time_derivative x θ).deriv.symm ▸
        (fullNormal_deriv_bound hc hc1 x θ).1) (mem_univ t) (mem_univ s)
    simpa using h
  · have h := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun x _ => (annulusNormal_angle_derivative t x).differentiableAt)
      (fun x _ => (annulusNormal_angle_derivative t x).deriv.symm ▸
        (fullNormal_deriv_bound hc hc1 t x).2) (mem_univ φ) (mem_univ θ)
    simpa using h

theorem fullNormal_lift :
    articleAnnulusCylinderNormal c q = annulusNormal q.1
      (Real.Angle.toReal p.2 + (cylinderPoleCoordinates p q).2) := by
  have h : ((Real.Angle.toReal p.2 + (cylinderPoleCoordinates p q).2 : ℝ) :
      AddCircle (2*Real.pi)) = q.2 := by
    rw [circle_toReal_add_coe,show ((cylinderPoleCoordinates p q).2 : AddCircle (2*Real.pi)) =
      q.2 - p.2 from Real.Angle.coe_toReal _]
    abel
  exact (congrArg (fun θ => articleAnnulusCylinderNormal c (q.1,θ)) h.symm).trans
    (articleAnnulusCylinderNormal_coe _ _)

theorem fullPlane_normal_sub (q' : HalfCylinder (Real.artanh c)) :
    ‖fullPlane hc hc1 p (articleAnnulusCylinderNormal c q) -
      fullPlane hc hc1 p (articleAnnulusCylinderNormal c q')‖ ≤
        2*‖cylinderPoleCoordinates p q - cylinderPoleCoordinates p q'‖ := by
  rw [← map_sub]
  apply (fullPlane_norm_le hc hc1 p _).trans
  rw [fullNormal_lift p q,fullNormal_lift p q']
  apply (fullNormal_lip hc hc1 _ _ _ _).trans
  rw [add_sub_add_left_eq_sub,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,
    Real.norm_eq_abs,Real.norm_eq_abs]
  have e : (cylinderPoleCoordinates p q).1 - (cylinderPoleCoordinates p q').1 =
      (q.1 : ℝ) - q'.1 := sub_sub_sub_cancel_right _ _ _
  rw [e]
  exact (add_le_add (le_max_left _ _) (le_max_right _ _)).trans_eq (two_mul _).symm

theorem fullPlane_normal_bound :
    ‖fullPlane hc hc1 p (articleAnnulusCylinderNormal c q)‖ ≤
      2*‖cylinderPoleCoordinates p q‖ := by
  simpa only [fullPlane_normal_zero,cylinderPoleCoordinates_self,show ((0,0) : ℝ × ℝ) = 0 from rfl,
    sub_zero] using fullPlane_normal_sub hc hc1 p q p

theorem fullSheetPlane_error (f : HalfCylinder (Real.artanh c) → ℝ)
    (h : 3+2*|f q| < ‖annulusCylinderPosition c q‖) :
    ‖fullSheetPlane hc hc1 p f q - physicalProjectedCoordinates p q‖ ≤
      |f q| * (2*‖cylinderPoleCoordinates p q‖) := by
  rw [fullSheetPlane_eq hc hc1 p q f h,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (fullPlane_normal_bound hc hc1 p q) (abs_nonneg _)

theorem fullSheetPlane_error_sub (q' : HalfCylinder (Real.artanh c))
    (f : HalfCylinder (Real.artanh c) → ℝ)
    (h : 3+2*|f q| < ‖annulusCylinderPosition c q‖)
    (h' : 3+2*|f q'| < ‖annulusCylinderPosition c q'‖) :
    ‖(fullSheetPlane hc hc1 p f q - physicalProjectedCoordinates p q) -
      (fullSheetPlane hc hc1 p f q' - physicalProjectedCoordinates p q')‖ ≤
      |f q| * (2*‖cylinderPoleCoordinates p q - cylinderPoleCoordinates p q'‖) +
      |f q - f q'| * (2*‖cylinderPoleCoordinates p q'‖) := by
  rw [fullSheetPlane_eq hc hc1 p q f h,fullSheetPlane_eq hc hc1 p q' f h',
    add_sub_cancel_left,add_sub_cancel_left]
  apply (norm_sub_le_norm_sub_add_norm_sub _
    (f q • fullPlane hc hc1 p (articleAnnulusCylinderNormal c q')) _).trans
  rw [← smul_sub,← sub_smul,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (fullPlane_normal_sub hc hc1 p q q') (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (fullPlane_normal_bound hc hc1 p q') (abs_nonneg _))

theorem fullSheetPlane_separation :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
      (p q q' : HalfCylinder (Real.artanh c)) (f : HalfCylinder (Real.artanh c) → ℝ),
      ‖cylinderPoleCoordinates p q‖ ≤ δ → ‖cylinderPoleCoordinates p q'‖ ≤ δ →
      3+2*|f q| < ‖annulusCylinderPosition c q‖ →
      3+2*|f q'| < ‖annulusCylinderPosition c q'‖ →
      |f q| ≤ annulusRadius c p.1 / 16 →
      |f q - f q'| * ‖cylinderPoleCoordinates p q'‖ ≤
        annulusRadius c p.1 / 16 * ‖cylinderPoleCoordinates p q - cylinderPoleCoordinates p q'‖ →
      annulusRadius c p.1 / 4 * ‖cylinderPoleCoordinates p q - cylinderPoleCoordinates p q'‖ ≤
        ‖fullSheetPlane hc hc1 p f q - fullSheetPlane hc hc1 p f q'‖ := by
  obtain ⟨δ,hδ,H⟩ := physicalProjectedCoordinates_uniform_bilipschitz
  refine ⟨δ,hδ,?_⟩
  intro c hc hc1 p q q' f hq hq' h h' hf hd
  have hdiff := fullSheetPlane_error_sub hc hc1 p q q' f h h'
  rw [sub_sub_sub_comm,norm_sub_rev] at hdiff
  have hbase := (H hc hc1 p q q' hq hq').1
  linarith [norm_sub_norm_le (physicalProjectedCoordinates p q - physicalProjectedCoordinates p q')
    (fullSheetPlane hc hc1 p f q - fullSheetPlane hc hc1 p f q'),
    mul_le_mul_of_nonneg_right hf (norm_nonneg
      (cylinderPoleCoordinates p q - cylinderPoleCoordinates p q'))]

end SteklovLean.Realization.Finite.BridgeScale
