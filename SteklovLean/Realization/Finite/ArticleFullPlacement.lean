module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import SteklovLean.Realization.Finite.ArticlePregluingGraphPatch
public import SteklovLean.Realization.Finite.ArticleVerticalRims
public import SteklovLean.Realization.Finite.PhysicalRadiusFirstOrder

@[expose] public section

/-! Euclidean placement in the actual tangent and normal frame at a full centre. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)

variable {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (t θ : ℝ)

def fullAxes (c t θ : ℝ) : ExteriorAmbient →ₗ[ℝ] ExteriorAmbient where
  toFun X := (X.ofLp 0 / annulusRadius c t) • annulusTimeVector c t θ +
    (X.ofLp 1 / annulusRadius c t) • annulusAngleVector c t θ +
    X.ofLp 2 • annulusNormal t θ
  map_add' X Y := by
    simp only [PiLp.add_apply,add_div,add_smul]
    abel
  map_smul' a X := by
    simp only [PiLp.smul_apply,smul_eq_mul,mul_div_assoc,smul_add,smul_smul,RingHom.id_apply]

include hc hc1 in
theorem fullAxes_components (X : ExteriorAmbient) :
    inner ℝ (fullAxes c t θ X) (annulusTimeVector c t θ) = X.ofLp 0 * annulusRadius c t ∧
    inner ℝ (fullAxes c t θ X) (annulusAngleVector c t θ) = X.ofLp 1 * annulusRadius c t ∧
    inner ℝ (fullAxes c t θ X) (annulusNormal t θ) = X.ofLp 2 := by
  have hr := (annulusRadius_pos hc hc1 t).ne'
  have ha := annulus_metric_orthogonal hc hc1 t θ
  have ht := annulusNormal_inner_time hc hc1 t θ
  have hn := annulusNormal_inner_angle hc hc1 t θ
  have e : ∀ x y : ExteriorAmbient, inner ℝ x y = 0 → inner ℝ y x = 0 :=
    fun x y h => (real_inner_comm _ _).trans h
  simp only [fullAxes,LinearMap.coe_mk,AddHom.coe_mk,inner_add_left,real_inner_smul_left,
    annulus_time_metric hc hc1,annulus_angle_metric hc hc1,ha,ht,hn,e _ _ ha,e _ _ ht,e _ _ hn,
    annulusNormal_unit,mul_zero,add_zero,zero_add,mul_one]
  field_simp
  tauto

include hc hc1 in
theorem fullAxes_norm (X : ExteriorAmbient) : ‖fullAxes c t θ X‖ = ‖X‖ := by
  obtain ⟨h₀,h₁,h₂⟩ := fullAxes_components hc hc1 t θ X
  have hr := (annulusRadius_pos hc hc1 t).ne'
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
  change inner ℝ (fullAxes c t θ X) ((X.ofLp 0 / annulusRadius c t) • annulusTimeVector c t θ +
    (X.ofLp 1 / annulusRadius c t) • annulusAngleVector c t θ + X.ofLp 2 • annulusNormal t θ) = _
  rw [inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_smul_right,h₀,h₁,h₂]
  simp only [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_three,
    star_trivial]
  field_simp

def fullFrame (hc : 0 < c) (hc1 : c < 1) (t θ : ℝ) : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient :=
  let e : ExteriorAmbient →ₗᵢ[ℝ] ExteriorAmbient :=
    ⟨fullAxes c t θ,fullAxes_norm hc hc1 t θ⟩
  LinearIsometryEquiv.ofSurjective e ((LinearMap.injective_iff_surjective).mp e.injective)

variable (p : HalfCylinder (Real.artanh c))

def fullPlace (hc : 0 < c) (hc1 : c < 1) (p : HalfCylinder (Real.artanh c)) :
    ExteriorAmbient ≃ₜ ExteriorAmbient :=
  (fullFrame hc hc1 p.1 (Real.Angle.toReal p.2)).toHomeomorph.trans
    (Homeomorph.addLeft (annulusCylinderPosition c p))

theorem fullPlace_apply (X : ExteriorAmbient) :
    fullPlace hc hc1 p X = annulusCylinderPosition c p +
      fullAxes c p.1 (Real.Angle.toReal p.2) X := rfl

theorem fullPlace_dist (X : ExteriorAmbient) :
    dist (fullPlace hc hc1 p X) (annulusCylinderPosition c p) = ‖X‖ := by
  rw [dist_eq_norm,fullPlace_apply,add_sub_cancel_left,fullAxes_norm hc hc1]

theorem fullPlace_radius_sq (X : ExteriorAmbient) :
    fullHorizontalRadius p (fullPlace hc hc1 p X) ^ 2 = X.ofLp 0 ^ 2 + X.ofLp 1 ^ 2 := by
  rw [fullHorizontalRadius,fullPlace_apply,add_sub_cancel_left,physicalRadiusProjection_norm_sq hc hc1]
  obtain ⟨h₀,h₁,_⟩ := fullAxes_components hc hc1 p.1 (Real.Angle.toReal p.2) X
  rw [h₀,h₁]
  have hr := (annulusRadius_pos hc hc1 p.1).ne'
  field_simp

theorem fullPlace_graph_radius (f : ℝ × ℝ → ℝ) (y : ℝ × ℝ) :
    fullHorizontalRadius p (fullPlace hc hc1 p (articlePregluingVerticalGraphPoint f y)) =
      physicalRadiusFlatDisplacement y := by
  have hn : 0 ≤ fullHorizontalRadius p (fullPlace hc hc1 p
      (articlePregluingVerticalGraphPoint f y)) := norm_nonneg _
  apply (sq_eq_sq₀ hn (physicalRadiusFlatDisplacement_nonneg _)).mp
  rw [fullPlace_radius_sq,physicalRadiusFlatDisplacement_sq]
  simp [articlePregluingVerticalGraphPoint]

end SteklovLean.Realization.Finite.BridgeScale
