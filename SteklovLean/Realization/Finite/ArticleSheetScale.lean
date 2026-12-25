module

public import SteklovLean.Realization.Finite.ArticleFullSheetProjection
public import SteklovLean.Realization.Finite.ArticleSheetNormal
public import SteklovLean.Realization.Finite.ArticleSurfaceFunction

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The scale `λ(t)` on a sheet is a regular function on the surface, and near a centre
the horizontal radius of a sheet point is comparable to its distance to the centre. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Finite.BridgeScale
private abbrev Plane := ℝ × ℝ
open FraserSargentProperEmbedding (HalfCylinder)
variable {c : ℝ}

/-- On an embedded part of a sheet a smooth function of the parameter `t` is regular. -/
theorem sheet_function_scale {g : ℝ → ℝ} (gs : ContDiff ℝ ∞ g) (gp : ∀ t, Real.artanh c ≤ t → 0 < g t) {f : HalfCylinder (Real.artanh c) → ℝ}
    {K : Set (HalfCylinder (Real.artanh c))} (emb : IsEmbedding (K.domRestrict (outerSheet c f)))
    (reg : ∀ q ∈ K, ∃ Φ, sheetExt f (cylinderLift q q) Φ ∧
      Function.Injective (fderiv ℝ Φ (cylinderLift q q))) :
    ∃ l : ExteriorAmbient → ℝ, (∀ q ∈ K, l (outerSheet c f q) = g q.1) ∧
      ∀ X ∈ outerSheet c f '' K, surfaceRegularAt ∞ (outerSheet c f '' K) l X ∧ 0 < l X := by
  let E := outerSheet c f
  let n : HalfCylinder (Real.artanh c) → ℝ := fun q => g q.1
  let l := Function.extend (K.domRestrict E) (K.domRestrict n) (fun _ => 0)
  have val (q) (hq : q ∈ K) : l (E q) = n q := emb.injective.extend_apply _ _ (⟨q,hq⟩ : K)
  refine ⟨l,val,?_⟩
  rintro _ ⟨q₀,hq,rfl⟩
  refine ⟨?_,by rw [val q₀ hq]; exact gp _ q₀.1.property⟩
  obtain ⟨Φ,h,inj⟩ := reg q₀ hq
  let y := cylinderLift q₀ q₀
  let D : Set Plane := {z | ∃ h : Real.artanh c ≤ z.1,
    ((⟨z.1,h⟩,(z.2 : AddCircle (2*Real.pi))) : HalfCylinder (Real.artanh c)) ∈ K}
  have lim : Tendsto (cylinderLift q₀) (𝓝 q₀) (𝓝 y) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp_rw [y,cylinderLift_dist]
    exact tendsto_iff_dist_tendsto_zero.mp tendsto_id
  have e0 : Φ y = E q₀ := by
    have h1 := h.extends_.self_of_nhds q₀.1.property
    rw [← h1]
    exact congrArg E (cylinderLift_coe q₀ q₀)
  have lt : Tendsto (fun q : K => cylinderLift q₀ q.val) (𝓝 ⟨q₀,hq⟩) (𝓝[D] y) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun q => ⟨q.val.1.property,?_⟩⟩
    · exact lim.comp (continuous_subtype_val.continuousAt (x := (⟨q₀,hq⟩ : K)))
    · rw [cylinderLift_coe]
      exact q.property
  have rg : range (K.domRestrict E) = E '' K := range_domRestrict _ _
  have nb : 𝓝[E '' K] (Φ y) ≤ map Φ (𝓝[D] y) := by
    rw [e0]
    refine patch_nhds_le (G := K.domRestrict E) (q := ⟨q₀,hq⟩) emb.isInducing lt ?_ ?_
    · have h1 := (lt.mono_right nhdsWithin_le_nhds).eventually h.extends_
      filter_upwards [h1] with q hq'
      rw [← hq' q.val.1.property]
      exact congrArg E (cylinderLift_coe q₀ q.val)
    · rw [rg]
      exact self_mem_nhdsWithin
  have res : surfaceRegularAt ∞ (E '' K) l (Φ y) := by
    refine surfaceRegularAt.of_parameters (D := D) (φ := fun z => g z.1)
      (by simp) h.smooth_top inj ?_ nb ?_
    · exact gs.contDiffAt.comp _ contDiffAt_fst
    · filter_upwards [h.extends_.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z h1 h2
      obtain ⟨h3,h4⟩ := h2
      rw [← h1 h3]
      exact val _ h4
  rw [e0] at res
  exact res

/-- On an embedded part of a sheet the function `λ(t)` of the parameter is regular. -/
theorem sheet_parameter_scale (hc : 0 < c) (hc1 : c < 1) {f : HalfCylinder (Real.artanh c) → ℝ}
    {K : Set (HalfCylinder (Real.artanh c))} (emb : IsEmbedding (K.domRestrict (outerSheet c f)))
    (reg : ∀ q ∈ K, ∃ Φ, sheetExt f (cylinderLift q q) Φ ∧
      Function.Injective (fderiv ℝ Φ (cylinderLift q q))) :
    ∃ l : ExteriorAmbient → ℝ, (∀ q ∈ K, l (outerSheet c f q) = annulusRadius c q.1) ∧
      ∀ X ∈ outerSheet c f '' K, surfaceRegularAt ∞ (outerSheet c f '' K) l X ∧ 0 < l X :=
  sheet_function_scale (contDiff_const.mul Real.contDiff_cosh) (fun t _ => annulusRadius_pos hc hc1 t) emb reg

theorem pole_normal (p : HalfCylinder (Real.artanh c)) :
    articleAnnulusCylinderNormal c p = annulusNormal p.1 (Real.Angle.toReal p.2) := by
  rw [fullNormal_lift p p,cylinderPoleCoordinates_self]
  simp

/-- The vertical part of a chord of the catenoid is quadratic in the chord. -/
theorem chord_normal_quadratic (hc : 0 < c) (hc1 : c < 1) (hn : 1/4 ≤ neckScale c)
    (p q : HalfCylinder (Real.artanh c)) (h : centreDistance p q ≤ 1/8) :
    |inner ℝ (annulusCylinderPosition c q - annulusCylinderPosition c p)
      (articleAnnulusCylinderNormal c p)| ≤ 512*centreDistance p q^2 := by
  let s := (q.1 : ℝ)-p.1
  let A := angleChord (q.2-p.2)
  let n := neckScale c
  let D := centreDistance p q
  have hA : 0 ≤ A := norm_nonneg _
  have hD : 0 ≤ D := dist_nonneg
  have hsum : |s|+A ≤ 8*D := ambient_chord_lower hn p q
  have hs1 : |s| ≤ 1 := by
    change D ≤ _ at h
    linarith
  have hn0 : 0 < n := by unfold n; linarith
  have hn1 : n ≤ 1 := by
    unfold n neckScale
    have h1 : Real.sqrt (1-c^2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
    exact mul_le_one₀ hc1.le (Real.sqrt_nonneg _) h1
  have hcosh := Real.cosh_pos (p.1 : ℝ)
  have key : inner ℝ (annulusCylinderPosition c q - annulusCylinderPosition c p)
      (articleAnnulusCylinderNormal c p) =
      n*(1-Real.cosh s - Real.tanh p.1*(Real.sinh s-s) +
        A^2/2*(Real.cosh s+Real.tanh p.1*Real.sinh s)) := by
    have hq : (q.1 : ℝ) = p.1+s := by simp [s]
    have hcos : Real.Angle.cos q.2*Real.Angle.cos p.2+Real.Angle.sin q.2*Real.Angle.sin p.2 =
        1-A^2/2 := by
      have h1 := chord_sq_cos (q.2-p.2)
      have h2 : Real.Angle.cos ((q.2 : Real.Angle)-p.2) =
          Real.Angle.cos q.2*Real.Angle.cos p.2+Real.Angle.sin q.2*Real.Angle.sin p.2 := by
        rw [sub_eq_add_neg,Real.Angle.cos_add,Real.Angle.cos_neg,Real.Angle.sin_neg]
        ring
      rw [← h2]
      change A^2 = _ at h1
      linarith
    have hp := Real.Angle.cos_sq_add_sin_sq (p.2 : Real.Angle)
    rw [pole_normal,cylinder_position_components,cylinder_position_components]
    unfold annulusNormal annulusRadius annulusHeight
    rw [hq,Real.cosh_add,Real.tanh_eq_sinh_div_cosh]
    simp only [PiLp.inner_apply,Fin.sum_univ_succ,Real.Angle.cos_toReal,Real.Angle.sin_toReal]
    simp
    field_simp
    linear_combination (-(2*neckScale c*(Real.cosh p.1*Real.cosh s+Real.sinh p.1*Real.sinh s)))*hcos +
      2*neckScale c*Real.cosh p.1*hp
  have e1 := Real.abs_exp_sub_one_sub_id_le hs1
  have e2 := Real.abs_exp_sub_one_sub_id_le (x := -s) (by rwa [abs_neg])
  rw [neg_sq] at e2
  obtain ⟨a1,a2⟩ := abs_le.mp e1
  obtain ⟨b1,b2⟩ := abs_le.mp e2
  have s2 : s^2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg s]
  have c1 : |1-Real.cosh s| ≤ s^2 := by
    rw [Real.cosh_eq,abs_le]
    constructor <;> linarith
  have c2 : |Real.sinh s-s| ≤ s^2 := by
    rw [Real.sinh_eq,abs_le]
    constructor <;> linarith
  have t1 : |Real.tanh p.1| ≤ 1 := (Real.abs_tanh_lt_one _).le
  have c3 : |Real.cosh s+Real.tanh p.1*Real.sinh s| ≤ 4 := by
    have h1 : |Real.sinh s| ≤ 2 := by
      have := abs_sub_abs_le_abs_sub (Real.sinh s) s
      linarith
    have h2 : |Real.cosh s| ≤ 2 := by
      have := abs_sub_abs_le_abs_sub (Real.cosh s) 1
      rw [abs_sub_comm,abs_one] at this
      linarith
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have := mul_le_mul t1 h1 (abs_nonneg _) zero_le_one
    linarith
  rw [key,abs_mul,abs_of_pos hn0]
  have big : |1-Real.cosh s - Real.tanh p.1*(Real.sinh s-s) +
      A^2/2*(Real.cosh s+Real.tanh p.1*Real.sinh s)| ≤ 2*s^2+2*A^2 := by
    refine (abs_add_le _ _).trans ?_
    have h1 := abs_sub (1-Real.cosh s) (Real.tanh p.1*(Real.sinh s-s))
    rw [abs_mul (Real.tanh _)] at h1
    have h2 := mul_le_mul t1 c2 (abs_nonneg _) zero_le_one
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ A^2/2)]
    have h3 := mul_le_mul_of_nonneg_left c3 (by positivity : 0 ≤ A^2/2)
    linarith
  have h4 : 2*s^2+2*A^2 ≤ 512*D^2 := by
    rw [← sq_abs s]
    nlinarith [mul_nonneg (abs_nonneg s) hA,abs_nonneg s,
      mul_le_mul hsum hsum (by positivity) (by positivity)]
  calc _ ≤ 1*|_| := mul_le_mul_of_nonneg_right hn1 (abs_nonneg _)
    _ ≤ _ := by rw [one_mul]; exact big.trans h4

/-- The horizontal radius and the height over the tangent plane of a full centre. -/
theorem fullHorizontal_pythagoras (hc : 0 < c) (hc1 : c < 1) (p : HalfCylinder (Real.artanh c))
    (Z : ExteriorAmbient) :
    fullHorizontalRadius p Z^2 + (inner ℝ (Z-annulusCylinderPosition c p)
      (articleAnnulusCylinderNormal c p))^2 = ‖Z-annulusCylinderPosition c p‖^2 := by
  obtain ⟨Y,rfl⟩ := (fullPlace hc hc1 p).surjective Z
  have h := (fullAxes_components hc hc1 p.1 (Real.Angle.toReal p.2) Y).2.2
  rw [fullPlace_radius_sq,← dist_eq_norm,fullPlace_dist,fullPlace_apply,add_sub_cancel_left,
    pole_normal,h,sphereChart_norm_sq_coords]

/-- Near a full centre the horizontal radius of a point close to the catenoid is
comparable to the distance to the centre. -/
theorem fullHorizontal_comparison (hc : 0 < c) (hc1 : c < 1) (hn : 1/4 ≤ neckScale c)
    (p q : HalfCylinder (Real.artanh c)) (h : centreDistance p q ≤ 1/1024) {Z : ExteriorAmbient}
    (hZ : ‖Z-annulusCylinderPosition c q‖ ≤ centreDistance p q/4) :
    ‖Z-annulusCylinderPosition c p‖/8 ≤ fullHorizontalRadius p Z ∧
      fullHorizontalRadius p Z ≤ ‖Z-annulusCylinderPosition c p‖ ∧
      3/4*centreDistance p q ≤ ‖Z-annulusCylinderPosition c p‖ := by
  let D := centreDistance p q
  have hD : 0 ≤ D := dist_nonneg
  have eD : ‖annulusCylinderPosition c q-annulusCylinderPosition c p‖ = D := by
    rw [← dist_eq_norm,dist_comm]
    rfl
  have h1 := fullHorizontal_pythagoras hc hc1 p (annulusCylinderPosition c q)
  have h2 := chord_normal_quadratic hc hc1 hn p q (h.trans (by norm_num))
  change |_| ≤ 512*D^2 at h2
  change D ≤ 1/1024 at h
  have h3 : 512*D^2 ≤ D/2 := by nlinarith
  have h4 := sq_le_sq' (by linarith [(abs_le.mp (h2.trans h3)).1]) (abs_le.mp (h2.trans h3)).2
  rw [eD] at h1
  have hr : 0 ≤ fullHorizontalRadius p (annulusCylinderPosition c q) := norm_nonneg _
  have h5 : 3/4*D ≤ fullHorizontalRadius p (annulusCylinderPosition c q) := by
    apply (sq_le_sq₀ (by positivity) hr).mp
    nlinarith [sq_nonneg D]
  have h6 := fullHorizontalRadius_lipschitz p (annulusCylinderPosition c q) Z
  rw [norm_sub_rev] at h6
  have hZ' : ‖Z-annulusCylinderPosition c q‖ ≤ D/4 := hZ
  have h7 : ‖Z-annulusCylinderPosition c p‖ ≤ 5/4*D := by
    have := norm_sub_le_norm_sub_add_norm_sub Z (annulusCylinderPosition c q)
      (annulusCylinderPosition c p)
    linarith
  have h8 : 3/4*D ≤ ‖Z-annulusCylinderPosition c p‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub (annulusCylinderPosition c q) Z
      (annulusCylinderPosition c p)
    rw [norm_sub_rev _ Z] at this
    linarith
  refine ⟨by linarith,?_,h8⟩
  have h9 := fullHorizontal_pythagoras hc hc1 p Z
  have h10 : 0 ≤ fullHorizontalRadius p Z := norm_nonneg _
  refine (sq_le_sq₀ h10 (norm_nonneg _)).mp ?_
  rw [← h9]
  exact le_add_of_nonneg_right (sq_nonneg _)

end SteklovLean.Realization.Finite.BridgeScale
