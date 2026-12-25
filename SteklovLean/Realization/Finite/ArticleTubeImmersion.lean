module

public import SteklovLean.Realization.Finite.AnnulusNormalChart
public import SteklovLean.Realization.Finite.ArticleAnnulusTubeGlobal

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The auxiliary normal tube of the critical annulus is an immersion on a tube
of relative size. Hence every small graph with a differentiable height is an
immersed surface, without a bound on the gradient of the height. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Finite.BridgeScale
open AnnulusGraph
private abbrev Plane := ℝ × ℝ
private abbrev Box := Plane × ℝ

/-- The normal tube of the annulus in lifted coordinates. -/
def tubeMap (c : ℝ) (z : (ℝ × ℝ) × ℝ) : ExteriorAmbient := endpoint (normalPhase c z.1,z.2)

/-- Regular points of the tube map. -/
def tubeRegular (c : ℝ) (z : (ℝ × ℝ) × ℝ) : Prop :=
  ContDiffAt ℝ 6 (tubeMap c) z ∧ Function.Injective (fderiv ℝ (tubeMap c) z)

variable {c : ℝ}

theorem annulus_frame_injective (hc : 0 < c) (hc1 : c < 1) {t θ a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    {D : (ℝ × ℝ) × ℝ →L[ℝ] ExteriorAmbient}
    (dt : D ((1,0),0) = a • annulusTimeVector c t θ)
    (da : D ((0,1),0) = b • annulusAngleVector c t θ)
    (dn : D ((0,0),1) = annulusNormal t θ) : Function.Injective D := by
  apply (injective_iff_map_eq_zero D).mpr
  rintro ⟨⟨x,y⟩,v⟩ hu
  rw [show (((x,y),v) : Box) = x • (((1,0),0) : Box) + y • (((0,1),0) : Box) +
    v • (((0,0),1) : Box) by ext <;> simp, map_add,map_add,map_smul,map_smul,map_smul,
    dt,da,dn] at hu
  have hr := (sq_pos_of_pos (annulusRadius_pos hc hc1 t)).ne'
  have hn' := congrArg (inner ℝ (annulusNormal t θ)) hu
  simp only [inner_add_right,real_inner_smul_right,annulusNormal_inner_time hc hc1,
    annulusNormal_inner_angle hc hc1,annulusNormal_unit,inner_zero_right,mul_zero,
    zero_add,mul_one] at hn'
  subst v
  rw [zero_smul,add_zero] at hu
  have hx := congrArg (inner ℝ (annulusTimeVector c t θ)) hu
  simp only [inner_add_right,real_inner_smul_right,annulus_time_metric hc hc1,
    annulus_metric_orthogonal hc hc1,inner_zero_right,mul_zero,add_zero] at hx
  have ex : x = 0 := by simpa [ha,hr] using hx
  subst x
  rw [zero_smul,zero_add] at hu
  have hy := congrArg (inner ℝ (annulusAngleVector c t θ)) hu
  rw [real_inner_smul_right,real_inner_smul_right,annulus_angle_metric hc hc1,inner_zero_right] at hy
  have ey : y = 0 := by simpa [hb,hr] using hy
  subst y
  rfl

theorem line_t (t θ s : ℝ) :
    HasDerivAt (fun x : ℝ => (((x,θ),s) : Box)) ((1,0),0) t :=
  ((hasDerivAt_id' t).prodMk (hasDerivAt_const _ _)).prodMk (hasDerivAt_const _ _)

theorem line_a (t θ s : ℝ) :
    HasDerivAt (fun x : ℝ => (((t,x),s) : Box)) ((0,1),0) θ :=
  ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' θ)).prodMk (hasDerivAt_const _ _)

theorem line_s (t θ s : ℝ) :
    HasDerivAt (fun x : ℝ => (((t,θ),x) : Box)) ((0,0),1) s :=
  (hasDerivAt_const _ _).prodMk (hasDerivAt_id' s)

/-- The zero section consists of regular points. -/
theorem tubeRegular_zero (hc : 0 < c) (hc1 : c < 1) {t : ℝ} (ht : Real.artanh c ≤ t) (θ : ℝ) :
    tubeRegular c ((t,θ),0) := by
  have hn : ‖annulusNormal t θ‖ = 1 := by
    have h := annulusNormal_unit t θ
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (annulusNormal t θ)]
  obtain ⟨hs,h₀,hd⟩ := tube_endpoint_germ
    (annulusPosition_norm_ge_one_of_boundary hc hc1 ht (θ := θ)) hn
  have hphase := global_phase_smooth c (t,θ)
  have hf : ContDiffAt ℝ 6 (tubeMap c) ((t,θ),0) := by
    have he : ContDiffAt ℝ ∞ endpoint
        ((fun x : Box => (normalPhase c x.1,x.2)) ((t,θ),0)) := hs
    have h1 : ContDiffAt ℝ ∞ (fun x : Box => normalPhase c x.1) ((t,θ),0) :=
      ContDiffAt.comp (g := normalPhase c) (f := fun x : Box => x.1) ((t,θ),0) hphase
        contDiffAt_fst
    exact (he.comp ((t,θ),0) (h1.prodMk contDiffAt_snd)).of_le (by simp)
  refine ⟨hf,?_⟩
  have hD := (hf.differentiableAt (by norm_num)).hasFDerivAt
  have hz : ∀ᶠ w : Plane in 𝓝 (t,θ), tubeMap c (w,0) = annulusPosition c w.1 w.2 :=
    hphase.continuousAt.eventually h₀
  apply annulus_frame_injective hc hc1 (t := t) (θ := θ) one_ne_zero one_ne_zero
  · rw [one_smul]
    apply (hD.comp_hasDerivAt (f := fun x => (((x,θ),0) : Box)) t (line_t t θ 0)).unique
    apply (annulus_time_derivative c t θ).congr_of_eventuallyEq
    exact (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually hz
  · rw [one_smul]
    apply (hD.comp_hasDerivAt (f := fun x => (((t,x),0) : Box)) θ (line_a t θ 0)).unique
    apply (annulus_angle_derivative c t θ).congr_of_eventuallyEq
    exact (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hz
  · exact (hD.comp_hasDerivAt (f := fun x => (((t,θ),x) : Box)) 0 (line_s t θ 0)).unique hd


/-- Rotation invariance. -/
theorem tubeRegular_angle {t θ θ' s : ℝ} (e : (θ : Real.Angle) = θ')
    (h : tubeRegular c ((t,θ),s)) : tubeRegular c ((t,θ'),s) := by
  let S : Box → Box := fun z => z + ((0,θ-θ'),0)
  have hS : tubeMap c ∘ S = tubeMap c := by
    funext z
    have he : ((z.1.2+(θ-θ') : ℝ) : Real.Angle) = z.1.2 := by
      rw [Real.Angle.coe_add,Real.Angle.coe_sub,e,sub_self,add_zero]
    have h1 : Real.cos (z.1.2+(θ-θ')) = Real.cos z.1.2 := by
      rw [← Real.Angle.cos_coe,he,Real.Angle.cos_coe]
    have h2 : Real.sin (z.1.2+(θ-θ')) = Real.sin z.1.2 := by
      rw [← Real.Angle.sin_coe,he,Real.Angle.sin_coe]
    simp [S,tubeMap,normalPhase,annulusPosition,annulusCoordinates,annulusNormal,h1,h2]
  have hs : S ((t,θ'),s) = ((t,θ),s) := by simp [S]
  have dS : HasFDerivAt S (ContinuousLinearMap.id ℝ Box) ((t,θ'),s) :=
    (hasFDerivAt_id _).add_const _
  rw [← hs] at h
  refine ⟨?_,?_⟩
  · rw [← hS]
    exact h.1.comp _ (by unfold S; fun_prop)
  · have hd := (h.1.differentiableAt (by norm_num)).hasFDerivAt.comp _ dS
    rw [hS] at hd
    rw [hd.fderiv]
    exact h.2

/-- Points far out are regular on a tube of relative size. -/
theorem tubeRegular_far (hc : 0 < c) (hc1 : c < 1) (hn4 : 1/4 ≤ neckScale c) {t θ s : ℝ} (ht : Real.artanh c ≤ t)
    (hf : 4 < ‖annulusPosition c t θ‖)
    (hs : |s| ≤ 1/32 * ‖annulusPosition c t θ‖) : tubeRegular c ((t,θ),s) := by
  let z : Box := ((t,θ),s)
  have unit (t θ : ℝ) : ‖annulusNormal t θ‖ = 1 := by
    have h := annulusNormal_unit t θ
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (annulusNormal t θ)]
  have hP : ContDiff ℝ ∞ (fun x : Box => normalPhase c x.1) := contDiff_iff_contDiffAt.mpr
    fun x => ContDiffAt.comp (g := normalPhase c) (f := fun x : Box => x.1) x
      (global_phase_smooth _ _) contDiffAt_fst
  let G : Box → ExteriorAmbient := fun x =>
    (normalPhase c x.1).1 + x.2 • (normalPhase c x.1).2
  have hG : ContDiff ℝ ∞ G := (contDiff_fst.comp hP).add (contDiff_snd.smul (contDiff_snd.comp hP))
  have eq : tubeMap c =ᶠ[𝓝 z] G := by
    have k1 : Continuous fun x : Box => 3+2*|x.2| * ‖(normalPhase c x.1).2‖ := by
      have := hP.continuous.snd
      fun_prop
    have k2 : Continuous fun x : Box => ‖(normalPhase c x.1).1‖ := hP.continuous.fst.norm
    have h0 : 3+2*|z.2| * ‖(normalPhase c z.1).2‖ < ‖(normalPhase c z.1).1‖ := by
      change 3+2*|s| * ‖annulusNormal t θ‖ < ‖annulusPosition c t θ‖
      rw [unit]
      linarith
    filter_upwards [k1.continuousAt.eventually_lt k2.continuousAt h0] with x hx
    exact (relative_flat hx).1
  have reg : ContDiffAt ℝ ∞ (tubeMap c) z := hG.contDiffAt.congr_of_eventuallyEq eq
  refine ⟨reg.of_le (by simp),?_⟩
  change Function.Injective (fderiv ℝ (tubeMap c) z)
  rw [eq.fderiv_eq]
  have hD := (hG.differentiable (by simp) z).hasFDerivAt
  let κ := neckScale c / annulusRadius c t^2
  have small : |s*κ| < 1 := by
    let q : FraserSargentProperEmbedding.HalfCylinder (Real.artanh c) :=
      (⟨t,ht⟩,(θ : AddCircle (2*Real.pi)))
    have hq : annulusCylinderPosition c q = annulusPosition c t θ :=
      annulusCylinderPosition_coe _ _ _
    have h := (annulusTube_far hc hc1 hn4 q s (by rw [hq]; exact hs) (by rw [hq]; exact hf)).2
    change |s / Real.cosh t| < 1/2 * annulusRadius c t at h
    have hr := annulusRadius_pos hc hc1 t
    have hn := neckScale_pos hc hc1
    have hc := Real.cosh_pos t
    have e : s*κ = s / Real.cosh t / annulusRadius c t := by
      unfold κ annulusRadius
      field_simp
    rw [e,abs_div,abs_of_pos hr,div_lt_one hr]
    linarith
  obtain ⟨s1,s2⟩ := abs_lt.mp small
  apply annulus_frame_injective hc hc1 (t := t) (θ := θ) (a := 1+s*κ) (b := 1-s*κ)
    (by linarith) (by linarith)
  · apply (hD.comp_hasDerivAt (f := fun x => (((x,θ),s) : Box)) t (line_t t θ s)).unique
    have h := (annulus_time_derivative c t θ).add
      ((annulusNormal_time_derivative t θ).const_smul s)
    rw [annulusNormalTime_shape c hc hc1,smul_smul] at h
    rw [add_smul,one_smul]
    exact h
  · apply (hD.comp_hasDerivAt (f := fun x => (((t,x),s) : Box)) θ (line_a t θ s)).unique
    have h := (annulus_angle_derivative c t θ).add
      ((annulusNormal_angle_derivative t θ).const_smul s)
    rw [annulusNormalAngle_shape c hc hc1,smul_smul,mul_neg] at h
    rw [sub_smul,one_smul,sub_eq_add_neg,← neg_smul]
    exact h
  · apply (hD.comp_hasDerivAt (f := fun x => (((t,θ),x) : Box)) s (line_s t θ s)).unique
    have h := ((hasDerivAt_id' s).smul_const (annulusNormal t θ)).const_add
      (annulusPosition c t θ)
    rw [one_smul] at h
    exact h

/-- Joint regularity in the parameter of the annulus and the lifted coordinates. -/
def jointRegular (w : ℝ × Box) : Prop :=
  ContDiffAt ℝ 6 (fun w : ℝ × Box => tubeMap w.1 w.2) w ∧
    Function.Injective ((fderiv ℝ (fun w : ℝ × Box => tubeMap w.1 w.2) w).comp
      (ContinuousLinearMap.inr ℝ ℝ Box))

theorem joint_slice {w : ℝ × Box}
    (h : ContDiffAt ℝ 6 (fun w : ℝ × Box => tubeMap w.1 w.2) w) :
    fderiv ℝ (tubeMap w.1) w.2 = (fderiv ℝ (fun w : ℝ × Box => tubeMap w.1 w.2) w).comp
      (ContinuousLinearMap.inr ℝ ℝ Box) := by
  have h1 := (h.differentiableAt (by norm_num)).hasFDerivAt
  exact (HasFDerivAt.comp (g := fun w : ℝ × Box => tubeMap w.1 w.2) (f := fun z : Box => (w.1,z))
    w.2 h1 (hasFDerivAt_prodMk_right w.1 w.2)).fderiv

theorem jointRegular.tube {w : ℝ × Box} (h : jointRegular w) : tubeRegular w.1 w.2 := by
  refine ⟨ContDiffAt.comp (g := fun w : ℝ × Box => tubeMap w.1 w.2) (f := fun z : Box => (w.1,z))
    w.2 h.1 (by fun_prop),?_⟩
  rw [joint_slice h.1]
  exact h.2

theorem jointRegular_nhds {w : ℝ × Box} (h : jointRegular w) :
    ∀ᶠ y in 𝓝 w, jointRegular y := by
  obtain ⟨h1,h2⟩ := h
  let D : ℝ × Box → Box →L[ℝ] ExteriorAmbient := fun w =>
    (fderiv ℝ (fun w : ℝ × Box => tubeMap w.1 w.2) w).comp (ContinuousLinearMap.inr ℝ ℝ Box)
  have hsur : Function.Surjective (D w) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (D w).toLinearMap) (by simp [ExteriorAmbient,Module.finrank_prod])).mp h2
  let L := ContinuousLinearEquiv.ofBijective (D w) (LinearMap.ker_eq_bot.mpr h2)
    (LinearMap.range_eq_top.mpr hsur)
  have hL : (L : Box →L[ℝ] ExteriorAmbient) = D w := ContinuousLinearMap.ext fun _ => rfl
  have hc : ContinuousAt D w :=
    (h1.continuousAt_fderiv (by norm_num)).clm_comp continuousAt_const
  have hm := L.nhds
  rw [hL] at hm
  filter_upwards [h1.eventually (by simp),hc.eventually hm] with y a b
  obtain ⟨e,he⟩ := b
  refine ⟨a,?_⟩
  change Function.Injective (D y)
  rw [← he]
  exact e.injective

theorem jointRegular_zero (hc : 0 < c) (hc1 : c < 1) {t : ℝ} (ht : Real.artanh c ≤ t)
    (θ : ℝ) : jointRegular (c,((t,θ),0)) := by
  have hn : ‖annulusNormal t θ‖ = 1 := by
    have h := annulusNormal_unit t θ
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (annulusNormal t θ)]
  obtain ⟨hs,_,_⟩ := tube_endpoint_germ
    (annulusPosition_norm_ge_one_of_boundary hc hc1 ht (θ := θ)) hn
  have hart : ContDiffAt ℝ ∞ (fun w : ℝ × Box => Real.artanh w.1) (c,((t,θ),0)) := by
    have hrat : (1+c)/(1-c) ≠ 0 := by apply div_ne_zero <;> linarith
    have h1 : 0 < 1-c := by linarith
    have hpos : 0 < (1+c)/(1-c) := by positivity
    unfold Real.artanh
    apply ContDiffAt.log
    · exact ((show ContDiffAt ℝ ∞ (fun w : ℝ × Box => (1+w.1)/(1-w.1)) (c,((t,θ),0)) by
          apply ContDiffAt.div <;> try fun_prop
          exact h1.ne').sqrt hrat)
    · exact (Real.sqrt_pos.2 hpos).ne'
  have hsq : ContDiffAt ℝ ∞ (fun w : ℝ × Box => Real.sqrt (1-w.1^2)) (c,((t,θ),0)) :=
    (show ContDiffAt ℝ ∞ (fun w : ℝ × Box => 1-w.1^2) (c,((t,θ),0)) by fun_prop).sqrt
      (show 1-c^2 ≠ 0 by nlinarith)
  have hA : ContDiffAt ℝ ∞ (fun w : ℝ × Box => annulusPosition w.1 w.2.1.1 w.2.1.2)
      (c,((t,θ),0)) := by
    dsimp [annulusPosition,annulusCoordinates,annulusRadius,annulusHeight,neckScale]
    apply (contDiffAt_piLp 2).2
    intro i
    fin_cases i <;> simp <;> fun_prop
  have hN : ContDiffAt ℝ ∞ (fun w : ℝ × Box => annulusNormal w.2.1.1 w.2.1.2)
      (c,((t,θ),0)) :=
    contDiffAt_snd.comp (c,((t,θ),0)) (ContDiffAt.comp (g := normalPhase c)
      (f := fun w : ℝ × Box => w.2.1) (c,((t,θ),0)) (global_phase_smooth c (t,θ)) (by fun_prop))
  have hf : ContDiffAt ℝ 6 (fun w : ℝ × Box => tubeMap w.1 w.2) (c,((t,θ),0)) := by
    have hz : ContDiffAt ℝ ∞ (fun w : ℝ × Box => w.2.2) (c,((t,θ),0)) := by fun_prop
    exact (ContDiffAt.comp (g := endpoint) (f := fun w : ℝ × Box =>
      ((annulusPosition w.1 w.2.1.1 w.2.1.2,annulusNormal w.2.1.1 w.2.1.2),w.2.2))
      (c,((t,θ),0)) hs ((hA.prodMk hN).prodMk hz)).of_le (by simp)
  refine ⟨hf,?_⟩
  rw [← joint_slice hf]
  exact (tubeRegular_zero hc hc1 ht θ).2

theorem neckScale_window (h1 : 1/2 ≤ c) (h2 : c ≤ 4/5) : 1/4 ≤ neckScale c := by
  have hh : 1/2 ≤ Real.sqrt (1-c^2) := Real.le_sqrt_of_sq_le (by nlinarith)
  unfold neckScale
  nlinarith

/-- The tube map is an immersion on a tube of relative size, uniformly in the
parameter of the annulus. -/
theorem tubeRegular_wide : ∃ ε : ℝ, 0 < ε ∧ ∀ c : ℝ, 1/2 ≤ c → c ≤ 4/5 →
    ∀ t θ s : ℝ, Real.artanh c ≤ t →
    |s| ≤ ε * ‖annulusPosition c t θ‖ → tubeRegular c ((t,θ),s) := by
  let K₀ : Set (ℝ × Plane) := Icc (1/2) (4/5) ×ˢ (Icc 0 32 ×ˢ Icc (-Real.pi) Real.pi)
  let g : ℝ × Plane → ℝ × Box := fun x => (x.1,((Real.artanh x.1+x.2.1,x.2.2),0))
  have hg : ContinuousOn g K₀ := by
    intro x hx
    have h1 := (article_artanh_hasDerivAt (c := x.1) (by linarith [hx.1.1])
      (by linarith [hx.1.2])).continuousAt
    have h2 : ContinuousAt (fun x : ℝ × Plane => Real.artanh x.1) x :=
      ContinuousAt.comp (g := Real.artanh) (f := fun x : ℝ × Plane => x.1) h1 continuousAt_fst
    have h3 : ContinuousAt g x := by unfold g; fun_prop
    exact h3.continuousWithinAt
  have hK : IsCompact (g '' K₀) :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image_of_continuousOn hg
  have sub : g '' K₀ ⊆ interior {w | jointRegular w} := by
    rintro _ ⟨x,hx,rfl⟩
    exact mem_interior_iff_mem_nhds.mpr (jointRegular_nhds (jointRegular_zero
      (by linarith [hx.1.1]) (by linarith [hx.1.2]) (by linarith [hx.2.1.1]) _))
  obtain ⟨η,hη,H⟩ := hK.exists_thickening_subset_open isOpen_interior sub
  refine ⟨min (1/32) (η/8),by positivity,fun c h1 h2 t θ s ht hs => ?_⟩
  have hc : 0 < c := by linarith
  have hc1 : c < 1 := by linarith
  have hn4 := neckScale_window h1 h2
  rcases lt_or_ge 4 ‖annulusPosition c t θ‖ with hf | hf
  · exact tubeRegular_far hc hc1 hn4 ht hf (hs.trans (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (norm_nonneg _)))
  have small : |s| < η := by
    have h1 := hs.trans (mul_le_mul (min_le_right (1/32) (η/8)) hf (norm_nonneg _) (by positivity))
    linarith
  have hT : t-Real.artanh c ≤ 32 := by
    let q : FraserSargentProperEmbedding.HalfCylinder (Real.artanh c) :=
      (⟨t,ht⟩,(θ : AddCircle (2*Real.pi)))
    have h := cylinder_height_bound hc hc1 hn4 q
    rw [show annulusCylinderPosition c q = annulusPosition c t θ from
      annulusCylinderPosition_coe _ _ _] at h
    change 1+(t-Real.artanh c)^2/16 ≤ _ at h
    nlinarith [norm_nonneg (annulusPosition c t θ)]
  refine tubeRegular_angle (θ := (θ : Real.Angle).toReal) (Real.Angle.coe_toReal _) ?_
  have mem : ((c,((t,(θ : Real.Angle).toReal),s)) : ℝ × Box) ∈ {w | jointRegular w} := by
    refine interior_subset (H (mem_thickening_iff.mpr
      ⟨g (c,(t-Real.artanh c,(θ : Real.Angle).toReal)),
        ⟨_,⟨⟨h1,h2⟩,⟨⟨sub_nonneg.mpr ht,hT⟩,abs_le.mp
          (show |(θ : Real.Angle).toReal| ≤ Real.pi from Real.Angle.abs_toReal_le_pi _)⟩⟩,rfl⟩,?_⟩))
    simpa [g,Prod.dist_eq,hη] using small
  exact jointRegular.tube mem

/-- A graph in the tube with a differentiable height is immersed. -/
theorem tube_graph_immersion {G : ℝ × ℝ → ℝ} {y : ℝ × ℝ} (h : tubeRegular c (y,G y))
    (hG : ContDiffAt ℝ 6 G y) :
    ContDiffAt ℝ 6 (fun x => tubeMap c (x,G x)) y ∧
      Function.Injective (fderiv ℝ (fun x => tubeMap c (x,G x)) y) := by
  have hg : ContDiffAt ℝ 6 (fun x : Plane => (x,G x)) y := contDiffAt_id.prodMk hG
  have h1 : ContDiffAt ℝ 6 (tubeMap c) ((fun x : Plane => (x,G x)) y) := h.1
  refine ⟨ContDiffAt.comp (g := (tubeMap c)) (f := fun x : Plane => (x,G x)) y h1 hg,?_⟩
  have d := HasFDerivAt.comp (g := (tubeMap c)) (f := fun x : Plane => (x,G x)) y (h1.differentiableAt (by norm_num)).hasFDerivAt
    ((hasFDerivAt_id y).prodMk (hG.differentiableAt (by norm_num)).hasFDerivAt)
  have e : fderiv ℝ (fun x => tubeMap c (x,G x)) y = _ := d.fderiv
  rw [e]
  refine h.2.comp fun v w hvw => ?_
  exact congrArg Prod.fst hvw

end SteklovLean.Realization.Finite.BridgeScale
