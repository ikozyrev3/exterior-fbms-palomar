module

public import SteklovLean.Realization.Finite.AnnulusBoundaryGeometry
public import SteklovLean.Realization.Finite.InitialFullMiddle
public import SteklovLean.Realization.Finite.InitialHalfOuter

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The outer matching annulus at a full centre: the data of the normal graph

In the orthonormal frame at a full centre the critical annulus is the graph of the middle function `B`.
Its unit normal is the upward normal of this graph, and the vertical gap corresponds to the doubling
field itself on the annulus.
-/

noncomputable section
open Set Filter Metric Function Manifold
open scoped Topology ContDiff Manifold
namespace SteklovLean.Realization.Finite.InitialError
open BridgeScale ScaledHolder MazetMendesHalfCylinder
open FraserSargentProperEmbedding (HalfCylinder)
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
private abbrev Plane := ℝ × ℝ
local notation "EPlane" => EuclideanSpace ℝ (Fin 2)

variable {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (p : HalfCylinder (Real.artanh c))

/-- The frame at a full centre used for the placement of the full bridge. -/
def fullFrameAt (hc : 0 < c) (hc1 : c < 1) (p : HalfCylinder (Real.artanh c)) : AuxGraph.Frame :=
  (annulusCylinderPosition c p,
    ((fullFrame hc hc1 p.1 (Real.Angle.toReal p.2)).toContinuousLinearEquiv :
      ExteriorAmbient →L[ℝ] ExteriorAmbient),
    ((fullFrame hc hc1 p.1 (Real.Angle.toReal p.2)).symm.toContinuousLinearEquiv :
      ExteriorAmbient →L[ℝ] ExteriorAmbient))

theorem fullFrameAt_centre : AuxGraph.Centre false (fullFrameAt hc hc1 p) where
  left Y := (fullFrame hc hc1 p.1 (Real.Angle.toReal p.2)).symm_apply_apply Y
  right X := (fullFrame hc hc1 p.1 (Real.Angle.toReal p.2)).apply_symm_apply X
  norm Y := (fullFrame hc hc1 p.1 (Real.Angle.toReal p.2)).norm_map Y
  outside := annulusCylinderPosition_exterior hc hc1 p
  edge h := by simp at h

include hc hc1 in
/-- The angle of the interior chart at a centre and the canonical angle agree modulo `2π`. -/
theorem ext_angle (s : ℝ) :
    Real.cos (extChartAt (𝓡∂ 2) p p 1+s) = Real.cos (Real.Angle.toReal p.2+s) ∧
    Real.sin (extChartAt (𝓡∂ 2) p p 1+s) = Real.sin (Real.Angle.toReal p.2+s) := by
  have e : annulusPosition c p.1 (extChartAt (𝓡∂ 2) p p 1) = annulusPosition c p.1 (Real.Angle.toReal p.2) := by
    rw [← annulus_position_extChartCentre c hc hc1 p,annulusCylinderPosition_eq_canonical_lift p p,
      cylinderPoleCoordinates_self]
    simp
  have hr := (annulusRadius_pos hc hc1 p.1).ne'
  have h₀ := congrArg (fun X : ExteriorAmbient => X.ofLp 0) e
  have h₁ := congrArg (fun X : ExteriorAmbient => X.ofLp 1) e
  simp only [annulusPosition,annulusCoordinates] at h₀ h₁
  have a : Real.cos (extChartAt (𝓡∂ 2) p p 1) = Real.cos (Real.Angle.toReal p.2) :=
    mul_left_cancel₀ hr (by simpa using h₀)
  have b : Real.sin (extChartAt (𝓡∂ 2) p p 1) = Real.sin (Real.Angle.toReal p.2) :=
    mul_left_cancel₀ hr (by simpa using h₁)
  rw [Real.cos_add,Real.cos_add,Real.sin_add,Real.sin_add,a,b]
  exact ⟨rfl,rfl⟩

include hc hc1 in
theorem ext_position (t s : ℝ) :
    annulusPosition c t (extChartAt (𝓡∂ 2) p p 1+s) = annulusPosition c t (Real.Angle.toReal p.2+s) := by
  obtain ⟨a,b⟩ := ext_angle hc hc1 p s
  simp only [annulusPosition,annulusCoordinates,a,b]

include hc hc1 in
theorem ext_normal : annulusGeometricNormal c p = annulusNormal p.1 (Real.Angle.toReal p.2) := by
  obtain ⟨a,b⟩ := ext_angle hc hc1 p 0
  rw [add_zero,add_zero] at a b
  rw [annulusGeometricNormal_literal c hc hc1 p]
  simp only [annulusNormal,a,b]

/-- **The annulus in the frame of a full centre.** -/
theorem frame_point (z : Plane) :
    (fullFrame hc hc1 p.1 (Real.Angle.toReal p.2)).symm
      (annulusPosition c (p.1+z.1) (Real.Angle.toReal p.2+z.2)-annulusCylinderPosition c p) =
    WithLp.toLp 2 ![(tangentProjection c p (extChartAt (𝓡∂ 2) p p+increment z)).1,
      (tangentProjection c p (extChartAt (𝓡∂ 2) p p+increment z)).2,
      height c p (extChartAt (𝓡∂ 2) p p+increment z)] := by
  set θ := Real.Angle.toReal p.2 with hθ
  let D := annulusPosition c (p.1+z.1) (θ+z.2)-annulusCylinderPosition c p
  let e := fullFrame hc hc1 p.1 θ
  have ep : annulusCylinderPosition c p = annulusPosition c p.1 θ := by
    rw [annulusCylinderPosition_eq_canonical_lift p p,cylinderPoleCoordinates_self]
    simp [θ]
  obtain ⟨h₀,h₁,h₂⟩ := fullAxes_components hc hc1 p.1 θ (e.symm D)
  have eD : fullAxes c p.1 θ (e.symm D) = D := e.apply_symm_apply D
  rw [eD] at h₀ h₁ h₂
  have hr := (annulusRadius_pos hc hc1 p.1).ne'
  have ht : Real.cosh p.1 ≠ 0 := (Real.cosh_pos _).ne'
  have hn := (neckScale_pos hc hc1).ne'
  have tp : tangentProjection c p (extChartAt (𝓡∂ 2) p p+increment z) =
      annulusRadius c p.1 • physicalRadiusNormalizedCoordinates p.1 z := by
    rw [projection_formula c hc hc1 p,normalized_eq_physical]
  have hh : height c p (extChartAt (𝓡∂ 2) p p+increment z) = inner ℝ D (annulusNormal p.1 θ) := by
    have x0 : extChartAt (𝓡∂ 2) p p 0 = (p.1 : ℝ)-Real.artanh c := rfl
    unfold height
    rw [reading_position hc hc1,reading_position hc hc1,ext_normal hc hc1 p,real_inner_comm]
    have e₁ : (extChartAt (𝓡∂ 2) p p+increment z) 0+Real.artanh c = p.1+z.1 := by
      change extChartAt (𝓡∂ 2) p p 0+z.1+_ = _
      rw [x0]; ring
    have e₂ : (extChartAt (𝓡∂ 2) p p+increment z) 1 = extChartAt (𝓡∂ 2) p p 1+z.2 := rfl
    have e₃ : extChartAt (𝓡∂ 2) p p 0+Real.artanh c = p.1 := by rw [x0]; ring
    rw [e₁,e₂,e₃,ext_position hc hc1 p,← annulus_position_extChartCentre c hc hc1 p]
  change e.symm D = _
  rw [tp,hh]
  have c₀ : (e.symm D).ofLp 0 = annulusRadius c p.1*(physicalRadiusNormalizedCoordinates p.1 z).1 := by
    apply mul_right_cancel₀ hr
    rw [← h₀]
    unfold D
    rw [ep,annulusDisplacement_inner_time]
    unfold physicalRadiusNormalizedCoordinates annulusRadius
    simp only [Real.cosh_add,Real.tanh_eq_sinh_div_cosh]
    field_simp
  have c₁ : (e.symm D).ofLp 1 = annulusRadius c p.1*(physicalRadiusNormalizedCoordinates p.1 z).2 := by
    apply mul_right_cancel₀ hr
    rw [← h₁]
    unfold D
    rw [ep,annulusDisplacement_inner_angle]
    unfold physicalRadiusNormalizedCoordinates annulusRadius
    simp only [Real.cosh_add,Real.tanh_eq_sinh_div_cosh]
    field_simp
  ext i
  fin_cases i
  · exact c₀
  · exact c₁
  · exact h₂.symm

/-- The upward unit normal of a plane graph. -/
theorem flat_normal {n : ExteriorAmbient} {g : EPlane} (h1 : ‖n‖ = 1) (h2 : 0 < n.ofLp 2)
    (h : ∀ v : EPlane, n.ofLp 0*v 0+n.ofLp 1*v 1+n.ofLp 2*(g 0*v 0+g 1*v 1) = 0) :
    n = (1/Real.sqrt (1+‖g‖^2)) • (-(sphereChartHorizontalInclusion g)+sphereChartVertical) := by
  have a := h (WithLp.toLp 2 ![1,0])
  have b := h (WithLp.toLp 2 ![0,1])
  simp at a b
  have a' : n.ofLp 0 = -(n.ofLp 2*g 0) := by linarith
  have b' : n.ofLp 1 = -(n.ofLp 2*g 1) := by linarith
  have q : n.ofLp 2^2*(1+‖g‖^2) = 1 := by
    have h3 : ‖n‖^2 = 1 := by rw [h1]; norm_num
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three] at h3
    simp only [Real.norm_eq_abs,sq_abs,a',b'] at h3
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
    simp only [Real.norm_eq_abs,sq_abs]
    linarith
  have r : n.ofLp 2 = 1/Real.sqrt (1+‖g‖^2) := by
    have hp : 0 < Real.sqrt (1+‖g‖^2) := by positivity
    rw [eq_div_iff hp.ne']
    refine (pow_eq_one_iff_of_nonneg (by positivity) two_ne_zero).mp ?_
    rw [mul_pow,Real.sq_sqrt (by positivity)]; exact q
  rw [← r]
  ext i
  fin_cases i
  · simpa [sphereChartHorizontalInclusion,sphereChartVertical] using a'
  · simpa [sphereChartHorizontalInclusion,sphereChartVertical] using b'
  · simp [sphereChartHorizontalInclusion,sphereChartVertical]

/-- The two forms of the area density of a middle graph agree. -/
theorem full_density {B : Plane → ℝ} {x : EPlane} (h : DifferentiableAt ℝ B (x 0,x 1)) :
    fullBaseDensity B (x 0,x 1) =
      Real.sqrt (1+‖AuxGraph.grad (fun x : EPlane => B (x 0,x 1)) x‖^2) := by
  rw [← density_grad h]
  have e : heightGraphAreaDensity (pull B) (complexPlaneIsometry.symm x) =
      Real.sqrt (1+(fderiv ℝ (pull B) (complexPlaneIsometry.symm x) 1)^2+
        (fderiv ℝ (pull B) (complexPlaneIsometry.symm x) Complex.I)^2) := rfl
  let L : ℂ →L[ℝ] Plane := Complex.reCLM.prod Complex.imCLM
  have hx : L (complexPlaneIsometry.symm x) = (x 0,x 1) := by
    simp [L,complexPlaneIsometry]
  have d : fderiv ℝ (pull B) (complexPlaneIsometry.symm x) = (fderiv ℝ B (x 0,x 1)).comp L := by
    have h' : HasFDerivAt B (fderiv ℝ B (x 0,x 1)) (L (complexPlaneIsometry.symm x)) := by
      rw [hx]; exact h.hasFDerivAt
    exact (h'.comp _ L.hasFDerivAt).fderiv
  rw [e,d]
  unfold fullBaseDensity
  simp [L]

/-- **The normal graph over the frame of a full centre is the normal graph over the annulus.** -/
theorem full_endpoint : ∃ δ : ℝ, 0 < δ ∧ ∀ {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (p : HalfCylinder (Real.artanh c)) (ε₀ r₀ : ℝ) (B : Plane → ℝ), ContDiffOn ℝ ∞ B (ball 0 r₀) →
    (∀ w ∈ ball (0 : Plane) ε₀,
      tangentProjection c p (extChartAt (𝓡∂ 2) p p+increment w) ∈ ball (0 : Plane) r₀ →
      B (tangentProjection c p (extChartAt (𝓡∂ 2) p p+increment w)) =
        height c p (extChartAt (𝓡∂ 2) p p+increment w)) →
    ∀ q : HalfCylinder (Real.artanh c), ‖cylinderPoleCoordinates p q‖ < δ →
      ‖cylinderPoleCoordinates p q‖ < ε₀ → ∀ x : EPlane,
      physicalProjectedCoordinates p q = (x 0,x 1) → ((x 0,x 1) : Plane) ∈ ball (0 : Plane) r₀ →
      let Bt := fun x : EPlane => B (x 0,x 1)
      let Y := AuxGraph.emb x (Bt x)
      AuxGraph.chart false (fullFrameAt hc hc1 p) Y = annulusCylinderPosition c q ∧
      AuxGraph.normal false (fullFrameAt hc hc1 p) Y (AuxGraph.grad Bt x) =
        articleAnnulusCylinderNormal c q ∧
      ∀ s f : ℝ, AuxGraph.scalar false Y (AuxGraph.grad Bt x) (s*(fullBaseDensity B (x 0,x 1)*f)) =
        s*f := by
  obtain ⟨δ₁,h₁,near⟩ := normalizedCoordinates_near
  refine ⟨min δ₁ (1/4),by positivity,?_⟩
  intro c hc hc1 p ε₀ r₀ B sB hB q hq hq0 x hqx hx Bt Y
  let z := cylinderPoleCoordinates p q
  let θ := Real.Angle.toReal p.2
  let e := fullFrame hc hc1 p.1 θ
  let N := physicalRadiusNormalizedCoordinates p.1
  let L := annulusRadius c p.1
  have hL : L ≠ 0 := (annulusRadius_pos hc hc1 _).ne'
  let TP : Plane → Plane := fun w => tangentProjection c p (extChartAt (𝓡∂ 2) p p+increment w)
  let H : Plane → ℝ := fun w => height c p (extChartAt (𝓡∂ 2) p p+increment w)
  have tp (w : Plane) : TP w = L • N w := by
    change tangentProjection c p _ = _
    rw [projection_formula c hc hc1 p,normalized_eq_physical]
  have hz1 : ‖z‖ < δ₁ := hq.trans_le (min_le_left _ _)
  have hz2 : ‖z‖ < 1/4 := hq.trans_le (min_le_right _ _)
  have tz : TP z = (x 0,x 1) := (tp z).trans hqx
  have sN : ContDiff ℝ ∞ N := physicalRadiusNormalizedCoordinates_contDiff p.1
  have sI : ContDiff ℝ ∞ increment := by
    unfold increment
    refine (PiLp.contDiff_toLp (p := 2)).comp (contDiff_pi.mpr fun j => ?_)
    fin_cases j
    · exact contDiff_fst
    · exact contDiff_snd
  have sTP : ContDiff ℝ ∞ TP := (tangentProjection_smooth c p).comp (contDiff_const.add sI)
  have sH : ContDiff ℝ ∞ H := (height_smooth c p).comp (contDiff_const.add sI)
  have dB : HasFDerivAt B (fderiv ℝ B (TP z)) (TP z) := by
    rw [tz]
    exact ((sB.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have dTP := (sTP.differentiable (by simp) z).hasFDerivAt
  have dH := (sH.differentiable (by simp) z).hasFDerivAt
  have hBz : B (TP z) = H z := hB z (by rwa [mem_ball_zero_iff]) (by change TP z ∈ _; rwa [tz])
  have eBH : B ∘ TP =ᶠ[𝓝 z] H := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hq0),
      sTP.continuous.continuousAt.eventually (isOpen_ball.mem_nhds (by rw [tz]; exact hx))] with w w₁ w₂
    exact hB w w₁ w₂
  have chain (w : Plane) : fderiv ℝ B (TP z) (fderiv ℝ TP z w) = fderiv ℝ H z w := by
    have := (dB.comp z dTP).fderiv.symm.trans eBH.fderiv_eq
    exact congrArg (fun T : Plane →L[ℝ] ℝ => T w) this
  -- the position
  have ey (w : Plane) : e.symm (annulusPosition c (p.1+w.1) (θ+w.2)-annulusCylinderPosition c p) =
      WithLp.toLp 2 ![(TP w).1,(TP w).2,H w] := frame_point hc hc1 p w
  have qz : (p.1 : ℝ)+z.1 = q.1 := add_sub_cancel _ _
  have eq : annulusCylinderPosition c q = annulusPosition c (p.1+z.1) (θ+z.2) := by
    rw [annulusCylinderPosition_eq_canonical_lift p q,qz]
  have eY : Y = WithLp.toLp 2 ![(TP z).1,(TP z).2,H z] := by
    rw [← hBz,tz]
    ext i
    fin_cases i <;> simp [Y,Bt,AuxGraph.emb,sphereChartHorizontalInclusion,sphereChartVertical]
  have pos : annulusCylinderPosition c p+e Y = annulusCylinderPosition c q := by
    rw [eY,← ey z,LinearIsometryEquiv.apply_symm_apply,eq,add_sub_cancel]
  -- the normal
  let n := annulusNormal (p.1+z.1) (θ+z.2)
  have nq : articleAnnulusCylinderNormal c q = n := by rw [fullNormal_lift p q,← qz]
  have n1 : ‖n‖ = 1 := by
    have h : inner ℝ n n = 1 := annulusNormal_unit _ _
    rw [real_inner_self_eq_norm_sq] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h
  have n2 : 0 < (e.symm n).ofLp 2 := by
    obtain ⟨_,_,h₂⟩ := fullAxes_components hc hc1 p.1 θ (e.symm n)
    have en : fullAxes c p.1 θ (e.symm n) = n := e.apply_symm_apply n
    rw [en] at h₂
    rw [← h₂]
    let m := annulusNormal p.1 θ
    have mm : inner ℝ m m = 1 := annulusNormal_unit _ _
    have m1 : ‖m‖ = 1 := by
      rw [real_inner_self_eq_norm_sq] at mm
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp mm
    have l := fullNormal_lip hc hc1 (p.1+z.1) p.1 (θ+z.2) θ
    rw [add_sub_cancel_left,add_sub_cancel_left] at l
    have l₁ : |z.1| ≤ ‖z‖ := norm_fst_le z
    have l₂ : |z.2| ≤ ‖z‖ := norm_snd_le z
    have i := (abs_le.mp (abs_real_inner_le_norm (n-m) m)).1
    rw [m1,mul_one,inner_sub_left,mm] at i
    change ‖n-m‖ ≤ _ at l
    change 0 < inner ℝ n m
    linarith
  let S : ExteriorAmbient →L[ℝ] ExteriorAmbient := (e.symm.toContinuousLinearEquiv :
    ExteriorAmbient →L[ℝ] ExteriorAmbient)
  let P := place S (-S (annulusCylinderPosition c p)) c
  let q0 : Plane := (p.1,θ)
  have eP (w : Plane) : P (q0+w) = WithLp.toLp 2 ![(TP w).1,(TP w).2,H w] := by
    rw [← ey w]
    change S _+-S _ = S _
    rw [map_sub,sub_eq_add_neg]
    rfl
  have iso (u v : ExteriorAmbient) : inner ℝ (S u) (S v) = inner ℝ u v := e.symm.inner_map_map u v
  have ortho (w : Plane) : inner ℝ (S n) (fderiv ℝ P (q0+z) w) = 0 := by
    have sp : w = w.1 • ((1,0) : Plane)+w.2 • ((0,1) : Plane) := by ext <;> simp
    have t : fderiv ℝ P (q0+z) (1,0) = S (annulusTimeVector c (p.1+z.1) (θ+z.2)) := place_time S _ c _
    have a : fderiv ℝ P (q0+z) (0,1) = S (annulusAngleVector c (p.1+z.1) (θ+z.2)) := place_angle S _ c _
    rw [sp,map_add,map_smul,map_smul,t,a,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      iso,iso,annulusNormal_inner_time hc hc1,annulusNormal_inner_angle hc hc1]
    ring
  have dP (w : Plane) : fderiv ℝ P (q0+z) w =
      WithLp.toLp 2 ![(fderiv ℝ TP z w).1,(fderiv ℝ TP z w).2,fderiv ℝ H z w] := by
    have a := (((place_smooth S (-S (annulusCylinderPosition c p)) c).differentiable (by simp)
      (q0+z)).hasFDerivAt).comp z ((hasFDerivAt_id z).const_add q0)
    have b := a.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => (eP w).symm)
    have co (i : Fin 3) := (EuclideanSpace.proj (𝕜 := ℝ) i : ExteriorAmbient →L[ℝ] ℝ).hasFDerivAt.comp z b
    ext i
    fin_cases i
    · exact congrArg (fun T : Plane →L[ℝ] ℝ => T w) ((co 0).unique dTP.fst)
    · exact congrArg (fun T : Plane →L[ℝ] ℝ => T w) ((co 1).unique dTP.snd)
    · exact congrArg (fun T : Plane →L[ℝ] ℝ => T w) ((co 2).unique dH)
  have onto : Surjective (fderiv ℝ TP z) := by
    have inj : Injective (fderiv ℝ TP z : Plane →ₗ[ℝ] Plane) := by
      rw [injective_iff_map_eq_zero]
      intro w hw
      have eTP : TP = fun w => L • N w := funext tp
      have dN := (sN.differentiable (by simp) z).hasFDerivAt
      have h₀ : fderiv ℝ N z w = 0 := by
        have : fderiv ℝ TP z = L • fderiv ℝ N z := by rw [eTP]; exact (dN.const_smul L).fderiv
        change fderiv ℝ TP z w = 0 at hw
        rw [this] at hw
        exact (smul_eq_zero.mp hw).resolve_left hL
      have small : ‖fderiv ℝ N z-ContinuousLinearMap.id ℝ Plane‖ ≤ 1/8 := by
        refine HasFDerivAt.le_of_lip' (f := fun w => N w-w) (dN.sub (hasFDerivAt_id z)) (by norm_num) ?_
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz1)] with w hw
        have h := near p.1 w z (mem_ball_zero_iff.mp hw).le hz1.le
        rwa [show N w-w-(N z-z) = N w-N z-(w-z) by abel]
      have := (fderiv ℝ N z-ContinuousLinearMap.id ℝ Plane).le_of_opNorm_le small w
      change ‖fderiv ℝ N z w-w‖ ≤ _ at this
      rw [h₀,zero_sub,norm_neg] at this
      exact norm_eq_zero.mp (by linarith [norm_nonneg w])
    exact LinearMap.injective_iff_surjective.mp inj
  have dBt : HasFDerivAt B (fderiv ℝ B (TP z)) (planeCoords x) := by
    change HasFDerivAt B _ ((x 0,x 1) : Plane)
    rw [← tz]; exact dB
  have dG (v : EPlane) : fderiv ℝ B (TP z) (v 0,v 1) =
      (AuxGraph.grad Bt x) 0*v 0+(AuxGraph.grad Bt x) 1*v 1 := by
    have h := (dBt.comp x planeCoords.hasFDerivAt).fderiv
    have h' := congrArg (fun T : EPlane →L[ℝ] ℝ => T v) h
    change fderiv ℝ Bt x v = fderiv ℝ B (TP z) (v 0,v 1) at h'
    rw [← h',AuxGraph.grad_spec]
    simp [PiLp.inner_apply,Fin.sum_univ_two,mul_comm]
  have nrm : S n = (1/Real.sqrt (1+‖AuxGraph.grad Bt x‖^2)) •
      (-(sphereChartHorizontalInclusion (AuxGraph.grad Bt x))+sphereChartVertical) := by
    refine flat_normal ((e.symm.norm_map n).trans n1) n2 fun v => ?_
    obtain ⟨w,hw⟩ := onto (v 0,v 1)
    have o := ortho w
    rw [dP,← chain w,hw,dG v] at o
    simp only [PiLp.inner_apply,Fin.sum_univ_three] at o
    simp at o
    linarith
  refine ⟨pos,?_,?_⟩
  · have hchart : AuxGraph.chart false (fullFrameAt hc hc1 p) =
        fun Y => annulusCylinderPosition c p+e Y := by ext1 Z; rfl
    have df : HasFDerivAt (AuxGraph.chart false (fullFrameAt hc hc1 p))
        (e.toContinuousLinearEquiv : ExteriorAmbient →L[ℝ] ExteriorAmbient) Y := by
      rw [hchart]; exact (e.toContinuousLinearEquiv.hasFDerivAt).const_add _
    unfold AuxGraph.normal
    rw [df.fderiv]
    change e ((1/_) • _) = _
    rw [← nrm,nq]
    exact e.apply_symm_apply n
  · intro s f
    have hd : DifferentiableAt ℝ B (x 0,x 1) := by rw [← tz]; exact dB.differentiableAt
    unfold AuxGraph.scalar
    rw [full_density hd]
    change _/(1*_) = _
    have : Real.sqrt (1+‖AuxGraph.grad Bt x‖^2) ≠ 0 := by positivity
    field_simp
    exact mul_right_comm _ _ _

end SteklovLean.Realization.Finite.InitialError
