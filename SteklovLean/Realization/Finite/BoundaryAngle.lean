module

public import SteklovLean.Realization.Finite.ArticleTubeProjection
public import SteklovLean.Realization.Finite.DoublingAuxiliaryGraph

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-!
# The angle of the auxiliary normal graphs at the sphere, for sets with charts

A set `M` with charts and with free boundary, which contains near `X ∈ M`, `|X| = 1`, a curve on the sphere through `X`
(`sphereCurve`), has a principal direction `-X` at `X`: `dn(ν) = kX` for `dΦ(ν) = -X` (`sphere_curve_principal`). Therefore the
auxiliary normal graph `Γ` of `u` with `du(ν) = 0` satisfies `dΓ(ν) = -(1-ku)Γ` (`chart_boundary_angle`): it meets the sphere
orthogonally. This is the third clause of `uniform_auxiliary_graph`, for a set instead of an immersion.
-/

noncomputable section
open Set Filter Metric Topology Function
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.StackOuter
open InitialError FreeBoundary BridgeScale
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Plane" => ℝ × ℝ
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

/-- The set contains a curve on the unit sphere which leaves `X` with nonzero velocity. -/
def sphereCurve (M : Set ExteriorAmbient) (X : ExteriorAmbient) : Prop :=
  ∃ (γ : ℝ → ExteriorAmbient) (e : ExteriorAmbient), e ≠ 0 ∧ γ 0 = X ∧ HasDerivWithinAt γ e (Ici 0) 0 ∧
    ∀ᶠ s in 𝓝[Ici 0] (0:ℝ), γ s ∈ M ∧ ‖γ s‖ = 1

theorem sphereCurve.mono {M N : Set ExteriorAmbient} {X : ExteriorAmbient} (h : sphereCurve M X) (s : M ⊆ N) :
    sphereCurve N X := by
  obtain ⟨γ,e,a,b,c,d⟩ := h
  exact ⟨γ,e,a,b,c,d.mono fun _ h => ⟨s h.1,h.2⟩⟩

theorem sphereCurve.image {M : Set ExteriorAmbient} {X : ExteriorAmbient} (h : sphereCurve M X)
    (L : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) : sphereCurve (L '' M) (L X) := by
  obtain ⟨γ,e,a,b,c,d⟩ := h
  exact ⟨fun s => L (γ s),L e,by simpa using a,congrArg L b,
    L.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt (0:ℝ) c,
    d.mono fun _ h => ⟨mem_image_of_mem _ h.1,by rw [L.norm_map]; exact h.2⟩⟩

/-- A chart expands distances by a definite factor near its centre. -/
theorem _root_.SteklovLean.Realization.Finite.InitialError.surfaceChart.expand {M : Set ExteriorAmbient}
    {Φ : Plane → ExteriorAmbient} {D : Set Plane} {y : Plane} (h : surfaceChart M Φ D y) :
    ∃ K : ℝ, 0 < K ∧ ∃ U : Set Plane, IsOpen U ∧ y ∈ U ∧ ∀ z ∈ U, ∀ w ∈ U, ‖z-w‖ ≤ K*‖Φ z-Φ w‖ := by
  obtain ⟨c,hc,anti⟩ := LinearMap.exists_antilipschitzWith (fderiv ℝ Φ y).toLinearMap (LinearMap.ker_eq_bot.mpr h.inj)
  have c0 : (0:ℝ) < c := hc
  have low (v : Plane) : ‖v‖ ≤ c*‖fderiv ℝ Φ y v‖ := by simpa using anti.le_mul_dist v 0
  have st := (h.smooth.hasStrictFDerivAt (by norm_num)).isLittleO.def (show 0 < 1/(2*(c:ℝ)) by positivity)
  rw [nhds_prod_eq,eventually_prod_self_iff'] at st
  obtain ⟨W,hW,st⟩ := st
  obtain ⟨U,hUW,hU,hyU⟩ := _root_.mem_nhds_iff.mp hW
  refine ⟨2*c,by positivity,U,hU,hyU,fun z hz w hw => ?_⟩
  have h₁ := st z (hUW hz) w (hUW hw)
  have h₂ := low (z-w)
  have h₃ : ‖fderiv ℝ Φ y (z-w)‖ ≤ ‖Φ z-Φ w‖+‖Φ z-Φ w-fderiv ℝ Φ y (z-w)‖ := by
    have := norm_sub_le (Φ z-Φ w) (Φ z-Φ w-fderiv ℝ Φ y (z-w))
    rwa [sub_sub_cancel] at this
  have h₄ : (c:ℝ)*(1/(2*(c:ℝ))*‖z-w‖) = ‖z-w‖/2 := by field_simp
  have h₅ := mul_le_mul_of_nonneg_left (h₃.trans (add_le_add_right h₁ _)) c0.le
  rw [mul_add,h₄] at h₅
  linarith

/-- **A chart is a chart at all nearby points of its domain.** -/
theorem _root_.SteklovLean.Realization.Finite.InitialError.surfaceChart.near {M : Set ExteriorAmbient}
    {Φ : Plane → ExteriorAmbient} {D : Set Plane} {y : Plane} (h : surfaceChart M Φ D y) :
    ∀ᶠ z in 𝓝[D] y, surfaceChart M Φ D z := by
  obtain ⟨K,hK,U,hU,hyU,expand⟩ := h.expand
  have img : Φ '' (D ∩ U) ∈ 𝓝[M] (Φ y) := by
    rw [← h.nhds]
    exact image_mem_map (inter_mem_nhdsWithin D (hU.mem_nhds hyU))
  obtain ⟨B,hB,hyB,hBM⟩ := mem_nhdsWithin.mp img
  have into : ∀ᶠ z in 𝓝[D] y, Φ z ∈ M := by
    have : Tendsto Φ (𝓝[D] y) (𝓝[M] (Φ y)) := h.nhds.le
    exact this.eventually self_mem_nhdsWithin
  obtain ⟨U₁,hU₁,hyU₁,into⟩ := mem_nhdsWithin.mp into
  have s := h.smooth.eventually (by simp)
  have i : ∀ᶠ z in 𝓝 y, Injective (fderiv ℝ Φ z) :=
    ((h.smooth.fderiv_right (m := 1) (by norm_num)).continuousAt).eventually
      (ContinuousLinearMap.isOpen_injective.mem_nhds h.inj)
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds s,nhdsWithin_le_nhds i,nhdsWithin_le_nhds (hU.mem_nhds hyU),
    nhdsWithin_le_nhds (hU₁.mem_nhds hyU₁),nhdsWithin_le_nhds (h.smooth.continuousAt.eventually (hB.mem_nhds hyB))]
    with z hz sz iz zU zU₁ zB
  refine ⟨sz,iz,h.convex,h.fat,hz,le_antisymm ?_ ?_⟩
  · refine tendsto_nhdsWithin_iff.mpr ⟨sz.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (hU₁.mem_nhds zU₁)] with w h₁ h₂ using into ⟨h₂,h₁⟩
  · intro A hA
    obtain ⟨ε,hε,sub⟩ := Metric.mem_nhdsWithin_iff.mp (mem_map.mp hA)
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (hB.mem_nhds zB),
      nhdsWithin_le_nhds (ball_mem_nhds (Φ z) (show 0 < ε/K by positivity))] with P h₁ h₂ h₃
    obtain ⟨w,⟨wD,wU⟩,rfl⟩ := hBM ⟨h₂,h₁⟩
    refine sub ⟨?_,wD⟩
    rw [mem_ball,dist_eq_norm] at h₃ ⊢
    rw [lt_div_iff₀ hK] at h₃
    linarith [expand w wU z zU]

/-- The derivative of a unit normal of a chart: it is tangent, and its components are given by the second derivatives. -/
theorem normal_jets {Φ n : Plane → ExteriorAmbient} {y : Plane} {n' : Plane →L[ℝ] ExteriorAmbient}
    (smooth : ContDiffAt ℝ 2 Φ y) (dn : HasFDerivAt n n' y) (unit : ∀ᶠ z in 𝓝 y, ‖n z‖ = 1)
    (orth : ∀ᶠ z in 𝓝 y, ∀ v, ⟪n z,fderiv ℝ Φ z v⟫ = 0) (v w : Plane) :
    ⟪n y,n' v⟫ = 0 ∧ ⟪n' v,fderiv ℝ Φ y w⟫ = ⟪n' w,fderiv ℝ Φ y v⟫ := by
  have d2 : HasFDerivAt (fderiv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ) y) y :=
    ((smooth.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have key (v w : Plane) : ⟪n' v,fderiv ℝ Φ y w⟫ = -⟪n y,fderiv ℝ (fderiv ℝ Φ) y v w⟫ := by
    have dw : HasFDerivAt (fun z => fderiv ℝ Φ z w) ((ContinuousLinearMap.apply ℝ ExteriorAmbient w).comp
        (fderiv ℝ (fderiv ℝ Φ) y)) y :=
      (ContinuousLinearMap.apply ℝ ExteriorAmbient w).hasFDerivAt.comp y d2
    have h := (dn.inner ℝ dw).congr_of_eventuallyEq (f₁ := fun _ => (0 : ℝ)) (orth.mono fun z hz => (hz w).symm)
    have := congrArg (fun T : Plane →L[ℝ] ℝ => T v) (h.unique (hasFDerivAt_const (0 : ℝ) y))
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,fderivInnerCLM_apply,
      zero_apply,ContinuousLinearMap.apply_apply] at this
    linarith
  constructor
  · have h := (dn.inner ℝ dn).congr_of_eventuallyEq (f₁ := fun _ => (1 : ℝ))
      (unit.mono fun z hz => by simp [real_inner_self_eq_norm_sq,hz])
    have := congrArg (fun T : Plane →L[ℝ] ℝ => T v) (h.unique (hasFDerivAt_const (1 : ℝ) y))
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,fderivInnerCLM_apply,
      zero_apply,real_inner_comm (n y) (n' v)] at this
    linarith [real_inner_comm (n y) (n' v)]
  · rw [key,key,(smooth.isSymmSndFDerivAt (by simp)).eq]

/-- **The position vector is a principal direction** at the points of a free boundary on the sphere. -/
theorem sphere_curve_principal {M : Set ExteriorAmbient} {Φ n : Plane → ExteriorAmbient} {D : Set Plane} {y : Plane}
    {n' : Plane →L[ℝ] ExteriorAmbient} (ch : surfaceChart M Φ D y) (free : freeBoundary M) (curve : sphereCurve M (Φ y))
    (r : ‖Φ y‖ = 1) (dn : HasFDerivAt n n' y) (unit : ∀ᶠ z in 𝓝 y, ‖n z‖ = 1)
    (orth : ∀ᶠ z in 𝓝 y, ∀ v, ⟪n z,fderiv ℝ Φ z v⟫ = 0) {ν : Plane} (hν : fderiv ℝ Φ y ν = -Φ y) :
    n' ν = ⟪n' ν,Φ y⟫ • Φ y := by
  obtain ⟨γ,e,e0,γ0,dγ,ev⟩ := curve
  obtain ⟨K,hK,U,hU,hyU,expand⟩ := ch.expand
  have dΦ : HasFDerivAt Φ (fderiv ℝ Φ y) y := (ch.smooth.differentiableAt (by norm_num)).hasFDerivAt
  have ty : n y ≠ 0 := norm_ne_zero_iff.mp (by rw [unit.self_of_nhds]; exact one_ne_zero)
  -- the curve in the chart
  have lift (P : ExteriorAmbient) : ∃ z, P ∈ Φ '' (D ∩ U) → z ∈ D ∩ U ∧ Φ z = P := by
    by_cases h : P ∈ Φ '' (D ∩ U)
    · obtain ⟨z,hz,e⟩ := h
      exact ⟨z,fun _ => ⟨hz,e⟩⟩
    · exact ⟨0,fun h' => (h h').elim⟩
  choose g hg using lift
  let z : ℝ → Plane := fun s => g (γ s)
  have tγ : Tendsto γ (𝓝[Ici 0] 0) (𝓝[M] (Φ y)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by have := dγ.continuousWithinAt.tendsto; rwa [γ0] at this,ev.mono fun _ h => h.1⟩
  have img : Φ '' (D ∩ U) ∈ 𝓝[M] (Φ y) := by
    rw [← ch.nhds]
    exact image_mem_map (inter_mem_nhdsWithin D (hU.mem_nhds hyU))
  have hz : ∀ᶠ s in 𝓝[Ici 0] (0:ℝ), z s ∈ D ∩ U ∧ Φ (z s) = γ s := (tγ.eventually img).mono fun s h => hg _ h
  have z0 : z 0 = y := by
    obtain ⟨h₁,h₂⟩ := hz.self_of_nhdsWithin (mem_Ici.mpr le_rfl)
    have := expand _ h₁.2 y hyU
    rw [h₂,γ0,sub_self,norm_zero,mul_zero] at this
    exact sub_eq_zero.mp (norm_le_zero_iff.mp this)
  have O : (fun s => z s-y) =O[𝓝[Ici 0] 0] fun s : ℝ => s := by
    have h₁ : (fun s => z s-y) =O[𝓝[Ici 0] 0] fun s => γ s-Φ y :=
      Asymptotics.IsBigO.of_bound K (hz.mono fun s h => by rw [← h.2]; exact expand _ h.1.2 y hyU)
    refine h₁.trans ?_
    have h := dγ.isBigO_sub
    simpa [γ0,Function.comp_def] using h
  have tz : Tendsto z (𝓝[Ici 0] 0) (𝓝 y) := by
    have : Tendsto (fun s : ℝ => s) (𝓝[Ici 0] 0) (𝓝 0) := nhdsWithin_le_nhds
    have h := (O.trans_tendsto this).add_const y
    simpa using h
  obtain ⟨L,hL⟩ := LinearMap.exists_leftInverse_of_injective (fderiv ℝ Φ y).toLinearMap (LinearMap.ker_eq_bot.mpr ch.inj)
  let L' : ExteriorAmbient →L[ℝ] Plane := LinearMap.toContinuousLinearMap L
  have hL' (v : Plane) : L' (fderiv ℝ Φ y v) = v := LinearMap.congr_fun hL v
  have dz : HasDerivWithinAt z (L' e) (Ici 0) 0 := by
    have o₁ : (fun s => Φ (z s)-Φ y-fderiv ℝ Φ y (z s-y)) =o[𝓝[Ici 0] 0] fun s : ℝ => s :=
      (dΦ.isLittleO.comp_tendsto tz).trans_isBigO O
    have o₂ : (fun s => γ s-Φ y-s • e) =o[𝓝[Ici 0] 0] fun s : ℝ => s := by
      have := hasDerivWithinAt_iff_isLittleO.mp dγ
      simpa [γ0] using this
    rw [hasDerivWithinAt_iff_isLittleO]
    have o₃ := (L'.isBigO_comp (fun s => (γ s-Φ y-s • e)-(Φ (z s)-Φ y-fderiv ℝ Φ y (z s-y))) (𝓝[Ici 0] 0)).trans_isLittleO
      (o₂.sub o₁)
    have o₄ : (fun s => z s-z 0-(s-0) • L' e) =o[𝓝[Ici 0] 0] fun s : ℝ => s := by
      refine o₃.congr' (hz.mono fun s h => ?_) .rfl
      change L' ((γ s-Φ y-s • e)-(Φ (z s)-Φ y-fderiv ℝ Φ y (z s-y))) = _
      rw [h.2,sub_sub_sub_cancel_left,map_sub,hL',map_smul,z0]
      simp
    simpa using o₄
  set T := L' e with hT
  have eT : fderiv ℝ Φ y T = e := by
    have h₁ : HasDerivWithinAt (fun s => Φ (z s)) (fderiv ℝ Φ y T) (Ici 0) 0 := by
      have := dΦ
      rw [← z0] at this
      have h := this.comp_hasDerivWithinAt (0:ℝ) dz
      rw [z0] at h
      exact h
    exact (uniqueDiffOn_Ici (0:ℝ) 0 (mem_Ici.mpr le_rfl)).eq_deriv _ h₁
      (dγ.congr_of_eventuallyEq (hz.mono fun s h => h.2) (by rw [z0,γ0]))
  -- the normal is orthogonal to the position vector along the curve
  have nearCh : ∀ᶠ s in 𝓝[Ici 0] (0:ℝ), surfaceChart M Φ D (z s) :=
    (tendsto_nhdsWithin_iff.mpr ⟨tz,hz.mono fun s h => h.1.1⟩).eventually ch.near
  have zero : ∀ᶠ s in 𝓝[Ici 0] (0:ℝ), ⟪γ s,n (z s)⟫ = 0 := by
    filter_upwards [nearCh,hz,ev,tz.eventually orth] with s h₁ h₂ h₃ h₄
    exact free _ h₃.1 h₃.2 _ (by rw [← h₂.2]; exact h₁.normal h₄)
  have dnz : HasDerivWithinAt (fun s => n (z s)) (n' T) (Ici 0) 0 := by
    have := dn
    rw [← z0] at this
    exact this.comp_hasDerivWithinAt (0:ℝ) dz
  have u0 := uniqueDiffOn_Ici (0:ℝ) 0 (mem_Ici.mpr le_rfl)
  have mixed : ⟪Φ y,n' T⟫ = 0 := by
    have h₁ := dγ.inner ℝ dnz
    have h₂ : HasDerivWithinAt (fun s => ⟪γ s,n (z s)⟫) 0 (Ici 0) 0 :=
      (hasDerivWithinAt_const (0:ℝ) (Ici 0) (0:ℝ)).congr_of_eventuallyEq zero (zero.self_of_nhdsWithin (mem_Ici.mpr le_rfl))
    have h := u0.eq_deriv _ h₁ h₂
    rw [γ0,z0,← eT] at h
    linarith [orth.self_of_nhds T,real_inner_comm (n y) (fderiv ℝ Φ y T)]
  have tangent : ⟪Φ y,e⟫ = 0 := by
    have h₁ := dγ.inner ℝ dγ
    have h₂ : HasDerivWithinAt (fun s => ⟪γ s,γ s⟫) 0 (Ici 0) 0 :=
      (hasDerivWithinAt_const (0:ℝ) (Ici 0) (1:ℝ)).congr_of_eventuallyEq
        (ev.mono fun s h => by change ⟪γ s,γ s⟫ = 1; rw [real_inner_self_eq_norm_sq,h.2,one_pow])
        (by rw [γ0,real_inner_self_eq_norm_sq,r,one_pow])
    have h := u0.eq_deriv _ h₁ h₂
    rw [γ0] at h
    linarith [real_inner_comm (Φ y) e]
  -- the remaining component vanishes
  obtain ⟨j₁,j₂⟩ := normal_jets ch.smooth dn unit orth ν T
  rw [hν,eT,inner_neg_right,real_inner_comm (Φ y) (n' T),mixed,neg_zero] at j₂
  obtain ⟨w,hw⟩ := tangent_of_orthogonal ch.inj unit.self_of_nhds orth.self_of_nhds j₁
  set d := n' ν-⟪n' ν,Φ y⟫ • Φ y with hd
  have d₁ : ⟪d,Φ y⟫ = 0 := by
    rw [hd,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,r]; ring
  have d₂ : ⟪d,e⟫ = 0 := by
    rw [hd,inner_sub_left,real_inner_smul_left,tangent,j₂]; ring
  have d₃ : fderiv ℝ Φ y (w+⟪n' ν,Φ y⟫ • ν) = d := by
    rw [map_add,map_smul,hw,hν,hd,smul_neg,sub_eq_add_neg]
  -- `ν` and `T` span the plane
  have ind : LinearIndependent ℝ ![ν,T] := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have h := congrArg (fderiv ℝ Φ y) hab
    rw [map_add,map_smul,map_smul,hν,eT,map_zero] at h
    have h₁ := congrArg (fun v => ⟪Φ y,v⟫) h
    simp only [inner_add_right,real_inner_smul_right,inner_neg_right,real_inner_self_eq_norm_sq,r,tangent,inner_zero_right] at h₁
    have a0 : a = 0 := by linarith
    rw [a0,zero_smul,zero_add] at h
    exact ⟨a0,(smul_eq_zero.mp h).resolve_right e0⟩
  have top := ind.span_eq_top_of_card_eq_finrank' (by simp)
  have mem : w+⟪n' ν,Φ y⟫ • ν ∈ Submodule.span ℝ (range ![ν,T]) := top ▸ Submodule.mem_top
  rw [Matrix.range_cons,Matrix.range_cons,Matrix.range_empty,union_empty,singleton_union,Submodule.mem_span_pair] at mem
  obtain ⟨a,b,hab⟩ := mem
  have d0 : ⟪d,d⟫ = 0 := by
    conv_lhs => arg 3; rw [← d₃,← hab,map_add,map_smul,map_smul,hν,eT]
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,inner_neg_right,d₁,d₂]; ring
  exact sub_eq_zero.mp (inner_self_eq_zero.mp d0)

/-- The auxiliary factor near the sphere. -/
theorem inverse_multiplier_radial {X : ExteriorAmbient} (r : ‖X‖ = 1) :
    (Ω X)⁻¹ = 1 ∧ fderiv ℝ (fun x : ExteriorAmbient => (Ω x)⁻¹) X (-X) = -1 := by
  have val {x : ExteriorAmbient} (h₁ : 1 ≤ ‖x‖) (h₂ : ‖x‖ ≤ 2) : (Ω x)⁻¹ = ‖x‖ := by
    rw [articleSectionTwoAuxiliaryAmbientOmega_eq_sectionTwo_of_exterior h₁,
      articleSectionTwoAuxiliaryOmegaProfile_eq_inv_of_le_two (by linarith) h₂,inv_inv]
  refine ⟨by rw [val r.ge (by linarith),r],?_⟩
  have line : HasDerivAt (fun s : ℝ => X+s • X) X 0 := by simpa using ((hasDerivAt_id' (0:ℝ)).smul_const X).const_add X
  have dg := ((inverse_multiplier_smooth.differentiable (by simp)) X).hasFDerivAt
  have h₁ : HasDerivWithinAt (fun s : ℝ => (Ω (X+s • X))⁻¹) (fderiv ℝ (fun x : ExteriorAmbient => (Ω x)⁻¹) X X) (Ici 0) 0 := by
    have dg' : HasFDerivAt (fun x : ExteriorAmbient => (Ω x)⁻¹) (fderiv ℝ (fun x : ExteriorAmbient => (Ω x)⁻¹) X)
        (X+(0:ℝ) • X) := by rw [zero_smul,add_zero]; exact dg
    exact (dg'.comp_hasDerivAt (0:ℝ) line).hasDerivWithinAt
  have norm (s : ℝ) (hs : 0 ≤ s) : ‖X+s • X‖ = 1+s := by
    rw [show X+s • X = (1+s) • X by rw [add_smul,one_smul],norm_smul,r,mul_one,Real.norm_of_nonneg (by linarith)]
  have h₂ : HasDerivWithinAt (fun s : ℝ => (Ω (X+s • X))⁻¹) 1 (Ici 0) 0 := by
    have h : HasDerivWithinAt (fun s : ℝ => 1+s) 1 (Ici 0) 0 := ((hasDerivAt_id' (0:ℝ)).const_add 1).hasDerivWithinAt
    refine h.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))] with s h₁ h₂
      rw [val (by rw [norm s h₁]; linarith [mem_Ici.mp h₁]) (by rw [norm s h₁]; linarith [mem_Iio.mp h₂]),norm s h₁]
    · rw [val (by rw [norm 0 le_rfl]; norm_num) (by rw [norm 0 le_rfl]; norm_num),norm 0 le_rfl]
  rw [map_neg,(uniqueDiffOn_Ici (0:ℝ) 0 (mem_Ici.mpr le_rfl)).eq_deriv _ h₁ h₂]

/-- **The auxiliary normal graph meets the sphere orthogonally** at a principal point with the Neumann condition `du(ν) = 0`. -/
theorem chart_boundary_angle {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β)
    (smooth : ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η)) {Φ n : Plane → ExteriorAmbient} {u : Plane → ℝ} {D : Set Plane} {y : Plane}
    {n' G' : Plane →L[ℝ] ExteriorAmbient} {u' : Plane →L[ℝ] ℝ} {ν : Plane} {k : ℝ} (dΦ : DifferentiableAt ℝ Φ y)
    (ud : UniqueDiffWithinAt ℝ D y) (r : ‖Φ y‖ = 1) (dn : HasFDerivAt n n' y) (o : ⟪Φ y,n y⟫ = 0)
    (du : HasFDerivWithinAt u u' D y) (hp : (Φ y,(Ω (Φ y))⁻¹ • n y) ∈ V) (hη : |u y| < η)
    (hν : fderiv ℝ Φ y ν = -Φ y) (pr : n' ν = k • Φ y) (neumann : u' ν = 0)
    (dG : HasFDerivWithinAt (auxiliaryChartGraph β Φ n u) G' D y) :
    G' ν = (1-k*u y) • -auxiliaryChartGraph β Φ n u y := by
  obtain ⟨g₁,g₂⟩ := inverse_multiplier_radial r
  let g : ExteriorAmbient → ℝ := fun x => (Ω x)⁻¹
  have dg : HasFDerivWithinAt (fun y => g (Φ y)) ((fderiv ℝ g (Φ y)).comp (fderiv ℝ Φ y)) D y :=
    ((inverse_multiplier_smooth.differentiable (by simp)) (Φ y)).hasFDerivAt.comp_hasFDerivWithinAt y
      dΦ.hasFDerivAt.hasFDerivWithinAt
  let P : Plane →L[ℝ] Phase := (fderiv ℝ Φ y).prod (g (Φ y) • n'+((fderiv ℝ g (Φ y)).comp (fderiv ℝ Φ y)).smulRight (n y))
  have dP : HasFDerivWithinAt (fun y => ((Φ y,(Ω (Φ y))⁻¹ • n y) : Phase)) P D y :=
    dΦ.hasFDerivAt.hasFDerivWithinAt.prodMk (dg.smul dn.hasFDerivWithinAt)
  have tm : u y ∈ ball (0 : ℝ) η := by rwa [mem_ball,Real.dist_eq,sub_zero]
  have hβ : HasFDerivAt β (fderiv ℝ β ((Φ y,(Ω (Φ y))⁻¹ • n y),u y)) ((Φ y,(Ω (Φ y))⁻¹ • n y),u y) :=
    ((smooth.contDiffAt ((fl.2.1.prod isOpen_ball).mem_nhds ⟨hp,tm⟩)).differentiableAt (by simp)).hasFDerivAt
  have dG₁ := (ContinuousLinearMap.fst ℝ ExteriorAmbient ExteriorAmbient).hasFDerivAt.comp_hasFDerivWithinAt y
    (HasFDerivAt.comp_hasFDerivWithinAt y hβ (dP.prodMk du))
  have e := congrArg (fun T : Plane →L[ℝ] ExteriorAmbient => T ν) (ud.eq dG dG₁)
  have Pν : P ν = (-Φ y,k • Φ y-n y) := by
    refine Prod.ext hν ?_
    change g (Φ y) • n' ν+(fderiv ℝ g (Φ y) (fderiv ℝ Φ y ν)) • n y = _
    rw [hν,show g (Φ y) = 1 from g₁,show fderiv ℝ g (Φ y) (-Φ y) = -1 from g₂,pr,one_smul,neg_one_smul,sub_eq_add_neg]
  have e' : G' ν = (fderiv ℝ β ((Φ y,(Ω (Φ y))⁻¹ • n y),u y) (P ν,u' ν)).1 := e
  rw [e',Pν,neumann]
  unfold auxiliaryChartGraph
  rw [g₁,one_smul] at hp ⊢
  rw [jacobi_fibre fl.1 fl.2.1 smooth fl.2.2.1 fl.2.2.2 hp r o k tm,smul_neg,← neg_smul,neg_sub]

/-- **Auxiliary normal graphs of height `cτ`: immersion, exterior side and angle at the sphere together.** In addition to
`scaled_auxiliary_graph`: at a point `X` of the sphere, for the tangent vector `ν` with `dΦ(ν) = -X`, the condition `du(ν) = 0`
gives `dΓ(ν) = -(1-λ)Γ` with `|λ| ≤ 1/2`, so the graph meets the sphere orthogonally and from the outside. -/
theorem scaled_auxiliary_angle {C K : ℝ} (hC : 0 < C) (hK : 0 < K) : ∃ c : ℝ, 0 < c ∧
    ∀ {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase}, auxiliaryFlow η V β → ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η) →
    ∀ {M : Set ExteriorAmbient} {R : ExteriorAmbient → ℝ} {τ : ℝ}, 0 < τ → τ ≤ 1 → (∀ X ∈ M, 1 ≤ ‖X‖) →
      scaledCharts M R C → (∀ X ∈ M, τ/4 ≤ R X) → (∀ X ∈ M, slopeAt M X (K/τ)) → freeBoundary M →
      (∀ X ∈ M, ‖X‖ = 1 → sphereCurve M X) →
      ∀ X ∈ M, ∃ Φ D y, surfaceChart M Φ D y ∧ Φ y = X ∧
        ∀ {s : ℝ} {u : Plane → ℝ} {u' : Plane →L[ℝ] ℝ}, |s| = 1 → HasFDerivWithinAt u u' D y →
          (X,(Ω X)⁻¹ • s • unitCross (fderiv ℝ Φ y)) ∈ V → (∀ v, |u' v| ≤ c*‖fderiv ℝ Φ y v‖) → |u y| < η →
          |u y| ≤ c*τ →
          let Γ := auxiliaryChartGraph β Φ (fun z => s • unitCross (fderiv ℝ Φ z)) u
          ∃ G' : Plane →L[ℝ] ExteriorAmbient, HasFDerivWithinAt Γ G' D y ∧ Injective G' ∧
            (∀ v, ‖G' v-fderiv ℝ Φ y v‖ ≤ 1/2*‖fderiv ℝ Φ y v‖) ∧
            (1 < ‖X‖ → 1 < ‖Γ y‖) ∧
            (‖X‖ = 1 → ‖Γ y‖ = 1 ∧ ∃ ν : Plane, fderiv ℝ Φ y ν = -X ∧
              (u' ν = 0 → ∃ l : ℝ, |l| ≤ 1/2 ∧ G' ν = (1-l) • -Γ y)) := by
  obtain ⟨c₁,hc₁,imm⟩ := scaled_chart_immersion hC
  obtain ⟨c₂,hc₂,side⟩ := slope_exterior hK
  refine ⟨min (min c₁ c₂) (1/(8*C^3)),by positivity,?_⟩
  set c := min (min c₁ c₂) (1/(8*C^3)) with ec
  have l₁ : c ≤ c₁ := (min_le_left _ _).trans (min_le_left _ _)
  have l₂ : c ≤ c₂ := (min_le_left _ _).trans (min_le_right _ _)
  have l₃ : c ≤ 1/(8*C^3) := min_le_right _ _
  intro η V β fl smooth M R τ ht ht1 ext charts low sl free curve X hX
  obtain ⟨Φ,D,y,ch,rfl,sc⟩ := charts X hX
  refine ⟨Φ,D,y,ch,rfl,?_⟩
  intro s u u' hs du hp bu hη hle Γ
  have R0 : 0 < R (Φ y) := by linarith [low _ hX]
  obtain ⟨n₁,n₂,n₃⟩ := chart_normal ch.smooth ch.inj
  let n := fun z => s • unitCross (fderiv ℝ Φ z)
  have unit : ∀ᶠ z in 𝓝 y, ‖n z‖ = 1 := by
    filter_upwards [n₂] with z hz
    rw [norm_smul,Real.norm_eq_abs,hs,hz,one_mul]
  have orth : ∀ᶠ z in 𝓝 y, ∀ v, ⟪n z,fderiv ℝ Φ z v⟫ = 0 := by
    filter_upwards [n₃] with z hz v
    rw [real_inner_smul_left,hz v,mul_zero]
  have dn : HasFDerivAt n (s • fderiv ℝ (fun z => unitCross (fderiv ℝ Φ z)) y) y :=
    (n₁.differentiableAt one_ne_zero).hasFDerivAt.const_smul s
  obtain ⟨G',dG,inj,close⟩ := imm fl smooth ht ht1 (low _ hX) (ext _ hX) sc hs du hp
    (fun v => (bu v).trans (mul_le_mul_of_nonneg_right l₁ (norm_nonneg _))) hη
    (hle.trans (mul_le_mul_of_nonneg_right l₁ ht.le))
  obtain ⟨sph,off⟩ := side fl ht ht1 (ext _ hX) (sl _ hX) (ch.normal orth.self_of_nhds) unit.self_of_nhds hp hη
    (hle.trans (mul_le_mul_of_nonneg_right l₂ ht.le))
  refine ⟨G',dG,inj,close,off,fun r => ⟨sph r,?_⟩⟩
  have o : ⟪Φ y,n y⟫ = 0 := free _ hX r _ (ch.normal orth.self_of_nhds)
  obtain ⟨ν,hν⟩ := tangent_of_orthogonal ch.inj unit.self_of_nhds orth.self_of_nhds
    (show ⟪n y,-Φ y⟫ = 0 by rw [inner_neg_right,real_inner_comm,o,neg_zero])
  refine ⟨ν,hν,fun neumann => ?_⟩
  have pr := sphere_curve_principal ch free (curve _ hX r) r dn unit orth hν
  set k := ⟪(s • fderiv ℝ (fun z => unitCross (fderiv ℝ Φ z)) y) ν,Φ y⟫ with hk
  refine ⟨k*u y,?_,chart_boundary_angle fl smooth (ch.smooth.differentiableAt (by norm_num))
    (uniqueDiffWithinAt_convex ch.convex ch.fat (subset_closure ch.mem)) r dn o du hp hη hν pr neumann dG⟩
  have k₁ : |k| ≤ C^3/R (Φ y) := by
    have h := normal_derivative_le (m := R (Φ y)/C) (B := C*R (Φ y)) (by positivity) sc.smooth sc.lower sc.second dn unit orth ν
    rw [hν,norm_neg,r,mul_one,show C*R (Φ y)/(R (Φ y)/C)^2 = C^3/R (Φ y) by field_simp] at h
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [r,mul_one]
    exact h
  have k₂ : C^3/R (Φ y) ≤ 4*C^3/τ := by
    rw [div_le_div_iff₀ R0 ht]
    nlinarith [mul_le_mul_of_nonneg_left (low _ hX) (pow_pos hC 3).le]
  rw [abs_mul]
  calc |k| * |u y| ≤ (4*C^3/τ)*(1/(8*C^3)*τ) := mul_le_mul (k₁.trans k₂)
        (hle.trans (mul_le_mul_of_nonneg_right l₃ ht.le)) (abs_nonneg _) (by positivity)
    _ = 1/2 := by field_simp; norm_num

end SteklovLean.Realization.Finite.StackOuter
