module

public import SteklovLean.Realization.Embedding.BridgeBands
public import SteklovLean.Realization.Embedding.SeamDense
public import SteklovLean.Realization.Finite.StackCurvatureExists

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! A point of a placed half bridge that is close to a point outside the seam cylinder is close to a point of the
seam. The height of the vertical chart is Lipschitz near the centre. -/
noncomputable section
open Set Filter Topology Metric Function
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Embedding
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.BridgeScale

private abbrev Plane := ℝ × ℝ
private abbrev E := ExteriorAmbient

theorem stackCutHeight_lipschitz : ∃ K : ℝ, 0 ≤ K ∧ ∀ (θ : Real.Angle) (b p : ℝ) (X Y : E),
    ‖X-stackPoint θ b p‖ ≤ 1/4 → ‖Y-stackPoint θ b p‖ ≤ 1/4 →
      |stackCutHeight θ b p X-stackCutHeight θ b p Y| ≤ K*‖X-Y‖ := by
  obtain ⟨K,_,hK,_,d₁,_,d₂⟩ := sphereChartInverse_uniform_derivatives
  refine ⟨K,hK,fun θ b p X Y hX hY => ?_⟩
  let T := (stackFrame θ b p).symm
  have eT (W : E) : stackCutFrame θ b p W = T W := by
    have h := stackCutFrame_frame θ b p (T W)
    rwa [(stackFrame θ b p).apply_symm_apply] at h
  have eZ : T (stackPoint θ b p) = sphereChartXAxis := (stackFrame θ b p).symm_apply_apply _
  have mem (W : E) (h : ‖W-stackPoint θ b p‖ ≤ 1/4) : T W ∈ closedBall sphereChartXAxis (1/4 : ℝ) := by
    rw [mem_closedBall,dist_eq_norm,← eZ,← map_sub,T.norm_map]; exact h
  have h := (convex_closedBall sphereChartXAxis (1/4 : ℝ)).norm_image_sub_le_of_norm_fderiv_le
    d₂ d₁ (mem Y hY) (mem X hX)
  rw [← map_sub,T.norm_map] at h
  unfold stackCutHeight
  rw [eT,eT]
  have := PiLp.norm_apply_le (sphereChartInverse (T X)-sphereChartInverse (T Y)) 2
  rw [Real.norm_eq_abs] at this
  exact this.trans h

/-- The points of a placed half bridge are close to its centre. -/
theorem patch_near {D : StackHalfBridge} {ρ : ℝ} (V : D.valid ρ) (hρ : 0 < ρ) (h8 : 8*ρ < 1/4)
    (rg : range (D.rectangle ρ) = extendedPatch D.χ D.a D.k D.c ρ D.B D.gap D.outer) (θ : Real.Angle) (b p : ℝ) :
    ∀ X ∈ D.patch ρ θ b p, ‖X-stackPoint θ b p‖ ≤ 15*ρ := by
  rintro _ ⟨W,hW,rfl⟩
  obtain ⟨⟨c1,c2,c3,c4,c5⟩,⟨d1,d2,d3,_⟩,hb,_⟩ := V
  change ‖stackFrame θ b p W-stackFrame θ b p sphereChartXAxis‖ ≤ _
  rw [← map_sub,LinearIsometryEquiv.norm_map]
  rw [rg] at hW
  exact half_patch_local c1 c2 c3 c4 c5 d1 d2 d3 hρ h8 hb hW

/-- **The detour through the seam.** -/
theorem seam_detour {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ) {A r C₁ β : ℝ}
    (hr : 0 < r) (hC₁ : 0 < C₁) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ c₀ Λ : ℝ, 0 < c₀ ∧ 0 < Λ ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (a c : ℝ) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ)
      (O : ℝ → Plane → ℝ), halfTubeData A r τ a c β B v → halfOuterSize C₁ τ B v O →
      let D := halfBridgeOf χ a c B v O
      let ρ := Real.sqrt τ
      D.valid ρ → ∀ (θ : Real.Angle) (b p : ℝ), ∀ X ∈ D.patch ρ θ b p, ∀ Y : E, ‖X-Y‖ ≤ c₀*ρ →
        4*ρ ≤ stackRadius θ b p Y → ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∃ z ∈ halfPlane, flatRadius z = 4*ρ ∧
          ‖X-stackFrame θ b p (collarGraph D ρ e z)‖ ≤ Λ*‖X-Y‖ := by
  obtain ⟨C,hC,lip⟩ := half_collar_lipschitz hc he hs hn hm (A := A) hr hC₁ hβ hβ1 one_pos
  obtain ⟨L,hL,rad⟩ := stackRadius_lipschitz
  refine ⟨min 1 (1/(8*(L+1))),C*(L+1),by positivity,by positivity,?_⟩
  have hlim : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0) |>.tendsto
  filter_upwards [lip,self_mem_nhdsWithin,hlim.eventually (gt_mem_nhds (show (0:ℝ) < 1/100 by norm_num))]
    with τ lip ht sm
  change 0 < τ at ht
  intro a c B v O d₁ d₂ D ρ V θ b p X hX Y near hY
  have hρ : 0 < ρ := Real.sqrt_pos.mpr ht
  have ρ1 : ρ < 1/100 := sm
  have rg : range (D.rectangle ρ) = extendedPatch D.χ D.a D.k D.c ρ D.B D.gap D.outer := valid_range V
  have nX := patch_near V hρ (by linarith) rg θ b p X hX
  set d := ‖X-Y‖
  have d0 : 0 ≤ d := norm_nonneg _
  have near₁ : d ≤ ρ := near.trans ((mul_le_mul_of_nonneg_right (min_le_left _ _) hρ.le).trans_eq (one_mul _))
  have near₂ : (L+1)*d ≤ ρ/8 := by
    have h := near.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hρ.le)
    calc (L+1)*d ≤ (L+1)*(1/(8*(L+1))*ρ) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = ρ/8 := by field_simp
  have nY : ‖Y-stackPoint θ b p‖ ≤ 1/4 := by
    have h := norm_sub_le_norm_sub_add_norm_sub Y X (stackPoint θ b p)
    rw [norm_sub_rev Y X] at h
    change _ ≤ d+_ at h
    linarith
  have hr := (rad θ b p X Y (by linarith) nY).2
  have lX : 4*ρ-(L+1)*d ≤ stackRadius θ b p X := by
    have := (abs_le.mp hr).1
    change -(L*d) ≤ _ at this
    linarith
  obtain ⟨W,hW,eW⟩ := hX
  have eR : stackRadius θ b p X = flatRadius (chartPlane W) := by
    rw [← eW]; unfold stackRadius; rw [LinearIsometryEquiv.symm_apply_apply]
  rw [eR] at lX
  have V' := V
  obtain ⟨⟨c1,c2,c3,c4,c5⟩,⟨v1,v2,v3,v4⟩,_,_⟩ := V'
  have collar (e : ℝ) (he : e = 1 ∨ e = -1) (hWe : W ∈ collarImage ρ (D.collar ρ e)) :
      ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∃ z ∈ halfPlane, flatRadius z = 4*ρ ∧
          ‖X-stackFrame θ b p (collarGraph D ρ e z)‖ ≤ C*(L+1)*d := by
    obtain ⟨x,hx,rfl⟩ := hWe
    have h0 : 0 ≤ articlePregluingRadiusSq x := by unfold articlePregluingRadiusSq; positivity
    have rx : flatRadius x ≤ 4*ρ := (Real.sqrt_le_left (by positivity)).mpr hx.2.2
    have cp : chartPlane (collarGraph D ρ e x) = x := (plane_collar (by linarith) rx).1
    change 4*ρ-(L+1)*d ≤ flatRadius (chartPlane (collarGraph D ρ e x)) at lX
    rw [cp] at lX
    have rp : 0 < flatRadius x := by linarith
    let t := 4*ρ/flatRadius x
    have t1 : 1 ≤ t := (one_le_div rp).mpr rx
    have rz : flatRadius (t • x) = 4*ρ := by
      rw [flatRadius_smul (by linarith)]; exact div_mul_cancel₀ _ rp.ne'
    have hz : t • x ∈ halfCollar ρ := by
      refine ⟨mul_nonneg (by linarith) hx.1,?_⟩
      have es : flatRadius (t • x)^2 = articlePregluingRadiusSq (t • x) :=
        Real.sq_sqrt (by unfold articlePregluingRadiusSq; positivity)
      rw [← es,rz]
      exact ⟨pow_le_pow_left₀ hρ.le (by linarith) 2,le_rfl⟩
    have nx : ‖x‖ ≤ flatRadius x := (physicalRadiusFlatDisplacement_norm_bounds x).1
    have dxz : ‖x-t • x‖ ≤ (L+1)*d := by
      have e₁ : x-t • x = -((t-1) • x) := by rw [sub_smul,one_smul]; abel
      rw [e₁,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
      refine (mul_le_mul_of_nonneg_left nx (by linarith)).trans ?_
      have e₂ : (t-1)*flatRadius x = 4*ρ-flatRadius x := by
        rw [sub_mul,one_mul]; congr 1; exact div_mul_cancel₀ _ rp.ne'
      linarith
    have he' : |e| = 1 := by rcases he with rfl | rfl <;> norm_num
    refine ⟨e,he,t • x,hz.1,rz,?_⟩
    rw [← eW,← map_sub,LinearIsometryEquiv.norm_map]
    refine ((lip a c B v O d₁ d₂ e he').2 x hx _ hz (dxz.trans near₂)).trans ?_
    calc C*‖x-t • x‖ ≤ C*((L+1)*d) := mul_le_mul_of_nonneg_left dxz hC.le
      _ = _ := by ring
  rw [rg] at hW
  rcases hW with (hW | hW) | hW
  · exfalso
    obtain ⟨s,φ,hφ,hu,rfl⟩ := hW
    have dev := abs_le.mp (forced_deviation c1 c2 c3 c4 c5 v1 v2 v3 s hφ)
    have ch : D.a*1 ≤ D.a*Real.cosh s := mul_le_mul_of_nonneg_left (Real.one_le_cosh _) v1.le
    have r0 : 0 ≤ forcedFactor D.χ D.a D.k D.c s φ := by linarith [dev.1]
    have := core_radius (D := D) (x := (s,φ)) hφ r0 (hu.trans_lt (by linarith))
    change 4*ρ-(L+1)*d ≤ flatRadius (chartPlane (coreChart D (s,φ))) at lX
    rw [this] at lX
    have hu : forcedFactor D.χ D.a D.k D.c s φ ≤ ρ := hu
    linarith
  · exact collar 1 (.inl rfl) hW
  · exact collar (-1) (.inr rfl) hW

end SteklovLean.Realization.Embedding
