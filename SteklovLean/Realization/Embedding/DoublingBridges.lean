module

public import SteklovLean.Realization.Embedding.DoublingTube
public import SteklovLean.Realization.Embedding.FullPatchPair
public import SteklovLean.Realization.Embedding.SeamDetour
public import SteklovLean.Realization.Finite.DoublingFullSeam

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The bridges of the doublings, placed in space, satisfy `bridgeTube`. -/
noncomputable section
open Set Filter Topology Metric Function Asymptotics
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Embedding
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale
open SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.ForceBallField

private abbrev Plane := ℝ × ℝ
private abbrev E := ExteriorAmbient
local notation "proj" => articlePregluingVerticalGraphProjection

/-- A unit normal read in the coordinates of a rigid motion. -/
theorem unitNormalOn.pull {Q : Set E} {ν : E → E} (h : unitNormalOn Q ν) (T : E ≃ₗᵢ[ℝ] E) (p : E) :
    unitNormalOn {X | p+T X ∈ Q} fun X => T.symm (ν (p+T X)) := by
  have cont : Continuous fun X => p+T X := continuous_const.add T.continuous
  refine ⟨T.symm.continuous.comp_continuousOn (h.1.comp cont.continuousOn fun _ hX => hX),fun X hX => ?_⟩
  obtain ⟨n₁,n₂⟩ := h.2 _ hX
  refine ⟨by rw [LinearIsometryEquiv.norm_map]; exact n₁,?_⟩
  have lim : Tendsto (fun Y => p+T Y) (𝓝[{X | p+T X ∈ Q}] X) (𝓝[Q] (p+T X)) :=
    tendsto_nhdsWithin_iff.mpr ⟨cont.continuousAt.mono_left nhdsWithin_le_nhds,self_mem_nhdsWithin⟩
  have o := (IsLittleO.comp_tendsto n₂ lim).trans_isBigO (IsBigO.of_bound (g := fun Y => Y-X) 1
    (Eventually.of_forall fun Y => by
      change ‖p+T Y-(p+T X)‖ ≤ _
      rw [add_sub_add_left_eq_sub,← map_sub,LinearIsometryEquiv.norm_map,one_mul]))
  refine o.congr_left fun Y => ?_
  change ⟪p+T Y-(p+T X),ν (p+T X)⟫ = ⟪Y-X,T.symm (ν (p+T X))⟫
  rw [add_sub_add_left_eq_sub,← map_sub,← T.inner_map_map (Y-X),T.apply_symm_apply]

theorem flatRadius_norm (x : Plane) : flatRadius x = ‖toComplex x‖ := (toComplex_norm_eq x).symm

theorem flatRadius_sub_le (x y : Plane) : flatRadius y-flatRadius x ≤ 2*‖x-y‖ := by
  rw [flatRadius_norm,flatRadius_norm]
  refine (norm_sub_norm_le _ _).trans ?_
  rw [← map_sub,norm_sub_rev x y]
  exact toComplex_norm _

/-- **The detour through the seam of a full bridge.** -/
theorem full_detour {N r : ℝ} (hN : 1 ≤ N) :
    ∃ Λ : ℝ, 0 < Λ ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ T : FullBridge, fullBridgeData N r τ T →
      ∀ {P : Set E} {μ : E → E}, unitNormalOn P μ → T.patch (Real.sqrt τ) ⊆ P →
      ∀ X ∈ T.patch (Real.sqrt τ), ∀ Y : E, ‖X-Y‖ ≤ 1/32*Real.sqrt τ → 4*Real.sqrt τ ≤ flatRadius (proj Y) →
        ∃ Z ∈ T.patch (Real.sqrt τ), flatRadius (proj Z) = 4*Real.sqrt τ ∧ ‖X-Z‖ ≤ Λ*‖X-Y‖ := by
  obtain ⟨K,hK,collar⟩ := full_collar_pair (r := r) hN
  refine ⟨K*2,by positivity,?_⟩
  filter_upwards [collar,self_mem_nhdsWithin] with τ collar ht T data P μ hμ hM X hX Y near far
  have collar := collar T data
  obtain ⟨⟨V,-⟩,-⟩ := data
  obtain ⟨⟨c1,c2,c3,c4,c5⟩,⟨d1,d2,d3,d4⟩,-⟩ := V
  set ρ := Real.sqrt τ
  have ρ0 : 0 < ρ := Real.sqrt_pos.mpr ht
  have low : 4*ρ-2*‖X-Y‖ ≤ flatRadius (proj X) := by
    have h₁ := flatRadius_sub_le (proj X) (proj Y)
    have h₂ := horizontal_le (X := X) (Y := Y) rfl rfl
    linarith
  have side (e : ℝ) (he : |e| = 1) (hP : flatGraph (T.f e) '' fullAnnulus ρ ⊆ T.patch ρ)
      (h : X ∈ flatGraph (T.f e) '' fullAnnulus ρ) :
      ∃ Z ∈ T.patch ρ, flatRadius (proj Z) = 4*ρ ∧ ‖X-Z‖ ≤ K*2*‖X-Y‖ := by
    obtain ⟨x,hx,rfl⟩ := h
    rw [proj_graph] at low
    have hx' := hx
    rw [fullAnnulus_ring ρ0] at hx'
    have rx : flatRadius x ≤ 4*ρ := by rw [flatRadius_norm]; exact hx'.2
    have rp : 0 < flatRadius x := by linarith
    let t := 4*ρ/flatRadius x
    have t1 : 1 ≤ t := (one_le_div rp).mpr rx
    have rz : flatRadius (t • x) = 4*ρ := by
      rw [flatRadius_smul (by linarith)]; exact div_mul_cancel₀ _ rp.ne'
    have hz : t • x ∈ planeRing false ρ := by
      change ρ ≤ ‖toComplex (t • x)‖ ∧ ‖toComplex (t • x)‖ ≤ 4*ρ
      rw [← flatRadius_norm,rz]
      exact ⟨by linarith,le_rfl⟩
    have dxz : ‖x-t • x‖ ≤ 2*‖flatGraph (T.f e) x-Y‖ := by
      have e₁ : x-t • x = -((t-1) • x) := by rw [sub_smul,one_smul]; abel
      rw [e₁,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
      refine (mul_le_mul_of_nonneg_left (physicalRadiusFlatDisplacement_norm_bounds x).1 (by linarith)).trans ?_
      have e₂ : (t-1)*flatRadius x = 4*ρ-flatRadius x := by
        rw [sub_mul,one_mul]; congr 1; exact div_mul_cancel₀ _ rp.ne'
      change (t-1)*flatRadius x ≤ _
      linarith
    have b := (collar e he hμ (fun y hy => hM (hP (mem_image_of_mem _ (by rwa [fullAnnulus_ring ρ0]))))
      x hx' _ hz (by linarith)).1
    refine ⟨flatGraph (T.f e) (t • x),hP (mem_image_of_mem _ (by rwa [fullAnnulus_ring ρ0])),
      by rw [proj_graph]; exact rz,b.trans ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left dxz hK.le
  rcases hX with (hX | hX) | hX
  · exfalso
    obtain ⟨⟨⟨σ,φ⟩,hr⟩,rfl⟩ := hX
    change fullRadius T.χ T.a T.k T.b T.c (σ,φ) ≤ ρ at hr
    have r0 := (cosh_radius_comparison c1 c2 c3 c4 c5 d1 d2 d3 σ φ).1
    change _ ≤ flatRadius (proj (fullPoint T.χ T.a T.k T.b T.c T.B (σ,φ))) at low
    rw [full_projection,flatRadius_fullRay r0.le] at low
    linarith
  · exact side 1 abs_one (fun Z hZ => .inl (.inr hZ)) hX
  · exact side (-1) (by norm_num) (fun Z hZ => .inr hZ) hX

/-- **A half bridge**, placed by a rotation. -/
theorem half_bridge_tube {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ) {A r C₁ β : ℝ}
    (hr : 0 < r) (hC₁ : 0 < C₁) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ c₀ K₀ Λ : ℝ, 0 < c₀ ∧ 0 < K₀ ∧ 0 < Λ ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (a c : ℝ) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ)
      (O : ℝ → Plane → ℝ), halfTubeData A r τ a c β B v → halfOuterSize C₁ τ B v O →
      let D := halfBridgeOf χ a c B v O
      let ρ := Real.sqrt τ
      D.valid ρ → ∀ (L : E ≃ₗᵢ[ℝ] E) {S : Set E} {ν : E → E}, unitNormalOn S ν → L '' range (D.rectangle ρ) ⊆ S →
        bridgeTube c₀ K₀ Λ τ ν (L '' range (D.rectangle ρ)) (L sphereChartXAxis)
          fun X => flatRadius (chartPlane (L.symm X)) := by
  obtain ⟨c₄,K₄,hc₄,hK₄,patch⟩ := half_patch_pair hc he hs hn hm (A := A) hr hC₁ hβ hβ1
  obtain ⟨c₅,Λ,hc₅,hΛ,detour⟩ := seam_detour hc he hs hn hm (A := A) hr hC₁ hβ hβ1
  refine ⟨min c₄ c₅,K₄,Λ,by positivity,hK₄,hΛ,?_⟩
  have hrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0)
      |>.tendsto
  filter_upwards [patch,detour,self_mem_nhdsWithin,hrt.eventually_lt_const (show (0:ℝ) < 1/64 by norm_num)]
    with τ patch detour ht ρ1 a c B v O data size D ρ V L S ν hν sub
  have hρ : 0 < ρ := Real.sqrt_pos.mpr ht
  change ρ < 1/64 at ρ1
  have rg := valid_range V
  obtain ⟨⟨c1,c2,c3,c4,c5⟩,⟨d1,d2,d3,_⟩,hb,_⟩ := id V
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨W,hW,rfl⟩
    rw [← map_sub,LinearIsometryEquiv.norm_map]
    rw [rg] at hW
    exact half_patch_local c1 c2 c3 c4 c5 d1 d2 d3 hρ (by linarith) hb hW
  · intro X hX Y hY near
    refine pair_place (κ := K₄/τ) (c := c₄*τ) (M := range (D.rectangle ρ)) L (fun {Q μ} hμ sub X hX Y hY near => ?_)
      hν sub X hX Y hY (near.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (le_of_lt ht)))
    rw [rg] at hX hY sub
    exact patch _ _ _ _ _ data size hb hμ sub X hX Y hY near
  · rintro _ ⟨W,hW,rfl⟩ Y near far
    let T := stackFrame 0 0 0
    obtain ⟨e,he',z,hz,rz,dz⟩ := detour a c B v O data size V 0 0 0 (T W) ⟨W,hW,rfl⟩ (T (L.symm Y)) (by
      rw [← map_sub,LinearIsometryEquiv.norm_map,← LinearIsometryEquiv.norm_map L,map_sub,L.apply_symm_apply]
      exact near.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hρ.le)) (by
      change _ ≤ flatRadius (chartPlane (T.symm (T (L.symm Y))))
      rw [T.symm_apply_apply]
      exact far)
    change ‖T W-T _‖ ≤ Λ*‖T W-T _‖ at dz
    rw [← map_sub,← map_sub,LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map] at dz
    have hzc : z ∈ halfCollar ρ := by
      refine ⟨hz,?_⟩
      have es : flatRadius z^2 = articlePregluingRadiusSq z :=
        Real.sq_sqrt (by unfold articlePregluingRadiusSq; positivity)
      change flatRadius z = 4*ρ at rz
      rw [← es,rz]
      exact ⟨pow_le_pow_left₀ hρ.le (by linarith) 2,le_rfl⟩
    have mem : collarGraph D ρ e z ∈ range (D.rectangle ρ) := by
      rw [rg]
      rcases he' with rfl | rfl
      · exact .inl (.inr ⟨z,hzc,rfl⟩)
      · exact .inr ⟨z,hzc,rfl⟩
    refine ⟨L (collarGraph D ρ e z),mem_image_of_mem _ mem,?_,?_⟩
    · change flatRadius (chartPlane (L.symm (L _))) = _
      rw [L.symm_apply_apply,(plane_collar (by linarith) rz.le).1]
      exact rz
    · rw [← map_sub,LinearIsometryEquiv.norm_map]
      refine dz.trans (le_of_eq ?_)
      congr 1
      rw [← LinearIsometryEquiv.norm_map L,map_sub,L.apply_symm_apply]

/-- **The full bridges of the doublings.** -/
theorem matched_full_tube (γ b : ℕ) [NeZero γ] [NeZero b] {χ : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x)
    (hm : 0 < forceMass χ) {α K : ℝ} (hK : 0 < K) (ha : 0 < α) (ha1 : α < 1) :
    ∃ c₀ K₀ Λ : ℝ, 0 < c₀ ∧ 0 < K₀ ∧ 0 < Λ ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F →
      let A := referenceData γ b d z
      let τ := referenceWaist γ b d
      ∀ (hu : 0 < realizationCriticalParameter d) (hu1 : realizationCriticalParameter d < 1) (h : fullGraphs A τ d),
        h.ordered → ∀ (i : ZMod γ) (B gap : Plane → ℝ), fullMatchedData A τ d α K i B gap →
        ∀ {S : Set E} {ν : E → E}, unitNormalOn S ν → range (h.cylinder hu hu1 i B gap χ) ⊆ S →
        bridgeTube c₀ K₀ Λ τ ν (range (h.cylinder hu hu1 i B gap χ)) (centrePoint A (.inl i))
          (centreRadius A (.inl i)) := by
  obtain ⟨N,r,hN,hr,data⟩ := matched_full_bridge_data γ b hc he hs hn hm hK ha ha1
  obtain ⟨c₁,K₁,hc₁,hK₁,patch⟩ := full_patch_pair hc he hs hm hN hr
  obtain ⟨Λ,hΛ,detour⟩ := full_detour (r := r) hN
  have gp := half_pos (doublingSourceGamma_pos γ b)
  obtain ⟨_,_,win⟩ := matched_normal_window γ b one_pos one_pos
  refine ⟨min c₁ (1/32),K₁,Λ,by positivity,hK₁,hΛ,?_⟩
  filter_upwards [data,win,waist_eventually gp patch,waist_eventually gp detour,
    waist_eventually gp (full_model_valid (U := ZMod γ) (V := ZMod b) hK),
    matched_fullShellControl γ b (by norm_num : (0:ℝ) < 1/2),
    waist_eventually gp (fullGraphs.cylinder_bound (U := ZMod γ) (V := ZMod b) K hK),self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d data win patch detour val ctl near hd hd1 F hF z hz A τ hu hu1 h ho i B gap hB S ν hν sub
  change 0 < d at hd
  obtain ⟨hv,_⟩ := win F hF z hz
  obtain ⟨z₃,h₃,_,ctl⟩ := ctl F hF
  obtain rfl : z₃ = z := Subtype.ext (h₃.trans hz.symm)
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  have dat := data F hF _ hz hu hu1 h ho i B gap hB
  obtain ⟨-,eP⟩ := val _ hv hu hu1 h ho i α B gap hB χ hc he hs hn hm
  have nr := near _ hv (critical_neck_lower hd hd1) ctl hu hu1 h ho i α B gap hB χ hc he hs hn hm
  let T := fullModel h hu hu1 i B gap χ
  let L := fullAxesAt A hu hu1 i
  let p := centrePoint A (.inl i)
  have rad (X : E) : centreRadius A (.inl i) (p+L X) = flatRadius (proj X) := by
    rw [← fullCoord_radius hu hu1 i]
    change flatRadius (proj ((fullPlace hu hu1 (A.fullPole i).val).symm (fullPlace hu hu1 (A.fullPole i).val X))) = _
    rw [Homeomorph.symm_apply_apply]
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨q,rfl⟩
    rw [← dist_eq_norm]
    exact nr q
  all_goals
    rw [eP] at sub ⊢
    have hμ := unitNormalOn.pull hν L p
    have sub' : T.patch (Real.sqrt τ) ⊆ {X | p+L X ∈ S} := fun X hX => sub (mem_image_of_mem _ hX)
  · rintro _ ⟨X,hX,rfl⟩ _ ⟨Y,hY,rfl⟩ near
    rw [add_sub_add_left_eq_sub,← map_sub,LinearIsometryEquiv.norm_map] at near
    have res := (patch _ hv T rfl dat hμ sub' X hX Y hY
      (near.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ht.le))).isometry L p
    rwa [L.apply_symm_apply,L.apply_symm_apply] at res
  · rintro _ ⟨X,hX,rfl⟩ Y near far
    let Y' := L.symm (Y-p)
    have eY : Y = p+L Y' := by unfold Y'; rw [L.apply_symm_apply]; abel
    have eN : ‖p+L X-Y‖ = ‖X-Y'‖ := by rw [eY,add_sub_add_left_eq_sub,← map_sub,LinearIsometryEquiv.norm_map]
    change ‖p+L X-Y‖ ≤ _ at near
    rw [eY,rad] at far
    rw [eN] at near
    obtain ⟨Z,hZ,rZ,dZ⟩ := detour _ hv T dat hμ sub' X hX Y'
      (near.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _))) far
    refine ⟨p+L Z,mem_image_of_mem _ hZ,(rad Z).trans rZ,?_⟩
    change ‖p+L X-(p+L Z)‖ ≤ Λ*‖p+L X-Y‖
    rw [eN,add_sub_add_left_eq_sub,← map_sub,LinearIsometryEquiv.norm_map]
    exact dZ

end SteklovLean.Realization.Embedding
