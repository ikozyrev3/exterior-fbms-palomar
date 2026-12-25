module

public import SteklovLean.Realization.Flux.GlobalHeight

@[expose] public section

/-!
# The flux through the cuts of the graph of a global height

`full_cap_force`, `half_cap_force`: let the graph of a small global height `w` over `M` solve `Ω r² H = q`, with `q = 0` on the two
tails of a bridge. Then the flux of a Killing field through the two cuts of the graph is the flux out of its core.
`core_source`: the equation on the core in the form that is used in the pairing. The source on the core is given with respect
to the normal of the bridge.
-/

noncomputable section
open Set Filter Topology Metric Function MeasureTheory intervalIntegral
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Flux
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
  SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.FreeBoundary
local notation "Plane" => ℝ × ℝ
local notation "E3" => ExteriorAmbient
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

theorem trace_smul (c : ℝ) (N : E3) (Φ : Plane → E3) (y : Plane) : secondTrace (c • N) Φ y = c*secondTrace N Φ y := by
  unfold secondTrace AnnulusGraph.traceForm
  simp only [real_inner_smul_left]
  ring

theorem trace_germ {Φ Ψ : Plane → E3} {y : Plane} (e : Φ =ᶠ[𝓝 y] Ψ) (N : E3) : secondTrace N Φ y = secondTrace N Ψ y := by
  unfold secondTrace
  rw [e.fderiv_eq,e.fderiv.fderiv_eq]

theorem unitCross_ne_zero {G : Plane →L[ℝ] E3} (inj : Injective G) : unitCross G ≠ 0 :=
  smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (crossOf_ne_zero inj))) (crossOf_ne_zero inj)

/-! ### Rings are connected -/

theorem ring_connected {r₁ r₂ : ℝ} (h₁ : 0 < r₁) : IsPreconnected (ring r₁ r₂) := by
  have e : ring r₁ r₂ = (fun z : Plane => z.2 • cutNormal z.1) '' (univ ×ˢ Ioo r₁ r₂) := by
    ext x
    constructor
    · intro hx
      refine ⟨((fullAngle x).toReal,flatRadius x),⟨mem_univ _,hx⟩,?_⟩
      have h := fullRay_angle x
      unfold fullRay at h
      rw [← Real.Angle.coe_toReal (fullAngle x),Real.Angle.cos_coe,Real.Angle.sin_coe] at h
      exact h
    · rintro ⟨z,⟨-,hz⟩,rfl⟩
      have r := flatRadius_cut (h₁.trans hz.1) z.1
      exact ⟨by simp only [r]; exact hz.1,by simp only [r]; exact hz.2⟩
  rw [e]
  refine (isPreconnected_univ.prod isPreconnected_Ioo).image _ (Continuous.continuousOn ?_)
  unfold cutNormal
  fun_prop

theorem halfRing_connected {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h : r₁ < r₂) : IsPreconnected (halfRingOpen r₁ r₂) := by
  obtain ⟨c,s⟩ := ring_ray h₁ h
  exact c.subset_closure (fun x hx => ⟨hx.1.le,hx.2⟩) fun x hx => s ⟨hx.1,hx.2.1.le,hx.2.2.le⟩

/-! ### The core -/

theorem place_deriv {Y : Plane → E3} {p : E3} {L : E3 ≃ₗᵢ[ℝ] E3} {y : Plane} (h : DifferentiableAt ℝ (fun z => p+L (Y z)) y) :
    DifferentiableAt ℝ Y y ∧ ∀ v, fderiv ℝ (fun z => p+L (Y z)) y v = L (fderiv ℝ Y y v) := by
  have dY : DifferentiableAt ℝ Y y := by
    refine (L.symm.toContinuousLinearEquiv.differentiableAt.comp y (h.sub_const p)).congr_of_eventuallyEq
      (Eventually.of_forall fun z => ?_)
    change Y z = L.symm (p+L (Y z)-p)
    rw [add_sub_cancel_left,L.symm_apply_apply]
  refine ⟨dY,fun v => ?_⟩
  have := ((L.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp y dY.hasFDerivAt).const_add p).fderiv
  change fderiv ℝ (fun z => p+L (Y z)) y = _ at this
  rw [this]; rfl

/-- The normal field on the core has one sign. -/
theorem core_sign {M : Set E3} {ν : E3 → E3} (hν : unitNormalOn M ν) {r : E3 → ℝ} {half : Bool} {S C : ℝ} (hS : 0 < S)
    {Y : Plane → E3} {p : E3} {L : E3 ≃ₗᵢ[ℝ] E3} (ch : coreCharted M r half S C Y p L) :
    ∃ s : ℝ, |s| = 1 ∧ ∀ y ∈ coreStrip half S, ν (p+L (Y y)) = s • unitCross (fderiv ℝ (fun z => p+L (Y z)) y) := by
  have pre : IsPreconnected (coreStrip half S) := by
    refine isPreconnected_Icc.prod ?_
    cases half
    · exact isPreconnected_Ioo
    · exact isPreconnected_Icc
  have ne : (coreStrip half S).Nonempty := by
    refine ⟨(0,0),coreStrip_sub half ⟨⟨by linarith,hS.le⟩,?_⟩⟩
    have := Real.pi_pos
    cases half <;> constructor <;> simp [coreAngle] <;> linarith
  exact sign_const hν (Φ := fun z => p+L (Y z)) pre ne (fun y hy => (ch y hy).2.1.continuousAt.continuousWithinAt)
    (fun y hy => ((ch y hy).2.1.fderiv_right (m := 2) (by norm_num)).continuousAt.continuousWithinAt)
    (fun y hy => chart_point (ch y hy).1) (fun y hy => (ch y hy).1.inj)
    fun y hy => (ch y hy).1.orthogonal (hν.2 _ (chart_point (ch y hy).1)).2

/-- **The equation on the core.** The function `g` is the source with respect to the normal `L(unitCross DY)` of the bridge. -/
theorem core_source {M : Set E3} {ν : E3 → E3} {r w q : E3 → ℝ} {β : Phase × ℝ → Phase} (eq : sourceEq M β ν r w q) {half : Bool}
    {S C : ℝ} {Y : Plane → E3} {p : E3} {L : E3 ≃ₗᵢ[ℝ] E3} (ch : coreCharted M r half S C Y p L) {s : ℝ} (hs : |s| = 1)
    (sgn : ∀ y ∈ coreStrip half S, ν (p+L (Y y)) = s • unitCross (fderiv ℝ (fun z => p+L (Y z)) y)) {g : Plane → ℝ}
    (hq : ∀ y ∈ Ioo (-S) S ×ˢ Ioo (-coreAngle half) (coreAngle half), ∀ k : ℝ, |k| = 1 →
      ν (p+L (Y y)) = k • L (unitCross (fderiv ℝ Y y)) → q (p+L (Y y)) = k*g y) :
    let Γ := correctedMap Y p L β s fun y => w (p+L (Y y))
    ∀ y ∈ Ioo (-S) S ×ˢ Ioo (-coreAngle half) (coreAngle half),
      secondTrace (coreNormal Γ L (coreStrip half S) y) Γ y*(Ω (p+L (Y y))*r (p+L (Y y))^2) = g y := by
  intro Γ y hy
  have nh := coreStrip_nhds hy
  have my := mem_of_mem_nhds nh
  obtain ⟨c₂,c₃,-,-⟩ := ch y my
  have inD : y ∈ interior (coreDomainOf half) := mem_interior_iff_mem_nhds.mpr (mem_of_superset nh coreStrip_domain)
  have e : Γ =ᶠ[𝓝 y] graphOver β ν w ∘ fun z => p+L (Y z) := by
    filter_upwards [nh] with z hz
    simp only [comp_apply,graphOver,sgn z hz]
    rfl
  have key := eq _ _ y c₂ c₃ inD s hs (sgn y my)
  rw [← e.fderiv_eq,← trace_germ e,trace_smul] at key
  obtain ⟨σ,σ1,pl⟩ := crossOf_place L
  have n₁ := (pl (fderiv ℝ Y y) _ (place_deriv (c₃.differentiableAt (by norm_num))).2).2
  have n₂ : unitCross (fderiv ℝ Γ y) = σ • coreNormal Γ L (coreStrip half S) y :=
    (pl (modelDiff Γ L (coreStrip half S) y) _ fun v => by
      change _ = L (L.symm (fderivWithin ℝ Γ (coreStrip half S) y v))
      rw [L.apply_symm_apply,fderivWithin_of_mem_nhds nh]).2
  have σ' : |σ| = 1 := by
    have : |σ| * |σ| = 1 := by rw [abs_mul_abs_self,σ1]
    nlinarith [abs_nonneg σ]
  have s1 : s*s = 1 := by nlinarith [sq_abs s]
  have q₁ := hq y hy (s*σ) (by rw [abs_mul,hs,σ',one_mul]) (by rw [sgn y my,n₁,smul_smul])
  rw [n₂,trace_smul,q₁] at key
  have h := congrArg (fun t => s*σ*t) key
  set X := secondTrace (coreNormal Γ L (coreStrip half S) y) Γ y*(Ω (p+L (Y y))*r (p+L (Y y))^2)-g y with hX
  linear_combination h-X*(σ*σ)*s1-X*σ1

/-! ### The tails -/

/-- The normal field on a tail has one sign. -/
theorem side_sign {M : Set E3} {ν : E3 → E3} (hν : unitNormalOn M ν) {r : E3 → ℝ} {Φ : ℝ → Plane → E3} {D O : Set Plane} {C : ℝ}
    (uD : UniqueDiffOn ℝ D) (hO : IsOpen O) (ch : sideCharted M r Φ D (D ∩ O) C) (pre : IsPreconnected (D ∩ O)) (ne : (D ∩ O).Nonempty)
    {d : ℝ} (hd : d = 1 ∨ d = -1) :
    ∃ s : ℝ, |s| = 1 ∧ ∀ x ∈ D ∩ O, ν (Φ d x) = s • unitCross (fderivWithin ℝ (Φ d) D x) := by
  have de {x : Plane} (hx : x ∈ D ∩ O) {Ψ : Plane → E3} (c₃ : ContDiffAt ℝ 3 Ψ x) (e : Φ d =ᶠ[𝓝[D] x] Ψ) :
      fderivWithin ℝ (Φ d) D x = fderiv ℝ Ψ x := by
    rw [e.fderivWithin_eq (e.self_of_nhdsWithin hx.1)]
    exact (c₃.differentiableAt (by norm_num)).fderivWithin (uD x hx.1)
  have sm : ContDiffOn ℝ 2 (Φ d) (D ∩ O) := fun x hx => by
    obtain ⟨-,-,Ψ,c₃,e,-,-⟩ := ch d hd x hx
    exact ((c₃.of_le (by norm_num)).contDiffWithinAt.congr_of_eventuallyEq e (e.self_of_nhdsWithin hx.1)).mono inter_subset_left
  have cG : ContinuousOn (fun x => fderivWithin ℝ (Φ d) D x) (D ∩ O) :=
    (sm.continuousOn_fderivWithin (uD.inter hO) (by norm_num)).congr fun x hx => (fderivWithin_inter (hO.mem_nhds hx.2)).symm
  refine sign_const hν pre ne sm.continuousOn cG (fun x hx => ?_) (fun x hx => ?_) fun x hx v => ?_ <;>
    obtain ⟨-,-,Ψ,c₃,e,-,c₂⟩ := ch d hd x hx
  · rw [e.self_of_nhdsWithin hx.1]; exact chart_point c₂
  · rw [de hx c₃ e]; exact c₂.inj
  · rw [de hx c₃ e,e.self_of_nhdsWithin hx.1]
    exact c₂.orthogonal (hν.2 _ (chart_point c₂)).2 v

/-- The signs on the core and on a tail. -/
theorem sign_transition {Φ₁ Φ₂ : Plane → E3} {T : Plane → Plane} {y : Plane} {s s₂ d : ℝ} {N : E3} (e : Φ₁ =ᶠ[𝓝 y] Φ₂ ∘ T)
    (hT : DifferentiableAt ℝ T y) (hΦ : DifferentiableAt ℝ Φ₂ (T y)) (hd : |d| = 1) (det : 0 < d*planeDet (fderiv ℝ T y))
    (inj : Injective (fderiv ℝ Φ₂ (T y))) (h₁ : N = s • unitCross (fderiv ℝ Φ₁ y)) (h₂ : N = s₂ • unitCross (fderiv ℝ Φ₂ (T y))) :
    s₂ = s*d := by
  rw [e.fderiv_eq,fderiv_comp y hΦ hT,unitCross_comp _ hd det,smul_smul,h₂] at h₁
  exact smul_left_injective ℝ (unitCross_ne_zero inj) h₁

/-- **Minimality of the graph over a tail**, where the source vanishes. -/
theorem side_minimal {M : Set E3} {ν : E3 → E3} {r w q : E3 → ℝ} {β : Phase × ℝ → Phase} (eq : sourceEq M β ν r w q)
    {Φ : ℝ → Plane → E3} {D O : Set Plane} {C : ℝ} (ch : sideCharted M r Φ D (D ∩ O) C) {d s : ℝ}
    (hd : d = 1 ∨ d = -1) (hs : |s| = 1) (sgn : ∀ x ∈ D ∩ O, ν (Φ d x) = s • unitCross (fderivWithin ℝ (Φ d) D x)) {x : Plane}
    (hx : x ∈ interior (D ∩ O)) (q0 : q (Φ d x) = 0) {Γ : Plane → E3} (hΓ : ∀ z ∈ D ∩ O, Γ z = graphOver β ν w (Φ d z)) :
    secondTrace (unitCross (fderiv ℝ Γ x)) Γ x = 0 := by
  have nh := mem_interior_iff_mem_nhds.mp hx
  have nD : D ∈ 𝓝 x := mem_of_superset nh inter_subset_left
  obtain ⟨r0,r1,Ψ,c₃,e,-,c₂⟩ := ch d hd x (interior_subset hx)
  rw [nhdsWithin_eq_nhds.mpr nD] at e
  have e' : Γ =ᶠ[𝓝 x] graphOver β ν w ∘ Ψ := by
    filter_upwards [nh,e] with z hz h
    rw [hΓ z hz,h]; rfl
  have sg := sgn x (interior_subset hx)
  rw [fderivWithin_of_mem_nhds nD,e.fderiv_eq,e.self_of_nhds] at sg
  have key := eq _ _ x c₂ c₃ (mem_interior_iff_mem_nhds.mpr nD) s hs sg
  rw [← e'.fderiv_eq,← trace_germ e',trace_smul,← e.self_of_nhds,q0] at key
  have s0 : s ≠ 0 := by rintro rfl; simp at hs
  have p₁ : 0 < Ω (Φ d x)*r (Φ d x)^2 := mul_pos (articleSectionTwoAuxiliaryAmbientOmega_pos _) (pow_pos (by linarith) 2)
  exact (mul_eq_zero.mp ((mul_eq_zero.mp key).resolve_right p₁.ne')).resolve_left s0

/-- The cut flux only depends on the surface near the cut. -/
theorem cutFlux_near {K : E3 → E3} {Γ Γ' : Plane → E3} {D O : Set Plane} (hO : IsOpen O) (h : ∀ z ∈ D ∩ O, Γ z = Γ' z) {R a b : ℝ}
    (hab : a ≤ b) (m : ∀ φ ∈ Icc a b, R • cutNormal φ ∈ D ∩ O) : cutFlux K Γ D R a b = cutFlux K Γ' D R a b := by
  refine integral_congr fun φ hφ => ?_
  rw [uIcc_of_le hab] at hφ
  have hm := m φ hφ
  have e : Γ =ᶠ[𝓝[D] (R • cutNormal φ)] Γ' := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hm.2)] with z a b using h z ⟨a,b⟩
  simp only [cutDensity,e.fderivWithin_eq (h _ hm),h _ hm]

/-! ### Full centres -/

/-- **The flux through the cuts of a full bridge.** -/
theorem full_cap_force {C : ℝ} (hC : 1 ≤ C) : ∃ c : ℝ, 0 < c ∧
    ∀ {T : FullBridge} {ρ S R R' r₀ : ℝ}, T.valid ρ → T.tailed ρ → 1 < S → T.a*(Real.cosh 1+1) ≤ r₀ →
      r₀ < T.a*(Real.cosh S-1/2) → T.a*(Real.cosh S+1/2) < ρ → ρ ≤ R → R < R' → R' ≤ 1 →
    ∀ {M : Set E3} {ν : E3 → E3} {r w q : E3 → ℝ} {μ η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase}, unitNormalOn M ν →
      (∀ X ∈ M, 1 ≤ ‖X‖) → normalPhases M V → auxiliaryFlow η V β → ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η) →
      heightOn M r μ w → μ < η → μ*(1+2*C) ≤ c*r₀ → sourceEq M β ν r w q →
    ∀ {p : E3} {L : E3 ≃ₗᵢ[ℝ] E3}, coreCharted M r false S C T.core p L →
      sideCharted M r (fun d y => p+L (flatGraph (T.f d) y)) univ (univ ∩ ring r₀ R') C →
      (∀ d, d = 1 ∨ d = -1 → ∀ x ∈ ring r₀ R', q (p+L (flatGraph (T.f d) x)) = 0) →
      ∃ s : ℝ, |s| = 1 ∧ (∀ y ∈ coreStrip false S, ν (p+L (T.core y)) = s • unitCross (fderiv ℝ (fun z => p+L (T.core z)) y)) ∧
        let Γ := correctedMap T.core p L β s fun y => w (p+L (T.core y))
        ∀ K : E3 → E3, killing K →
          cutFlux K (graphOver β ν w ∘ fun y => p+L (flatGraph (T.f 1) y)) univ R (-Real.pi) Real.pi+
              cutFlux K (graphOver β ν w ∘ fun y => p+L (flatGraph (T.f (-1)) y)) univ R (-Real.pi) Real.pi =
            endFlux K Γ (fderivWithin ℝ Γ (coreStrip false S)) (-S) S Real.pi := by
  obtain ⟨c,hc,main⟩ := full_cut_eq_core (show 0 < C by linarith)
  refine ⟨c,hc,?_⟩
  intro T ρ S R R' r₀ hv ht hS S₀ S₁ S₂ hR hR' hR1 M ν r w q μ η V β hν ext hV fl sm hw hη hμ eq p L core side q0
  have a0 : 0 < T.a := hv.2.1.1
  have S0 : 0 < S := by linarith
  have r0 : 0 < r₀ := lt_of_lt_of_le (mul_pos a0 (by positivity)) S₀
  have ρR : r₀ < R := by linarith
  let Φ : ℝ → Plane → E3 := fun d y => p+L (flatGraph (T.f d) y)
  obtain ⟨s,hs,sgn⟩ := core_sign hν S0 core
  obtain ⟨rs,dev,pos,-,det⟩ := fullRad_facts hv
  have mR (φ : ℝ) : R • cutNormal φ ∈ univ ∩ ring r₀ R' := by
    have r := flatRadius_cut (show 0 < R by linarith) φ
    exact ⟨mem_univ _,by rw [r]; exact ρR,by rw [r]; exact hR'⟩
  have sd (d : ℝ) (hd : d = 1 ∨ d = -1) : ∀ x ∈ univ ∩ ring r₀ R', ν (Φ d x) = (s*d) • unitCross (fderivWithin ℝ (Φ d) univ x) := by
    obtain ⟨s₂,-,h₂⟩ := side_sign hν uniqueDiffOn_univ (ring_open r₀ R') side
      (by rw [univ_inter]; exact ring_connected r0) ⟨_,mR 0⟩ hd
    have hd' : |d| = 1 := by rcases hd with rfl | rfl <;> simp
    have dd : d*d = 1 := by rcases hd with rfl | rfl <;> norm_num
    let y : Plane := (d*S,0)
    have y1 : 1 < d*y.1 := by change 1 < d*(d*S); rw [← mul_assoc,dd,one_mul]; exact hS
    have my : y ∈ coreStrip false S := by
      refine coreStrip_sub false ⟨?_,by simp [y,coreAngle,Real.pi_pos.le]⟩
      rcases hd with rfl | rfl <;> constructor <;> simp [y] <;> linarith
    have ec : Real.cosh y.1 = Real.cosh S := by rcases hd with rfl | rfl <;> simp [y]
    have b := abs_le.mp (dev y)
    rw [ec] at b
    have b₁ : r₀ < fullRad T y := by linarith
    have b₂ : fullRad T y < ρ := by linarith
    have rT : flatRadius (polarMap (fullRad T) y) = fullRad T y := flatRadius_cut (pos y) y.2
    have mT : polarMap (fullRad T) y ∈ univ ∩ ring r₀ R' := ⟨mem_univ _,by rw [rT]; exact b₁,by rw [rT]; linarith⟩
    obtain ⟨dT,-,-,dt⟩ := polarMap_deriv (rad := fullRad T) (y := y) (rs.contDiffAt.differentiableAt (by simp))
    obtain ⟨-,-,Ψ,c₃,e,-,c₂⟩ := side d hd _ mT
    rw [nhdsWithin_univ] at e
    have cz : ContinuousAt (fun z : Plane => d*z.1) y := by fun_prop
    have ev : (fun z => p+L (T.core z)) =ᶠ[𝓝 y] Φ d ∘ polarMap (fullRad T) := by
      filter_upwards [cz.eventually_const_lt y1,rs.continuous.continuousAt.eventually_const_lt b₁,
        rs.continuous.continuousAt.eventually_lt_const b₂] with z z₁ z₂ z₃
      simp only [comp_apply,Φ]
      rw [full_tail_graph hv ht hd' (by linarith) (S₀.trans z₂.le) z₃.le]
    have h₃ := h₂ _ mT
    rw [fderivWithin_univ] at h₃
    have h₄ := sgn y my
    have e₀ : p+L (T.core y) = Φ d (polarMap (fullRad T) y) := ev.self_of_nhds
    rw [e₀] at h₄
    have := sign_transition ev dT.differentiableAt ((c₃.differentiableAt (by norm_num)).congr_of_eventuallyEq e) hd'
      (by rw [dt]; exact det d y hd' y1) (by rw [e.fderiv_eq]; exact c₂.inj) h₄ h₃
    rw [← this]; exact h₂
  have eΓ (d : ℝ) (hd : d = 1 ∨ d = -1) : ∀ z ∈ univ ∩ ring r₀ R',
      sideGraph T p L β s (fun d x => w (Φ d x)) d z = graphOver β ν w (Φ d z) := fun z hz => by
    simp only [graphOver,sd d hd z hz,fderivWithin_univ]
    rfl
  refine ⟨s,hs,sgn,?_⟩
  intro Γ K hK
  have sides := hw.sides (by linarith) hη ext hV (ring_open r₀ R') side (fun x hx => hx.1.le) hc.le hμ hs
  rw [univ_inter] at sides
  have carry := main (s := s) hv ht hS S₀ S₁ S₂ hR hR' hR1 hs fl sm hK (u := fun y => w (p+L (T.core y))) sides
    (fun d hd x hx => side_minimal eq side hd (by
        rw [abs_mul,hs,one_mul]; rcases hd with rfl | rfl <;> simp) (sd d hd)
      (by rw [univ_inter,(ring_open r₀ R').interior_eq]; exact hx) (q0 d hd x hx) (eΓ d hd))
    (fun d hd y hy y₁ y₂ => by
      have hd' : |d| = 1 := by rcases hd with rfl | rfl <;> simp
      by_cases y₃ : fullRad T y ≤ ρ
      · rw [full_tail_graph (d := d) hv ht hd' (by linarith) (S₀.trans y₂.le) y₃]
      · exfalso
        have b := (abs_le.mp (dev y)).2
        have : Real.cosh y.1 ≤ Real.cosh S := by
          rw [Real.cosh_le_cosh,abs_of_pos S0]; exact (coreStrip_bounds hy).1
        have := mul_le_mul_of_nonneg_left this a0.le
        linarith)
  rw [← carry]
  congr 1 <;> refine cutFlux_near (ring_open r₀ R') (fun z hz => ?_) (by linarith [Real.pi_pos]) (fun φ _ => mR φ)
  · exact (eΓ 1 (.inl rfl) z hz).symm
  · exact (eΓ (-1) (.inr rfl) z hz).symm

/-! ### Half centres -/

/-- **The flux through the cuts of a half bridge.** -/
theorem half_cap_force {C : ℝ} (hC : 1 ≤ C) : ∃ c : ℝ, 0 < c ∧
    ∀ {T : StackHalfBridge} {ρ S R R' r₀ : ℝ}, T.valid ρ → 1 < S → T.a*(Real.cosh 1+1) ≤ r₀ →
      r₀ < T.a*(Real.cosh S-1/2) → T.a*(Real.cosh S+1/2) < ρ → ρ ≤ R → R < R' → R' ≤ 1 →
    ∀ {M : Set E3} {ν : E3 → E3} {r w q : E3 → ℝ} {μ η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase}, unitNormalOn M ν →
      (∀ X ∈ M, 1 ≤ ‖X‖) → normalPhases M V → auxiliaryFlow η V β → ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η) →
      heightOn M r μ w → μ < η → μ*(1+2*C) ≤ c*r₀ → sourceEq M β ν r w q →
      freeBoundary M → (∀ X ∈ M, ‖X‖ = 1 → sphereCurve M X) →
    ∀ {p : E3} {L : E3 ≃ₗᵢ[ℝ] E3}, coreCharted M r true S C (coreChart T) p L →
      sideCharted M r (fun d y => p+L (collarGraph T ρ d y)) halfPlane (halfPlane ∩ ring r₀ R') C →
      (∀ d, d = 1 ∨ d = -1 → ∀ x ∈ halfPlane ∩ ring r₀ R', x.1 = 0 → ‖p+L (collarGraph T ρ d x)‖ = 1) →
      (∀ d, d = 1 ∨ d = -1 → ∀ x ∈ halfPlane ∩ ring r₀ R', q (p+L (collarGraph T ρ d x)) = 0) →
      ∃ s : ℝ, |s| = 1 ∧ (∀ y ∈ coreStrip true S, ν (p+L (coreChart T y)) = s • unitCross (fderiv ℝ (fun z => p+L (coreChart T z)) y)) ∧
        let Γ := correctedMap (coreChart T) p L β s fun y => w (p+L (coreChart T y))
        ∀ K : E3 → E3, killing K → (∀ X, ⟪K X,X⟫ = 0) →
          cutFlux K (graphOver β ν w ∘ fun y => p+L (collarGraph T ρ 1 y)) halfPlane R (-(Real.pi/2)) (Real.pi/2)+
              cutFlux K (graphOver β ν w ∘ fun y => p+L (collarGraph T ρ (-1) y)) halfPlane R (-(Real.pi/2)) (Real.pi/2) =
            endFlux K Γ (fderivWithin ℝ Γ (coreStrip true S)) (-S) S (Real.pi/2) := by
  obtain ⟨c,hc,main⟩ := half_cut_eq_core (show 0 < C by linarith)
  refine ⟨c,hc,?_⟩
  intro T ρ S R R' r₀ hv hS S₀ S₁ S₂ hR hR' hR1 M ν r w q μ η V β hν ext hV fl sm hw hη hμ eq free curve p L core side sph q0
  have a0 : 0 < T.a := hv.2.1.1
  have S0 : 0 < S := by linarith
  have r0 : 0 < r₀ := lt_of_lt_of_le (mul_pos a0 (by positivity)) S₀
  have ρR : r₀ < R := by linarith
  let Φ : ℝ → Plane → E3 := fun d y => p+L (collarGraph T ρ d y)
  obtain ⟨s,hs,sgn⟩ := core_sign hν S0 core
  obtain ⟨rs,dev,pos,det⟩ := halfRad_facts hv
  have mR (φ : ℝ) (hφ : φ ∈ Icc (-(Real.pi/2)) (Real.pi/2)) : R • cutNormal φ ∈ halfPlane ∩ ring r₀ R' := by
    have r := flatRadius_cut (show 0 < R by linarith) φ
    exact ⟨mul_nonneg (by linarith) (Real.cos_nonneg_of_mem_Icc hφ),by rw [r]; exact ρR,by rw [r]; exact hR'⟩
  have sd (d : ℝ) (hd : d = 1 ∨ d = -1) :
      ∀ x ∈ halfPlane ∩ ring r₀ R', ν (Φ d x) = (s*d) • unitCross (fderivWithin ℝ (Φ d) halfPlane x) := by
    obtain ⟨s₂,-,h₂⟩ := side_sign hν halfPlane_unique (ring_open r₀ R') side
      (halfRing_connected r0 (ρR.trans hR')) ⟨_,mR 0 ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩⟩ hd
    have hd' : |d| = 1 := by rcases hd with rfl | rfl <;> simp
    have dd : d*d = 1 := by rcases hd with rfl | rfl <;> norm_num
    let y : Plane := (d*S,0)
    have y1 : 1 < d*y.1 := by change 1 < d*(d*S); rw [← mul_assoc,dd,one_mul]; exact hS
    have my : y ∈ coreStrip true S := by
      refine coreStrip_sub true ⟨?_,by constructor <;> simp [y,coreAngle] <;> linarith [Real.pi_pos]⟩
      rcases hd with rfl | rfl <;> constructor <;> simp [y] <;> linarith
    have hh : y ∈ halfStrip := coreStrip_domain my
    have nh : halfStrip ∈ 𝓝 y := by
      have c : ContinuousAt (fun z : Plane => |z.2|) y := by fun_prop
      filter_upwards [c.eventually_lt_const (show |y.2| < Real.pi/2 by simp [y,Real.pi_pos])] with z hz using hz.le
    have ec : Real.cosh y.1 = Real.cosh S := by rcases hd with rfl | rfl <;> simp [y]
    have b := abs_le.mp (dev y hh)
    rw [ec] at b
    have b₁ : r₀ < halfRad T y := by linarith
    have b₂ : halfRad T y < ρ := by linarith
    have rT : flatRadius (polarMap (halfRad T) y) = halfRad T y := flatRadius_cut (pos y hh) y.2
    have mT : polarMap (halfRad T) y ∈ halfPlane ∩ ring r₀ R' :=
      ⟨mul_nonneg (pos y hh).le (by simp [y,cutNormal]),by rw [rT]; exact b₁,by rw [rT]; linarith⟩
    have nP : halfPlane ∈ 𝓝 (polarMap (halfRad T) y) := by
      have h₁ : 0 < (polarMap (halfRad T) y).1 := mul_pos (pos y hh) (by simp [y,cutNormal])
      filter_upwards [continuous_fst.continuousAt.eventually_const_lt h₁] with z hz using hz.le
    obtain ⟨dT,-,-,dt⟩ := polarMap_deriv (rad := halfRad T) (y := y) (rs.contDiffAt.differentiableAt (by simp))
    obtain ⟨-,-,Ψ,c₃,e,-,c₂⟩ := side d hd _ mT
    rw [nhdsWithin_eq_nhds.mpr nP] at e
    have cz : ContinuousAt (fun z : Plane => d*z.1) y := by fun_prop
    have ev : (fun z => p+L (coreChart T z)) =ᶠ[𝓝 y] Φ d ∘ polarMap (halfRad T) := by
      filter_upwards [nh,cz.eventually_const_lt y1,rs.continuous.continuousAt.eventually_const_lt b₁,
        rs.continuous.continuousAt.eventually_lt_const b₂] with z z₀ z₁ z₂ z₃
      simp only [comp_apply,Φ]
      rw [(half_tail_graph (d := d) hv hd' z₀ (by linarith) (S₀.trans z₂.le) z₃.le).2]
    have h₃ := h₂ _ mT
    rw [fderivWithin_of_mem_nhds nP] at h₃
    have h₄ := sgn y my
    have e₀ : p+L (coreChart T y) = Φ d (polarMap (halfRad T) y) := ev.self_of_nhds
    rw [e₀] at h₄
    have := sign_transition ev dT.differentiableAt ((c₃.differentiableAt (by norm_num)).congr_of_eventuallyEq e) hd'
      (by rw [dt]; exact det d y hh hd' y1) (by rw [e.fderiv_eq]; exact c₂.inj) h₄ h₃
    rw [← this]; exact h₂
  have eΓ (d : ℝ) (hd : d = 1 ∨ d = -1) : ∀ z ∈ halfPlane ∩ ring r₀ R',
      halfSideGraph T ρ p L β s (fun d x => w (Φ d x)) d z = graphOver β ν w (Φ d z) := fun z hz => by
    simp only [graphOver,sd d hd z hz]
    rfl
  refine ⟨s,hs,sgn,?_⟩
  intro Γ K hK tan
  have sides := hw.sides (by linarith) hη ext hV (ring_open r₀ R') side (fun x hx => hx.1.le) hc.le hμ hs
  have edges := hw.edge free curve hV inter_subset_left side sph hs
  have carry := main (s := s) hv hS S₀ S₁ S₂ hR hR' hR1 hs fl sm hK tan (u := fun y => w (p+L (coreChart T y)))
    (fun y hy => (place_deriv ((core y hy).2.1.differentiableAt (by norm_num))).1) sides edges
    (fun d hd x hx => side_minimal eq side hd (by
        rw [abs_mul,hs,one_mul]; rcases hd with rfl | rfl <;> simp) (sd d hd)
      hx (q0 d hd x (interior_subset hx)) (eΓ d hd))
    (fun d hd y hy y₁ y₂ => by
      have hd' : |d| = 1 := by rcases hd with rfl | rfl <;> simp
      have hh : y ∈ halfStrip := coreStrip_domain hy
      by_cases y₃ : halfRad T y ≤ ρ
      · rw [(half_tail_graph (d := d) hv hd' hh (by linarith) (S₀.trans y₂.le) y₃).2]
      · exfalso
        have b := (abs_le.mp (dev y hh)).2
        have : Real.cosh y.1 ≤ Real.cosh S := by
          rw [Real.cosh_le_cosh,abs_of_pos S0]; exact (coreStrip_bounds hy).1
        have := mul_le_mul_of_nonneg_left this a0.le
        linarith)
  rw [← carry]
  congr 1 <;> refine cutFlux_near (ring_open r₀ R') (fun z hz => ?_) (by linarith [Real.pi_pos]) (fun φ h => mR φ h)
  · exact (eΓ 1 (.inl rfl) z hz).symm
  · exact (eΓ (-1) (.inr rfl) z hz).symm

end SteklovLean.Realization.Flux
