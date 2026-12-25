module

public import SteklovLean.Realization.Embedding.HalfCorePair

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The tube condition on a whole half bridge: the core, the seam and both collars. A point of the core and a
point of a collar are compared through the point of the seam circle over the collar point. -/
noncomputable section
open Set Filter Topology Metric Function
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Embedding
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.StackOuter

private abbrev Plane := ℝ × ℝ
private abbrev E := ExteriorAmbient

theorem tubePair_closed (κ : ℝ) : IsClosed {z : (E × E) × E × E | tubePair κ z.1.1 z.1.2 z.2.1 z.2.2} := by
  have c (e : ℝ) : IsClosed {z : (E × E) × E × E | tubeCondition κ z.1.1 z.1.2 z.2.1 (e • z.2.2)} := by
    have h₁ : IsClosed {z : (E × E) × E × E | |⟪z.1.2-z.1.1,z.2.1⟫| ≤ κ*‖z.1.1-z.1.2‖^2} :=
      isClosed_le (by fun_prop) (by fun_prop)
    have h₂ : IsClosed {z : (E × E) × E × E | ‖z.2.1-e • z.2.2‖ ≤ κ*‖z.1.1-z.1.2‖} :=
      isClosed_le (by fun_prop) (by fun_prop)
    exact h₁.inter h₂
  have h := (c 1).union (c (-1))
  have e : {z : (E × E) × E × E | tubePair κ z.1.1 z.1.2 z.2.1 z.2.2} =
      {z | tubeCondition κ z.1.1 z.1.2 z.2.1 ((1:ℝ) • z.2.2)} ∪ {z | tubeCondition κ z.1.1 z.1.2 z.2.1 ((-1:ℝ) • z.2.2)} := by
    ext z
    simp only [mem_union,mem_ofPred_eq,one_smul,neg_smul]
    rfl
  rw [e]; exact h

/-- The points inside the seam are dense in the core. -/
theorem core_closure {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ) {a k c ρ : ℝ} (ha : 0 < a)
    (hk : a*(14+3*|k|/4) ≤ 1/4) (hb : |c| ≤ 1/24) (hr : a*(Real.cosh 1+1) ≤ ρ) :
    coreDomain χ a k c ρ ⊆ closure (openCore χ a k c ρ) := by
  rintro ⟨s,φ⟩ ⟨hφ,hle⟩
  change |φ| ≤ Real.pi/2 at hφ
  change forcedFactor χ a k c s φ ≤ ρ at hle
  rcases hle.lt_or_eq with lt | eq
  · exact subset_closure ⟨hφ,lt⟩
  have size : 2*a ≤ ρ := by
    have := mul_le_mul_of_nonneg_left (Real.one_le_cosh 1) ha.le
    linarith
  have cont : Continuous fun u : ℝ => forcedFactor χ a k c (u*s) φ :=
    (forced_radius_smooth hc true a k 0 c).continuous.comp (by fun_prop : Continuous fun u : ℝ => ((u*s,φ) : Plane))
  have zero : forcedFactor χ a k c 0 φ < ρ := by
    have := (abs_le.mp (forced_deviation hc he hs hn hm ha hk hb 0 hφ)).2
    rw [Real.cosh_zero] at this
    linarith
  obtain ⟨e,he1,hes⟩ : ∃ e : ℝ, |e| = 1 ∧ 0 ≤ e*s := by
    rcases le_total 0 s with h | h
    · exact ⟨1,abs_one,by linarith⟩
    · exact ⟨-1,by norm_num,by linarith⟩
  obtain ⟨-,-,uniq⟩ := tailParam_spec hc he hs hn hm ha hk hb hr he1 hφ
  have s0 : s ≠ 0 := by rintro rfl; linarith
  have below (u : ℝ) (hu : u ∈ Ico (0:ℝ) 1) : forcedFactor χ a k c (u*s) φ < ρ := by
    by_contra h
    push Not at h
    obtain ⟨w,hw,ew⟩ := intermediate_value_Icc hu.1 cont.continuousOn (show ρ ∈ Icc _ _ from ⟨by simpa using zero.le,h⟩)
    have e₁ := uniq (w*s) (by have := mul_nonneg hw.1 hes; linarith) ew
    have e₂ := uniq s hes eq
    have : w*s = 1*s := by rw [e₁,one_mul]; exact e₂.symm
    have := mul_right_cancel₀ s0 this
    linarith [hw.2,hu.2]
  have lim : Tendsto (fun u : ℝ => ((u*s,φ) : Plane)) (𝓝[<] 1) (𝓝 (s,φ)) := by
    have h : Tendsto (fun u : ℝ => ((u*s,φ) : Plane)) (𝓝 1) (𝓝 (1*s,φ)) :=
      (by fun_prop : Continuous fun u : ℝ => ((u*s,φ) : Plane)).tendsto 1
    rw [one_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto lim ?_
  filter_upwards [Ico_mem_nhdsLT (zero_lt_one (α := ℝ))] with u hu
  exact ⟨hφ,below u hu⟩

/-- The core with the seam. -/
theorem half_closed_core_pair {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ) {A r β : ℝ}
    (hr : 0 < r) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (a c : ℝ) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ),
      halfTubeData A r τ a c β B v →
      let k := articleBridgeMiddleGraphTraceFreeCoefficient B
      let Y := coreLift χ a k c B
      ∀ {P : Set E} {μ : E → E}, unitNormalOn P μ → (∀ p ∈ coreDomain χ a k c (Real.sqrt τ), Y p ∈ P) →
      ∀ p ∈ coreDomain χ a k c (Real.sqrt τ), ∀ q ∈ coreDomain χ a k c (Real.sqrt τ), ‖Y p-Y q‖ < c₀*a →
        tubePair (C/a) (Y p) (Y q) (μ (Y p)) (μ (Y q)) := by
  obtain ⟨c₀,C,hc₀,hC,core⟩ := half_core_pair hc he hs hn hm (A := A) hr hβ hβ1
  refine ⟨c₀,C,hc₀,hC,?_⟩
  filter_upwards [core,half_core_small (A := A) hr hβ hβ1,self_mem_nhdsWithin] with τ core small ht
  intro a c B v data k Y P μ hμ hP p hp q hq hpq
  obtain ⟨⟨ak,cc,ar⟩,mem,nm,sl,⟨-,R1⟩,-⟩ := small a c B v data
  have ha := data.2.1
  have size : 2*a ≤ Real.sqrt τ := by
    have := mul_le_mul_of_nonneg_left (Real.one_le_cosh 1) ha.le
    linarith
  have cY (z : Plane) (hz : z ∈ coreDomain χ a k c (Real.sqrt τ)) : ContinuousAt Y z :=
    (core_immersion hc he hs hn hm ha ak cc B mem nm sl size rfl (by linarith) hz).1.continuousAt
  let S := openCore χ a k c (Real.sqrt τ)
  have dense (z : Plane) (hz : z ∈ coreDomain χ a k c (Real.sqrt τ)) : (𝓝[S] z).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (core_closure hc he hs hn hm ha ak cc ar hz)
  have lY (z : Plane) (hz : z ∈ coreDomain χ a k c (Real.sqrt τ)) : Tendsto Y (𝓝[S] z) (𝓝[P] (Y z)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(cY z hz).continuousWithinAt,
      eventually_mem_nhdsWithin.mono fun w hw => hP w (openCore_subset hw)⟩
  have lμ (z : Plane) (hz : z ∈ coreDomain χ a k c (Real.sqrt τ)) :
      Tendsto (fun w => μ (Y w)) (𝓝[S] z) (𝓝 (μ (Y z))) := (hμ.1 _ (hP z hz)).tendsto.comp (lY z hz)
  have := dense p hp
  have := dense q hq
  have f₁ : Tendsto Prod.fst (𝓝[S] p ×ˢ 𝓝[S] q) (𝓝[S] p) := tendsto_fst
  have f₂ : Tendsto Prod.snd (𝓝[S] p ×ˢ 𝓝[S] q) (𝓝[S] q) := tendsto_snd
  have y₁ := (tendsto_nhds_of_tendsto_nhdsWithin (lY p hp)).comp f₁
  have y₂ := (tendsto_nhds_of_tendsto_nhdsWithin (lY q hq)).comp f₂
  have lim := (y₁.prodMk_nhds y₂).prodMk_nhds (((lμ p hp).comp f₁).prodMk_nhds ((lμ q hq).comp f₂))
  refine (tubePair_closed (C/a)).mem_of_tendsto lim ?_
  filter_upwards [(y₁.sub y₂).norm.eventually_lt_const hpq,f₁.eventually eventually_mem_nhdsWithin,
    f₂.eventually eventually_mem_nhdsWithin] with w h₁ h₂ h₃
  exact (core a c B v data hμ hP w.1 h₂ w.2 h₃ (le_of_lt h₁)).2

/-- The collar meets the closed core over the circle of radius `ρ`. -/
theorem collar_seam {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ) (D : StackHalfBridge) (hχ : D.χ = χ)
    {ρ d : ℝ} (ha : 0 < D.a) (hk : D.a*(14+3*|D.k|/4) ≤ 1/4) (hb : |D.c| ≤ 1/24)
    (hr : D.a*(Real.cosh 1+1) ≤ ρ) (hd : |d| = 1) {φ : ℝ} (hφ : |φ| ≤ Real.pi/2) :
    ∃ p ∈ coreDomain χ D.a D.k D.c ρ, coreLift χ D.a D.k D.c D.B p = collarGraph D ρ d (ray φ ρ) := by
  subst hχ
  have ρ0 : 0 < ρ := lt_of_lt_of_le (by positivity) hr
  obtain ⟨-,h₂,-⟩ := tailParam_spec hc he hs hn hm ha hk hb hr hd hφ
  refine ⟨(tailParam D.χ D.a D.k D.c d ρ φ,φ),⟨hφ,h₂.le⟩,?_⟩
  have sq : Real.sqrt (articlePregluingRadiusSq (ray φ ρ)) = ρ := by rw [ray_square,Real.sqrt_sq ρ0.le]
  have h : D.collar ρ d (ray φ ρ) = (forcedHalf D.χ D.a D.k D.c D.B (tailParam D.χ D.a D.k D.c d ρ φ) φ).ofLp 2 := by
    change articlePregluingGraphBlend ρ (2*ρ) _ _ _ = _
    rw [articlePregluingGraphBlend_eq_inner ρ0.le (by linarith) _ _ _ (ray_square φ ρ).le]
    unfold tailHeight
    simp only [sq,ray_half_angle ρ0 hφ]
  change sphereChart (forcedHalf D.χ D.a D.k D.c D.B _ φ) = sphereChart (articlePregluingVerticalGraphPoint _ _)
  rw [forcedHalf_polar,h₂,graph_point_eq,graph_point_eq,h]

/-- The norm of a point in terms of its horizontal part and its height. -/
theorem graph_point_norm (h : Plane → ℝ) (x : Plane) : ‖articlePregluingVerticalGraphPoint h x‖ ≤ 2*‖x‖+|h x| := by
  rw [graph_point_eq]
  refine (norm_add_le _ _).trans (add_le_add ((flatInclusion.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right flatInclusion_norm (norm_nonneg _))) (le_of_eq ?_))
  rw [norm_smul,PiLp.norm_single,norm_one,mul_one,Real.norm_eq_abs]

/-- **A half bridge.** Close points of the whole patch satisfy the tube condition with the constant `C/τ`. -/
theorem half_patch_pair {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ) {A r C₁ β : ℝ}
    (hr : 0 < r) (hC₁ : 0 < C₁) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (a c : ℝ) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ)
      (O : ℝ → Plane → ℝ), halfTubeData A r τ a c β B v → halfOuterSize C₁ τ B v O →
      let D := halfBridgeOf χ a c B v O
      let M := extendedPatch D.χ D.a D.k D.c (Real.sqrt τ) D.B D.gap D.outer
      bridgeHeightBounds D.χ D.a D.k D.c (Real.sqrt τ) D.B D.gap D.outer →
      ∀ {P : Set E} {μ : E → E}, unitNormalOn P μ → M ⊆ P →
      ∀ X ∈ M, ∀ Y ∈ M, ‖X-Y‖ ≤ c₀*τ → tubePair (C/τ) X Y (μ X) (μ Y) := by
  obtain ⟨ε,hε,near⟩ := chart_near sphereChart_first_order.1 sphereChart_first_order.2
  obtain ⟨c₁,K₁,hc₁,hK₁,core⟩ := half_closed_core_pair hc he hs hn hm (A := A) hr hβ hβ1
  obtain ⟨K₂,hK₂,collar⟩ := half_collar_pair hc he hs hn hm (A := A) hr hC₁ hβ hβ1
  obtain ⟨L,hL,lip⟩ := half_collar_lipschitz hc he hs hn hm (A := A) hr hC₁ hβ hβ1 hε
  obtain ⟨c₂,hc₂,sides⟩ := half_sides_apart hc he hs hn hm (A := A) hr hC₁ hβ hβ1
  let N := max A 1
  have N0 : 0 < N := lt_of_lt_of_le one_pos (le_max_right _ _)
  let m := 1+4*L
  have m1 : 1 ≤ m := by unfold m; linarith
  let K := K₁*N+K₂
  have hK : 0 < K := by positivity
  have hrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0)
      |>.tendsto
  refine ⟨min (min (1/64) (c₁/(2*N*m))) (c₂/(2*N)),2*(K*(3*m^2+2*m)),by positivity,by positivity,?_⟩
  filter_upwards [core,collar,lip,sides,half_core_small (A := A) hr hβ hβ1,self_mem_nhdsWithin,
    hrt.eventually_lt_const (show 0 < min 1 (ε/16) by positivity),sqrt_log_small one_pos,
    Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-1)]
    with τ core collar lip sides small ht ρs sl hlog a c B v O data outer D M bounds P μ hμ hM X hX Y hY hXY
  have ht : 0 < τ := ht
  have core := core a c B v data hμ
  have collar := collar a c B v O data outer
  have lip := lip a c B v O data outer
  have sides := sides a c B v O data outer
  obtain ⟨⟨ak,cc,ar⟩,-⟩ := small a c B v data
  obtain ⟨-,ha,h1,-⟩ := data
  change ∀ d : ℝ, |d| = 1 → _ at collar
  set ρ := Real.sqrt τ with hρdef
  have ρ0 : 0 < ρ := Real.sqrt_pos.mpr ht
  have ρρ : ρ*ρ = τ := Real.mul_self_sqrt ht.le
  have ρ1 : ρ < 1 := ρs.trans_le (min_le_left _ _)
  have ρε : ρ < ε/16 := ρs.trans_le (min_le_right _ _)
  have τρ : τ ≤ ρ := by rw [← ρρ]; exact mul_le_of_le_one_left ρ0.le ρ1.le
  have aN : τ ≤ N*a := h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ha.le)
  have s1 : 1 ≤ |Real.log τ| := by linarith [neg_le_abs (Real.log τ)]
  have logτ : |Real.log τ| ≤ 1/τ := by
    rw [le_div_iff₀ ht]
    have h₁ : ρ*(ρ*|Real.log τ|^2) ≤ 1 := (mul_le_of_le_one_left (by positivity) ρ1.le).trans sl
    have h₂ : |Real.log τ| * τ ≤ |Real.log τ|^2*τ := mul_le_mul_of_nonneg_right (by nlinarith) ht.le
    have h₃ : ρ*(ρ*|Real.log τ|^2) = |Real.log τ|^2*τ := by rw [← mul_assoc,ρρ,mul_comm]
    linarith
  have k₁ : K₁/a ≤ K/τ := by
    rw [div_le_div_iff₀ ha ht]
    have h₁ := mul_le_mul_of_nonneg_left aN hK₁.le
    have h₂ : 0 ≤ K₂*a := by positivity
    change K₁*τ ≤ (K₁*N+K₂)*a
    linarith
  have k₂ : K₂*|Real.log τ| ≤ K/τ := by
    have h₁ := mul_le_mul_of_nonneg_left logτ hK₂.le
    have h₂ : K₂*(1/τ) ≤ K/τ := by
      rw [mul_one_div]
      refine div_le_div_of_nonneg_right ?_ ht.le
      have : 0 ≤ K₁*N := by positivity
      change K₂ ≤ K₁*N+K₂; linarith
    exact h₁.trans h₂
  have K0 : 0 ≤ K/τ := by positivity
  have mm : 1 ≤ 3*m^2+2*m := by nlinarith
  have final : K/τ*(3*m^2+2*m) ≤ 2*(K*(3*m^2+2*m))/τ := by
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ ht.le
    have : 0 ≤ K*(3*m^2+2*m) := by positivity
    linarith
  have direct : K/τ ≤ 2*(K*(3*m^2+2*m))/τ := (le_mul_of_one_le_right K0 mm).trans final
  have δ₁ : ‖X-Y‖ ≤ τ/64 := hXY.trans (by
    have := mul_le_mul_of_nonneg_right ((min_le_left (min (1/64) (c₁/(2*N*m))) (c₂/(2*N))).trans (min_le_left _ _)) ht.le
    linarith)
  have δ₂ : m*‖X-Y‖ < c₁*a := by
    have h₁ := hXY.trans (mul_le_mul_of_nonneg_right
      ((min_le_left (min (1/64) (c₁/(2*N*m))) (c₂/(2*N))).trans (min_le_right _ _)) ht.le)
    have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ m by linarith)
    have h₃ : m*(c₁/(2*N*m)*τ) = c₁/(2*N)*τ := by field_simp
    have h₄ : c₁/(2*N)*τ ≤ c₁/(2*N)*(N*a) := mul_le_mul_of_nonneg_left aN (by positivity)
    have h₅ : c₁/(2*N)*(N*a) = c₁*a/2 := by field_simp
    have : 0 < c₁*a := by positivity
    linarith
  have δ₃ : ‖X-Y‖ < c₂*a := by
    have h₁ := hXY.trans (mul_le_mul_of_nonneg_right (min_le_right (min (1/64) (c₁/(2*N*m))) (c₂/(2*N))) ht.le)
    have h₄ : c₂/(2*N)*τ ≤ c₂/(2*N)*(N*a) := mul_le_mul_of_nonneg_left aN (by positivity)
    have h₅ : c₂/(2*N)*(N*a) = c₂*a/2 := by field_simp
    have : 0 < c₂*a := by positivity
    linarith
  have coreP : ∀ p ∈ coreDomain χ a D.k c ρ, coreLift χ a D.k c B p ∈ P := fun p hp =>
    hM (.inl (.inl ⟨p.1,p.2,hp.1,hp.2,rfl⟩))
  have colP (d : ℝ) (hd : d = 1 ∨ d = -1) : ∀ x ∈ halfCollar ρ, collarGraph D ρ d x ∈ P := by
    intro x hx
    rcases hd with rfl | rfl
    · exact hM (.inl (.inr ⟨x,hx,rfl⟩))
    · exact hM (.inr ⟨x,hx,rfl⟩)
  have ab (d : ℝ) (hd : d = 1 ∨ d = -1) : |d| = 1 := by rcases hd with rfl | rfl <;> norm_num
  -- the core and a collar
  have mixed (d : ℝ) (hd : d = 1 ∨ d = -1) (p : Plane) (hp : p ∈ coreDomain χ a D.k c ρ) (x : Plane)
      (hx : x ∈ halfCollar ρ) (δ : ‖coreLift χ a D.k c B p-collarGraph D ρ d x‖ = ‖X-Y‖) :
      tubePair (K/τ*(3*m^2+2*m)) (coreLift χ a D.k c B p) (collarGraph D ρ d x)
        (μ (coreLift χ a D.k c B p)) (μ (collarGraph D ρ d x)) := by
    obtain ⟨lip₁,lip₂⟩ := lip d (ab d hd)
    let f := forcedFactor χ a D.k c p.1 p.2
    have fρ : f ≤ ρ := hp.2
    have f0 : 0 ≤ f := by
      have h₁ := (abs_le.mp (forced_deviation hc he hs hn hm ha ak cc p.1 hp.1)).1
      have h₂ := mul_le_mul_of_nonneg_left (Real.one_le_cosh p.1) ha.le
      change 0 ≤ forcedFactor χ a D.k c p.1 p.2
      change _ ≤ forcedFactor χ a D.k c p.1 p.2-_ at h₁
      linarith
    let W := forcedHalf χ a D.k c B p.1 p.2
    have eW : W = articlePregluingVerticalGraphPoint (fun _ => W.ofLp 2) (ray p.2 f) := forcedHalf_polar _ _ _ _ _ _ _
    have nr : ‖toComplex (ray p.2 f)‖ = f := by rw [toComplex_norm_eq,ray_square,Real.sqrt_sq f0]
    have hW : W ∈ ball (0:E) ε := by
      rw [mem_ball_zero_iff,eW]
      have h₁ := graph_point_norm (fun _ => W.ofLp 2) (ray p.2 f)
      have h₂ := (toComplex_lower (ray p.2 f)).trans_eq nr
      have h₃ : |W.ofLp 2| ≤ 6*ρ := bounds.1 p.1 p.2 hp.1 hp.2
      change _ ≤ 2*_+|W.ofLp 2| at h₁
      linarith
    have n₁ := (near W hW _ (lip₁ x hx)).1
    change 1/2*_ ≤ ‖coreLift χ a D.k c B p-collarGraph D ρ d x‖ at n₁
    have n₂ : ‖ray p.2 f-x‖ ≤ ‖W-articlePregluingVerticalGraphPoint (D.collar ρ d) x‖ := by
      have c₀ := PiLp.norm_apply_le (W-articlePregluingVerticalGraphPoint (D.collar ρ d) x) 0
      have c₁ := PiLp.norm_apply_le (W-articlePregluingVerticalGraphPoint (D.collar ρ d) x) 1
      refine max_le (le_trans (le_of_eq ?_) c₀) (le_trans (le_of_eq ?_) c₁) <;>
        · rw [eW]; simp [articlePregluingVerticalGraphPoint]
    obtain ⟨R,hR,φ,rfl⟩ := ray_surjective ρ0 hx
    have hφ : |(φ : ℝ)| ≤ Real.pi/2 := abs_le.mpr φ.property
    have n₃ : R-ρ ≤ 4*‖X-Y‖ := by
      have h₁ := norm_sub_norm_le (toComplex (ray φ R)) (toComplex (ray p.2 f))
      rw [nr,toComplex_norm_eq (ray φ R),ray_square,Real.sqrt_sq (ρ0.le.trans hR.1),norm_sub_rev,← map_sub] at h₁
      have h₂ := toComplex_norm (ray p.2 f-ray φ R)
      rw [δ] at n₁
      linarith
    have z : ray φ ρ ∈ halfCollar ρ := by
      refine ⟨mul_nonneg ρ0.le (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (abs_le.mp hφ).1 (abs_le.mp hφ).2),?_⟩
      rw [ray_square]
      exact ⟨le_rfl,pow_le_pow_left₀ ρ0.le (by linarith) 2⟩
    have n₄ : ‖ray φ ρ-ray φ R‖ ≤ 4*‖X-Y‖ := by
      have e : ray φ ρ-ray φ R = ray φ (ρ-R) := by ext <;> simp [ray,sub_mul]
      rw [e]
      refine (toComplex_lower _).trans ?_
      rw [toComplex_norm_eq,ray_square,Real.sqrt_sq_eq_abs,abs_of_nonpos (by linarith [hR.1])]
      linarith
    have n₅ : ‖ray φ ρ-ray φ R‖ ≤ ρ/8 := by linarith
    have l := lip₂ _ z _ hx n₅
    have l' : ‖collarGraph D ρ d (ray φ ρ)-collarGraph D ρ d (ray φ R)‖ ≤ 4*L*‖X-Y‖ := by
      have := mul_le_mul_of_nonneg_left n₄ hL.le
      linarith
    obtain ⟨q,hq,eq⟩ := collar_seam hc he hs hn hm D rfl (ρ := ρ) (d := d) ha ak cc ar (ab d hd) hφ
    change coreLift χ a D.k c B q = _ at eq
    have t₁ := (collar d (ab d hd) hμ (colP d hd) _ z _ hx n₅).2.2.mono k₂
    have dPZ : ‖coreLift χ a D.k c B p-collarGraph D ρ d (ray φ ρ)‖ ≤ m*‖X-Y‖ := by
      have h₁ := norm_sub_le_norm_sub_add_norm_sub (coreLift χ a D.k c B p) (collarGraph D ρ d (ray φ R))
        (collarGraph D ρ d (ray φ ρ))
      rw [δ,norm_sub_rev (collarGraph D ρ d (ray φ R))] at h₁
      change _ ≤ (1+4*L)*‖X-Y‖
      linarith
    have t₂ := (core coreP p hp q hq (by
      change ‖coreLift χ a D.k c B p-coreLift χ a D.k c B q‖ < _
      rw [eq]; exact dPZ.trans_lt δ₂)).mono k₁
    change tubePair _ (coreLift χ a D.k c B p) (coreLift χ a D.k c B q) (μ (coreLift χ a D.k c B p))
      (μ (coreLift χ a D.k c B q)) at t₂
    rw [eq] at t₂
    refine t₂.trans K0 t₁ (by rw [δ]; exact dPZ) (by
      rw [δ]
      have := norm_nonneg (X-Y)
      change _ ≤ (1+4*L)*‖X-Y‖
      linarith)
  -- one collar
  have same (d : ℝ) (hd : d = 1 ∨ d = -1) (x : Plane) (hx : x ∈ halfCollar ρ) (y : Plane) (hy : y ∈ halfCollar ρ)
      (δ : ‖collarGraph D ρ d x-collarGraph D ρ d y‖ = ‖X-Y‖) :
      tubePair (K/τ) (collarGraph D ρ d x) (collarGraph D ρ d y) (μ (collarGraph D ρ d x)) (μ (collarGraph D ρ d y)) := by
    obtain ⟨lip₁,-⟩ := lip d (ab d hd)
    have n₁ := (near _ (lip₁ x hx) _ (lip₁ y hy)).1
    change 1/2*_ ≤ ‖collarGraph D ρ d x-collarGraph D ρ d y‖ at n₁
    have n₂ := graph_point_lower (D.collar ρ d) x y
    exact (collar d (ab d hd) hμ (colP d hd) x hx y hy (by rw [δ] at n₁; linarith)).2.2.mono k₂
  have pieces (Z : E) (hZ : Z ∈ M) : (∃ p ∈ coreDomain χ a D.k c ρ, coreLift χ a D.k c B p = Z) ∨
      ∃ d : ℝ, (d = 1 ∨ d = -1) ∧ ∃ x ∈ halfCollar ρ, collarGraph D ρ d x = Z := by
    rcases hZ with (⟨s,φ,h₁,h₂,h₃⟩ | ⟨x,hx,h⟩) | ⟨x,hx,h⟩
    · exact .inl ⟨(s,φ),⟨h₁,h₂⟩,h₃⟩
    · exact .inr ⟨1,.inl rfl,x,hx,h⟩
    · exact .inr ⟨-1,.inr rfl,x,hx,h⟩
  rcases pieces X hX with ⟨p,hp,rfl⟩ | ⟨d,hd,x,hx,rfl⟩ <;> rcases pieces Y hY with ⟨q,hq,rfl⟩ | ⟨e,he',y,hy,rfl⟩
  · refine ((core coreP p hp q hq ?_).mono k₁).mono direct
    exact (le_mul_of_one_le_left (norm_nonneg _) m1).trans_lt δ₂
  · exact (mixed e he' p hp y hy rfl).mono final
  · refine (mixed d hd q hq x hx (norm_sub_rev _ _)).symm.mono ?_
    rw [div_mul_eq_mul_div,← mul_div_assoc]
  · by_cases h : d = e
    · subst h
      exact (same d hd x hx y hy rfl).mono direct
    · exfalso
      rcases hd with rfl | rfl <;> rcases he' with rfl | rfl
      · exact h rfl
      · exact absurd (sides x hx y hy) (not_le.mpr δ₃)
      · refine absurd (sides y hy x hx) (not_le.mpr ?_)
        rw [norm_sub_rev]; exact δ₃
      · exact h rfl

end SteklovLean.Realization.Embedding
