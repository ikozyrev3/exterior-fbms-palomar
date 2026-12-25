module

public import SteklovLean.Realization.Embedding.FullBridgeData
public import SteklovLean.Realization.Embedding.HalfPatchPair

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The tube condition on a whole full bridge: the core, one collar, the two sides of the collar, and the seam. The
constants depend only on the bounds of the bridge data. -/
noncomputable section
open Set Filter Topology Metric Function
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Embedding
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.StackOuter
open SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.ScaledHolder

private abbrev Plane := ℝ × ℝ
private abbrev E := ExteriorAmbient

/-- The radius of a core point as a function on the plane. -/
def coreRadius (T : FullBridge) (p : Plane) : ℝ := fullRadius T.χ T.a T.k T.b T.c (p.1,(p.2 : Real.Angle))

/-- The parameters of the core with the seams. -/
def fullCore (T : FullBridge) (ρ : ℝ) : Set Plane := {p | |p.2| ≤ Real.pi ∧ coreRadius T p ≤ ρ}

theorem coreRadius_continuous {T : FullBridge} (hc : ContDiff ℝ ∞ T.χ) : Continuous (coreRadius T) :=
  (fullRadius_continuous hc T.a T.k T.b T.c).comp
    (continuous_fst.prodMk (Real.Angle.continuous_coe.comp continuous_snd))

theorem fullCore_patch {T : FullBridge} {ρ : ℝ} {p : Plane} (h : coreRadius T p ≤ ρ) : T.core p ∈ T.patch ρ :=
  .inl (.inl ⟨⟨(p.1,(p.2 : Real.Angle)),h⟩,rfl⟩)

/-- The points inside the seams are dense in the core. -/
theorem fullCore_closure {T : FullBridge} {ρ : ℝ} (hv : T.valid ρ) :
    fullCore T ρ ⊆ closure {p | |p.2| ≤ Real.pi ∧ coreRadius T p < ρ} := by
  obtain ⟨⟨c1,c2,c3,c4,c5⟩,⟨d1,d2,d3,d4⟩,-⟩ := hv
  rintro ⟨s,φ⟩ ⟨hφ,hle⟩
  rcases hle.lt_or_eq with lt | eq
  · exact subset_closure ⟨hφ,lt⟩
  have size : 2*T.a ≤ ρ := by
    have := mul_le_mul_of_nonneg_left (Real.one_le_cosh 1) d1.le
    linarith
  have cont : Continuous fun u : ℝ => coreRadius T (u*s,φ) :=
    (coreRadius_continuous c1).comp (by fun_prop : Continuous fun u : ℝ => ((u*s,φ) : Plane))
  have zero : coreRadius T (0,φ) < ρ := by
    have := (abs_le.mp (full_radius_error c1 c2 c3 c4 c5 d1 d2 d3 0 (φ : Real.Angle))).2
    rw [Real.cosh_zero] at this
    change fullRadius _ _ _ _ _ (0,(φ : Real.Angle)) < ρ
    linarith
  obtain ⟨e,he1,hes⟩ : ∃ e : ℝ, |e| = 1 ∧ 0 ≤ e*s := by
    rcases le_total 0 s with h | h
    · exact ⟨1,abs_one,by linarith⟩
    · exact ⟨-1,by norm_num,by linarith⟩
  obtain ⟨-,-,uniq⟩ := fullCut_spec c1 c2 c3 c4 c5 d1 d2 d3 d4 he1 (φ : Real.Angle)
  have s0 : s ≠ 0 := by rintro rfl; linarith
  have below (u : ℝ) (hu : u ∈ Ico (0:ℝ) 1) : coreRadius T (u*s,φ) < ρ := by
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

/-- **The core of a full bridge.** -/
theorem full_core_pair {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hm : 0 < forceMass χ) {N r : ℝ} (hN : 1 ≤ N) (hr : 0 < r) :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ T : FullBridge, T.χ = χ → fullBridgeData N r τ T →
      ∀ {P : Set E} {μ : E → E}, unitNormalOn P μ → T.patch (Real.sqrt τ) ⊆ P →
      ∀ p ∈ fullCore T (Real.sqrt τ), ∀ q ∈ fullCore T (Real.sqrt τ), ‖T.core p-T.core q‖ < c₀*T.a →
        tubePair (C/T.a) (T.core p) (T.core q) (μ (T.core p)) (μ (T.core q)) := by
  have N0 : 0 < N := by linarith
  obtain ⟨δ,c₀,C,hδ,hc₀,hC,tube⟩ := bridge_tube hc he hs hm (K := N) (U := N) (W := 4*N) N0 N0 (by positivity)
  refine ⟨c₀,C,hc₀,hC,?_⟩
  have hrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0)
      |>.tendsto
  filter_upwards [self_mem_nhdsWithin,hrt.eventually_lt_const (show 0 < min (δ/2) (r/7) by positivity)]
    with τ ht sm T hχ data P μ hμ hP
  have ht : 0 < τ := ht
  obtain ⟨⟨V,-⟩,⟨h1,h2,h3⟩,⟨B',t,eB,jet,hk,hk2⟩,⟨α,mem,nm,sl⟩,-,-⟩ := data
  have dense := fullCore_closure V
  obtain ⟨⟨c1,c2,c3,c4,c5⟩,⟨d1,d2,d3,d4⟩,-⟩ := V
  set ρ := Real.sqrt τ
  have ρ0 : 0 < ρ := Real.sqrt_pos.mpr ht
  have ρρ : ρ*ρ = τ := Real.mul_self_sqrt ht.le
  have s₁ : ρ < δ/2 := sm.trans_le (min_le_left _ _)
  have s₂ : ρ < r/7 := sm.trans_le (min_le_right _ _)
  have size : 2*T.a ≤ ρ := by
    have := mul_le_mul_of_nonneg_left (Real.one_le_cosh 1) d1.le
    linarith
  have top (z : Plane) (hz : coreRadius T z ≤ ρ) : T.a*Real.cosh z.1 ≤ 2*ρ :=
    (cosh_radius_comparison c1 c2 c3 c4 c5 d1 d2 d3 z.1 (z.2 : Real.Angle)).2.2.trans
      (mul_le_mul_of_nonneg_left hz (by norm_num))
  have good (z : Plane) (hz : z ∈ fullCore T ρ) : |z.2| ≤ (if false then Real.pi/2 else Real.pi) ∧
      T.a*Real.cosh z.1 ≤ δ ∧ 3*(T.a*Real.cosh z.1) < r ∧ (T.a*Real.cosh z.1)^2 ≤ 4*N*T.a := by
    have top := top z hz.2
    have c0 : 0 ≤ T.a*Real.cosh z.1 := by positivity
    refine ⟨hz.1,by linarith,by linarith,?_⟩
    have h₂ := pow_le_pow_left₀ c0 top 2
    have h₃ : (2*ρ)^2 = 4*τ := by rw [← ρρ]; ring
    linarith
  have reg (z : Plane) (hz : coreRadius T z ≤ ρ) : ContDiffAt ℝ 6 T.core z ∧ Injective (fderiv ℝ T.core z) := by
    have w : T.a*Real.cosh z.1 < 5/2*ρ := by linarith [top z hz]
    exact ⟨fullLift_regular c1 d1 T.B mem w T.k T.b T.c z.2,
      fullLift_immersion c1 c2 c3 c4 c5 d1 d2 d3 T.B mem nm sl w z.2⟩
  have germ (z : Plane) (hz : coreRadius T z ≤ ρ) :
      T.core =ᶠ[𝓝 z] forcedBridge false χ T.a T.k T.b T.c B' := by
    have cont : Continuous fun w : Plane => T.a*Real.cosh w.1 := by fun_prop
    filter_upwards [cont.continuousAt.eventually_lt_const (show T.a*Real.cosh z.1 < 4*ρ by linarith [top z hz])] with w hw
    rw [T.core_eq,hχ]
    unfold forcedBridge
    rw [rawPoint_congr' false w (B := uncurry T.B) (B' := B')
      (eB (mem_closedBall_zero_iff.mpr ((foot_norm d1 w).trans hw.le)))]
  -- inside the seams
  have inside (p : Plane) (hp : p ∈ {p : Plane | |p.2| ≤ Real.pi ∧ coreRadius T p < ρ}) (q : Plane)
      (hq : q ∈ {p : Plane | |p.2| ≤ Real.pi ∧ coreRadius T p < ρ}) (hpq : ‖T.core p-T.core q‖ < c₀*T.a) :
      tubePair (C/T.a) (T.core p) (T.core q) (μ (T.core p)) (μ (T.core q)) := by
    have gp := germ p hp.2.le
    have gq := germ q hq.2.le
    have H := (tube false jet hk hk2 d1 h3 p q (good p ⟨hp.1,hp.2.le⟩) (good q ⟨hq.1,hq.2.le⟩)
      (by rw [← gp.eq_of_nhds,← gq.eq_of_nhds]; exact hpq.le)).1
    rw [← gp.eq_of_nhds,← gq.eq_of_nhds,← gp.fderiv_eq,← gq.fderiv_eq] at H
    have ev (z : Plane) (hz : coreRadius T z < ρ) : ∀ᶠ w in 𝓝[univ] z, T.core w ∈ P := by
      rw [nhdsWithin_univ]
      filter_upwards [(coreRadius_continuous c1).continuousAt.eventually_lt_const hz] with w hw
      exact hP (fullCore_patch hw.le)
    exact unitNormalOn.pair hμ (f := T.core) (g := T.core) (hP (fullCore_patch hp.2.le)) (hP (fullCore_patch hq.2.le))
      ((reg p hp.2.le).1.differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt
      ((reg q hq.2.le).1.differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt
      (uniqueDiffWithinAt_univ) (uniqueDiffWithinAt_univ) (reg p hp.2.le).2 (reg q hq.2.le).2 (ev p hp.2) (ev q hq.2) H
  -- the seams by continuity
  intro p hp q hq hpq
  let S := {p : Plane | |p.2| ≤ Real.pi ∧ coreRadius T p < ρ}
  have nb (z : Plane) (hz : z ∈ fullCore T ρ) : (𝓝[S] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (dense hz)
  have lY (z : Plane) (hz : z ∈ fullCore T ρ) : Tendsto T.core (𝓝[S] z) (𝓝[P] (T.core z)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(reg z hz.2).1.continuousAt.continuousWithinAt,
      eventually_mem_nhdsWithin.mono fun w hw => hP (fullCore_patch hw.2.le)⟩
  have lμ (z : Plane) (hz : z ∈ fullCore T ρ) : Tendsto (fun w => μ (T.core w)) (𝓝[S] z) (𝓝 (μ (T.core z))) :=
    (hμ.1 _ (hP (fullCore_patch hz.2))).tendsto.comp (lY z hz)
  have := nb p hp
  have := nb q hq
  have f₁ : Tendsto Prod.fst (𝓝[S] p ×ˢ 𝓝[S] q) (𝓝[S] p) := tendsto_fst
  have f₂ : Tendsto Prod.snd (𝓝[S] p ×ˢ 𝓝[S] q) (𝓝[S] q) := tendsto_snd
  have y₁ := (tendsto_nhds_of_tendsto_nhdsWithin (lY p hp)).comp f₁
  have y₂ := (tendsto_nhds_of_tendsto_nhdsWithin (lY q hq)).comp f₂
  have lim := (y₁.prodMk_nhds y₂).prodMk_nhds (((lμ p hp).comp f₁).prodMk_nhds ((lμ q hq).comp f₂))
  refine (tubePair_closed (C/T.a)).mem_of_tendsto lim ?_
  filter_upwards [(y₁.sub y₂).norm.eventually_lt_const hpq,f₁.eventually eventually_mem_nhdsWithin,
    f₂.eventually eventually_mem_nhdsWithin] with w h₁ h₂ h₃
  exact inside w.1 h₂ w.2 h₃ h₁

/-- **One collar of a full bridge.** -/
theorem full_collar_pair {N r : ℝ} (hN : 1 ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ T : FullBridge, fullBridgeData N r τ T → ∀ d : ℝ, |d| = 1 →
      ∀ {P : Set E} {μ : E → E}, unitNormalOn P μ → (∀ x ∈ planeRing false (Real.sqrt τ), flatGraph (T.f d) x ∈ P) →
      ∀ x ∈ planeRing false (Real.sqrt τ), ∀ y ∈ planeRing false (Real.sqrt τ), ‖x-y‖ ≤ Real.sqrt τ/8 →
        ‖flatGraph (T.f d) x-flatGraph (T.f d) y‖ ≤ C*‖x-y‖ ∧
        tubePair (C*|Real.log τ|) (flatGraph (T.f d) x) (flatGraph (T.f d) y) (μ (flatGraph (T.f d) x))
          (μ (flatGraph (T.f d) y)) := by
  have N0 : 0 < N := by linarith
  obtain ⟨ε,C₀,hε,hC₀,pair⟩ := collar_pair (Ψ := id) contDiffAt_id fderiv_id
  refine ⟨C₀*(1+N),by positivity,?_⟩
  have hrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0)
      |>.tendsto
  filter_upwards [self_mem_nhdsWithin,hrt.eventually_le_const hε,sqrt_log_small (show 0 < ε/N by positivity),
    Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-1)] with τ ht ρε small hlog
      T data d hd P μ hμ hP x hx y hy hxy
  have ht : 0 < τ := ht
  obtain ⟨g₁,g₂,r₁,r₂,e₁,e₂⟩ := data.2.2.2.2.1 d hd
  have s1 : 1 ≤ |Real.log τ| := by linarith [neg_le_abs (Real.log τ)]
  have ρ0 : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  have ρρ : Real.sqrt τ*Real.sqrt τ = τ := Real.mul_self_sqrt ht.le
  have hS : N*(τ*|Real.log τ|) ≤ ε*Real.sqrt τ := by
    have h := mul_le_mul_of_nonneg_left small (show 0 ≤ N*Real.sqrt τ by positivity)
    have e : N*Real.sqrt τ*(ε/N) = ε*Real.sqrt τ := by field_simp
    have e' : N*Real.sqrt τ*(Real.sqrt τ*|Real.log τ|^2) = N*(τ*|Real.log τ|^2) := by
      linear_combination N*|Real.log τ|^2*ρρ
    rw [e,e'] at h
    have q : |Real.log τ| ≤ |Real.log τ|^2 := by nlinarith
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left q ht.le) N0.le).trans h
  have ratio : N*(τ*|Real.log τ|)/(Real.sqrt τ)^2 = N*|Real.log τ| := by
    rw [Real.sq_sqrt ht.le]; field_simp
  obtain ⟨-,p₂,p₃⟩ := pair false ρ0 ρε (by positivity) hS r₁ r₂ (h := T.f d) e₁ e₂ hμ hP x hx y hy hxy
  rw [ratio] at p₃
  refine ⟨p₂.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)),p₃.mono ?_⟩
  · have := mul_pos hC₀ N0
    linarith
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hC₀.le

/-- The horizontal projection does not increase distances. -/
theorem horizontal_le {X Y : E} {x y : Plane} (hx : articlePregluingVerticalGraphProjection X = x)
    (hy : articlePregluingVerticalGraphProjection Y = y) : ‖x-y‖ ≤ ‖X-Y‖ := by
  subst hx hy
  exact max_le (PiLp.norm_apply_le (X-Y) 0) (PiLp.norm_apply_le (X-Y) 1)

/-- The vertical distance is at most the distance. -/
theorem vertical_le (f g : Plane → ℝ) (x : Plane) : |f x-g x| ≤ ‖flatGraph f x-flatGraph g x‖ := by
  have h := PiLp.norm_apply_le (flatGraph f x-flatGraph g x) 2
  refine le_trans (le_of_eq ?_) h
  have e : (flatGraph f x-flatGraph g x).ofLp 2 = f x-g x := by simp [flatGraph,articlePregluingVerticalGraphPoint]
  rw [e,Real.norm_eq_abs]

/-- **A full bridge.** Close points of the whole patch satisfy the tube condition with the constant `C/τ`. -/
theorem full_patch_pair {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hm : 0 < forceMass χ) {N r : ℝ} (hN : 1 ≤ N) (hr : 0 < r) :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ T : FullBridge, T.χ = χ → fullBridgeData N r τ T →
      ∀ {P : Set E} {μ : E → E}, unitNormalOn P μ → T.patch (Real.sqrt τ) ⊆ P →
      ∀ X ∈ T.patch (Real.sqrt τ), ∀ Y ∈ T.patch (Real.sqrt τ), ‖X-Y‖ ≤ c₀*τ → tubePair (C/τ) X Y (μ X) (μ Y) := by
  have N0 : 0 < N := by linarith
  obtain ⟨c₁,K₁,hc₁,hK₁,core⟩ := full_core_pair hc he hs hm hN hr
  obtain ⟨K₂,hK₂,collar⟩ := full_collar_pair (r := r) hN
  let c₂ := 1/(4*(1+K₂))
  have hc₂ : 0 < c₂ := by positivity
  let m := 1+4*K₂
  have m1 : 1 ≤ m := by unfold m; linarith
  let K := K₁*N+K₂
  have hK : 0 < K := by positivity
  have hrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0)
      |>.tendsto
  refine ⟨min (min (1/64) (c₁/(2*N*m))) (c₂/(2*N)),2*(K*(3*m^2+2*m)),by positivity,by positivity,?_⟩
  filter_upwards [core,collar,self_mem_nhdsWithin,hrt.eventually_lt_const one_pos,sqrt_log_small one_pos,
    Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-1)]
    with τ core collar ht ρ1 sl hlog T hχ data P μ hμ hM X hX Y hY hXY
  have ht : 0 < τ := ht
  have core := core T hχ data hμ hM
  have collar := collar T data
  obtain ⟨⟨V,-⟩,⟨h1,h2,h3⟩,-,-,-,gap⟩ := data
  obtain ⟨⟨c1,c2,c3,c4,c5⟩,⟨d1,d2,d3,d4⟩,-,-,-,seam,-⟩ := V
  set ρ := Real.sqrt τ with hρdef
  have ρ0 : 0 < ρ := Real.sqrt_pos.mpr ht
  have ρρ : ρ*ρ = τ := Real.mul_self_sqrt ht.le
  have τρ : τ ≤ ρ := by rw [← ρρ]; exact mul_le_of_le_one_left ρ0.le ρ1.le
  have size : 2*T.a ≤ ρ := by
    have := mul_le_mul_of_nonneg_left (Real.one_le_cosh 1) d1.le
    linarith
  have s1 : 1 ≤ |Real.log τ| := by linarith [neg_le_abs (Real.log τ)]
  have logτ : |Real.log τ| ≤ 1/τ := by
    rw [le_div_iff₀ ht]
    have h₁ : ρ*(ρ*|Real.log τ|^2) ≤ 1 := (mul_le_of_le_one_left (by positivity) ρ1.le).trans sl
    have h₂ : |Real.log τ| * τ ≤ |Real.log τ|^2*τ := mul_le_mul_of_nonneg_right (by nlinarith) ht.le
    have h₃ : ρ*(ρ*|Real.log τ|^2) = |Real.log τ|^2*τ := by rw [← mul_assoc,ρρ,mul_comm]
    linarith
  have k₁ : K₁/T.a ≤ K/τ := by
    rw [div_le_div_iff₀ d1 ht]
    have h₁ := mul_le_mul_of_nonneg_left h1 hK₁.le
    have h₂ : 0 ≤ K₂*T.a := by positivity
    change K₁*τ ≤ (K₁*N+K₂)*T.a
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
  have δ₂ : m*‖X-Y‖ < c₁*T.a := by
    have h₁ := hXY.trans (mul_le_mul_of_nonneg_right
      ((min_le_left (min (1/64) (c₁/(2*N*m))) (c₂/(2*N))).trans (min_le_right _ _)) ht.le)
    have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ m by linarith)
    have h₃ : m*(c₁/(2*N*m)*τ) = c₁/(2*N)*τ := by field_simp
    have h₄ : c₁/(2*N)*τ ≤ c₁/(2*N)*(N*T.a) := mul_le_mul_of_nonneg_left h1 (by positivity)
    have h₅ : c₁/(2*N)*(N*T.a) = c₁*T.a/2 := by field_simp
    have : 0 < c₁*T.a := by positivity
    linarith
  have δ₃ : ‖X-Y‖ < c₂*T.a := by
    have h₁ := hXY.trans (mul_le_mul_of_nonneg_right (min_le_right (min (1/64) (c₁/(2*N*m))) (c₂/(2*N))) ht.le)
    have h₄ : c₂/(2*N)*τ ≤ c₂/(2*N)*(N*T.a) := mul_le_mul_of_nonneg_left h1 (by positivity)
    have h₅ : c₂/(2*N)*(N*T.a) = c₂*T.a/2 := by field_simp
    have : 0 < c₂*T.a := by positivity
    linarith
  let R := planeRing false ρ
  have ab (d : ℝ) (hd : d = 1 ∨ d = -1) : |d| = 1 := by rcases hd with rfl | rfl <;> norm_num
  have colP (d : ℝ) (hd : d = 1 ∨ d = -1) : ∀ x ∈ R, flatGraph (T.f d) x ∈ P := by
    intro x hx
    rw [show R = fullAnnulus ρ from (fullAnnulus_ring ρ0).symm] at hx
    rcases hd with rfl | rfl
    · exact hM (.inl (.inr ⟨x,hx,rfl⟩))
    · exact hM (.inr ⟨x,hx,rfl⟩)
  have col (d : ℝ) (hd : d = 1 ∨ d = -1) := collar d (ab d hd) hμ (colP d hd)
  -- the two sides
  have sides (x : Plane) (hx : x ∈ R) (y : Plane) (hy : y ∈ R) :
      c₂*T.a ≤ ‖flatGraph (T.f 1) x-flatGraph (T.f (-1)) y‖ := by
    have h₁ : ‖x-y‖ ≤ ‖flatGraph (T.f 1) x-flatGraph (T.f (-1)) y‖ :=
      horizontal_le (proj_graph _ _) (proj_graph _ _)
    rcases le_or_gt ‖x-y‖ (ρ/8) with near | far
    · have h₂ := (col (-1) (.inr rfl) x hx y hy near).1
      have h₃ := vertical_le (T.f 1) (T.f (-1)) x
      have h₄ := (le_abs_self _).trans h₃
      have h₅ := norm_sub_le_norm_sub_add_norm_sub (flatGraph (T.f 1) x) (flatGraph (T.f (-1)) y) (flatGraph (T.f (-1)) x)
      rw [norm_sub_rev (flatGraph (T.f (-1)) y)] at h₅
      have h₆ := mul_le_mul_of_nonneg_left h₁ hK₂.le
      have h₇ := gap x hx
      have h₈ : T.a ≤ (1+K₂)*‖flatGraph (T.f 1) x-flatGraph (T.f (-1)) y‖ := by linarith
      change 1/(4*(1+K₂))*T.a ≤ _
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      linarith
    · have h₂ : c₂ ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      have h₃ := mul_le_mul_of_nonneg_right h₂ d1.le
      linarith
  -- the core and a collar
  have mixed (d : ℝ) (hd : d = 1 ∨ d = -1) (p : Plane) (hp : p ∈ fullCore T ρ) (x : Plane) (hx : x ∈ R)
      (δ : ‖T.core p-flatGraph (T.f d) x‖ = ‖X-Y‖) :
      tubePair (K/τ*(3*m^2+2*m)) (T.core p) (flatGraph (T.f d) x) (μ (T.core p)) (μ (flatGraph (T.f d) x)) := by
    let f := coreRadius T p
    have fρ : f ≤ ρ := hp.2
    have f0 : 0 < f := (cosh_radius_comparison c1 c2 c3 c4 c5 d1 d2 d3 p.1 (p.2 : Real.Angle)).1
    have n₂ : ‖fullRay f (p.2 : Real.Angle)-x‖ ≤ ‖X-Y‖ := by
      rw [← δ]
      exact horizontal_le (full_projection T.χ T.a T.k T.b T.c T.B (p.1,(p.2 : Real.Angle))) (proj_graph _ _)
    let q₀ := ‖toComplex x‖
    let φ := fullAngle x
    have ex : fullRay q₀ φ = x := by
      change fullRay ‖toComplex x‖ (fullAngle x) = x
      rw [toComplex_norm_eq]; exact fullRay_angle x
    have q₀ρ : ρ ≤ q₀ := hx.1
    have nr (s : ℝ) (hs : 0 ≤ s) (θ : Real.Angle) : ‖toComplex (fullRay s θ)‖ = s := by
      rw [toComplex_norm_eq,fullRay_square,Real.sqrt_sq hs]
    have n₃ : q₀-ρ ≤ 4*‖X-Y‖ := by
      have h₁ := norm_sub_norm_le (toComplex x) (toComplex (fullRay f (p.2 : Real.Angle)))
      rw [nr f f0.le,norm_sub_rev,← map_sub] at h₁
      have h₂ := toComplex_norm (fullRay f (p.2 : Real.Angle)-x)
      have := norm_nonneg (X-Y)
      change q₀-f ≤ _ at h₁
      linarith
    have z : fullRay ρ φ ∈ R := by
      change ρ ≤ ‖toComplex (fullRay ρ φ)‖ ∧ ‖toComplex (fullRay ρ φ)‖ ≤ 4*ρ
      rw [nr ρ ρ0.le]
      exact ⟨le_rfl,by linarith⟩
    have n₄ : ‖fullRay ρ φ-x‖ ≤ 4*‖X-Y‖ := by
      have e : x-fullRay ρ φ = fullRay (q₀-ρ) φ := by
        nth_rewrite 1 [← ex]
        ext <;> simp [fullRay,sub_mul]
      rw [norm_sub_rev,e]
      refine (toComplex_lower _).trans ?_
      rw [nr _ (by linarith)]
      exact n₃
    have n₅ : ‖fullRay ρ φ-x‖ ≤ ρ/8 := by linarith
    obtain ⟨l,t₁⟩ := col d hd _ z x hx n₅
    have l' : ‖flatGraph (T.f d) (fullRay ρ φ)-flatGraph (T.f d) x‖ ≤ 4*K₂*‖X-Y‖ := by
      have := mul_le_mul_of_nonneg_left n₄ hK₂.le
      linarith
    -- the seam point in the core
    let q : Plane := (fullCut T.χ T.a T.k T.b T.c d ρ φ,φ.toReal)
    have cq : ((φ.toReal : ℝ) : Real.Angle) = φ := Real.Angle.coe_toReal φ
    have hq : q ∈ fullCore T ρ := by
      refine ⟨Real.Angle.abs_toReal_le_pi φ,?_⟩
      change fullRadius T.χ T.a T.k T.b T.c (fullCut T.χ T.a T.k T.b T.c d ρ φ,((φ.toReal : ℝ) : Real.Angle)) ≤ ρ
      rw [cq]
      exact (fullCut_spec c1 c2 c3 c4 c5 d1 d2 d3 d4 (ab d hd) φ).2.1.le
    have eq : T.core q = flatGraph (T.f d) (fullRay ρ φ) := by
      rw [seam d (ab d hd) φ]
      change fullPoint T.χ T.a T.k T.b T.c T.B (fullCut T.χ T.a T.k T.b T.c d ρ φ,((φ.toReal : ℝ) : Real.Angle)) = _
      rw [cq]
    have dPZ : ‖T.core p-flatGraph (T.f d) (fullRay ρ φ)‖ ≤ m*‖X-Y‖ := by
      have h₁ := norm_sub_le_norm_sub_add_norm_sub (T.core p) (flatGraph (T.f d) x) (flatGraph (T.f d) (fullRay ρ φ))
      have h₂ := norm_sub_le_norm_sub_add_norm_sub (T.core p) (flatGraph (T.f d) (fullRay ρ φ)) (flatGraph (T.f d) x)
      rw [δ,norm_sub_rev (flatGraph (T.f d) x)] at h₁
      change _ ≤ (1+4*K₂)*‖X-Y‖
      linarith
    have t₂ := (core p hp q hq (by rw [eq]; exact dPZ.trans_lt δ₂)).mono k₁
    rw [eq] at t₂
    refine t₂.trans K0 (t₁.mono k₂) (by rw [δ]; exact dPZ) (by
      rw [δ]
      have := norm_nonneg (X-Y)
      change _ ≤ (1+4*K₂)*‖X-Y‖
      linarith)
  -- one collar
  have same (d : ℝ) (hd : d = 1 ∨ d = -1) (x : Plane) (hx : x ∈ R) (y : Plane) (hy : y ∈ R)
      (δ : ‖flatGraph (T.f d) x-flatGraph (T.f d) y‖ = ‖X-Y‖) :
      tubePair (K/τ) (flatGraph (T.f d) x) (flatGraph (T.f d) y) (μ (flatGraph (T.f d) x)) (μ (flatGraph (T.f d) y)) := by
    have n₂ : ‖x-y‖ ≤ ‖flatGraph (T.f d) x-flatGraph (T.f d) y‖ := horizontal_le (proj_graph _ _) (proj_graph _ _)
    exact (col d hd x hx y hy (by rw [δ] at n₂; linarith)).2.mono k₂
  have pieces (Z : E) (hZ : Z ∈ T.patch ρ) : (∃ p ∈ fullCore T ρ, T.core p = Z) ∨
      ∃ d : ℝ, (d = 1 ∨ d = -1) ∧ ∃ x ∈ R, flatGraph (T.f d) x = Z := by
    rw [show R = fullAnnulus ρ from (fullAnnulus_ring ρ0).symm]
    rcases hZ with (⟨⟨⟨σ,φ⟩,hr⟩,rfl⟩ | ⟨x,hx,h⟩) | ⟨x,hx,h⟩
    · have cq : ((φ.toReal : ℝ) : Real.Angle) = φ := Real.Angle.coe_toReal φ
      refine .inl ⟨(σ,φ.toReal),⟨Real.Angle.abs_toReal_le_pi φ,?_⟩,?_⟩
      · change fullRadius T.χ T.a T.k T.b T.c (σ,((φ.toReal : ℝ) : Real.Angle)) ≤ ρ
        rw [cq]; exact hr
      · change fullPoint T.χ T.a T.k T.b T.c T.B (σ,((φ.toReal : ℝ) : Real.Angle)) = fullPoint T.χ T.a T.k T.b T.c T.B (σ,φ)
        rw [cq]
    · exact .inr ⟨1,.inl rfl,x,hx,h⟩
    · exact .inr ⟨-1,.inr rfl,x,hx,h⟩
  rcases pieces X hX with ⟨p,hp,rfl⟩ | ⟨d,hd,x,hx,rfl⟩ <;> rcases pieces Y hY with ⟨q,hq,rfl⟩ | ⟨e,he',y,hy,rfl⟩
  · refine ((core p hp q hq ?_).mono k₁).mono direct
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
