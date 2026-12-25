module

public import SteklovLean.Realization.Embedding.BridgeNear
public import SteklovLean.Realization.Embedding.HalfCollarGap

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Two close points of the core of an actual half bridge, with the unit normal of the surface. -/
noncomputable section
open Set Filter Topology Metric Function
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Embedding
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.StackOuter

private abbrev Plane := ℝ × ℝ
private abbrev E := ExteriorAmbient

/-- The part of the core inside the seam. -/
def openCore (χ : ℝ → ℝ) (a k c ρ : ℝ) : Set Plane := {p | p ∈ halfStrip ∧ forcedFactor χ a k c p.1 p.2 < ρ}

theorem openCore_subset {χ : ℝ → ℝ} {a k c ρ : ℝ} : openCore χ a k c ρ ⊆ coreDomain χ a k c ρ :=
  fun _ h => ⟨h.1,h.2.le⟩

theorem halfStrip_uniqueDiff : UniqueDiffOn ℝ halfStrip := by
  have e : halfStrip = (univ : Set ℝ) ×ˢ Icc (-(Real.pi/2)) (Real.pi/2) := by
    ext p; simp [halfStrip,abs_le]
  rw [e]
  exact uniqueDiffOn_univ.prod (uniqueDiffOn_Icc (by linarith [Real.pi_pos]))

/-- **The core of a half bridge.** -/
theorem half_core_pair {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ) {A r β : ℝ}
    (hr : 0 < r) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (a c : ℝ) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ),
      halfTubeData A r τ a c β B v →
      let k := articleBridgeMiddleGraphTraceFreeCoefficient B
      let Y := coreLift χ a k c B
      ∀ {P : Set E} {μ : E → E}, unitNormalOn P μ → (∀ p ∈ coreDomain χ a k c (Real.sqrt τ), Y p ∈ P) →
      ∀ p ∈ openCore χ a k c (Real.sqrt τ), ∀ q ∈ openCore χ a k c (Real.sqrt τ), ‖Y p-Y q‖ ≤ c₀*a →
        a/2*‖p-q‖ ≤ ‖Y p-Y q‖ ∧ tubePair (C/a) (Y p) (Y q) (μ (Y p)) (μ (Y q)) := by
  let K := max A 1
  have K1 : 1 ≤ K := le_max_right _ _
  have K0 : 0 < K := by linarith
  have AK : A ≤ K := le_max_left _ _
  obtain ⟨δ,c₀,C,hδ,hc₀,hC,tube⟩ := bridge_tube hc he hs hm (K := 2*K) (U := K) (W := 4*K) (by positivity) K0
    (by positivity)
  refine ⟨c₀,C,hc₀,hC,?_⟩
  have hrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0)
      |>.tendsto
  filter_upwards [half_core_small hr hβ hβ1,self_mem_nhdsWithin,
    hrt.eventually_lt_const (show 0 < min (δ/2) (r/7) by positivity)] with τ small ht sm
  intro a c B v data k Y P μ hμ hP p hp q hq hpq
  have ht : 0 < τ := ht
  obtain ⟨⟨ak,cc,ar⟩,mem,nm,sl,⟨-,R1⟩,B',t,eB,hk,hk2,jet⟩ := small a c B v data
  obtain ⟨-,ha,h1,-,h3,-,-⟩ := data
  set ρ := Real.sqrt τ
  have ρ0 : 0 < ρ := Real.sqrt_pos.mpr ht
  have ρρ : ρ*ρ = τ := Real.mul_self_sqrt ht.le
  have s₁ : ρ < δ/2 := sm.trans_le (min_le_left _ _)
  have s₂ : ρ < r/7 := sm.trans_le (min_le_right _ _)
  have size : 2*a ≤ ρ := by
    have := mul_le_mul_of_nonneg_left (Real.one_le_cosh 1) ha.le
    linarith
  have good (z : Plane) (hz : z ∈ openCore χ a k c ρ) : |z.2| ≤ (if true then Real.pi/2 else Real.pi) ∧
      a*Real.cosh z.1 ≤ δ ∧ 3*(a*Real.cosh z.1) < r ∧ (a*Real.cosh z.1)^2 ≤ 4*K*a := by
    have dev := (abs_le.mp (forced_deviation hc he hs hn hm ha ak cc z.1 hz.1)).1
    have hz2 := hz.2
    have top : a*Real.cosh z.1 ≤ 2*ρ := by linarith
    have c0 : 0 ≤ a*Real.cosh z.1 := by positivity
    refine ⟨hz.1,by linarith,by linarith,?_⟩
    have h₁ : τ ≤ K*a := h1.trans (mul_le_mul_of_nonneg_right AK ha.le)
    have h₂ := pow_le_pow_left₀ c0 top 2
    have h₃ : (2*ρ)^2 = 4*τ := by rw [← ρρ]; ring
    linarith
  have germ (z : Plane) (hz : z ∈ openCore χ a k c ρ) : Y =ᶠ[𝓝 z] InitialError.forcedBridge true χ a k 0 c B' := by
    have dev := (abs_le.mp (forced_deviation hc he hs hn hm ha ak cc z.1 hz.1)).1
    have hz2 := hz.2
    have cont : Continuous fun w : Plane => a*Real.cosh w.1 := by fun_prop
    filter_upwards [cont.continuousAt.eventually_lt_const (show a*Real.cosh z.1 < 4*ρ by linarith)] with w hw
    change InitialError.forcedBridge true χ a k 0 c (uncurry B) w = _
    unfold InitialError.forcedBridge
    rw [InitialError.rawPoint_congr' true w (B := uncurry B) (B' := B')
      (eB (mem_closedBall_zero_iff.mpr ((InitialError.foot_norm ha w).trans hw.le)))]
  have reg (z : Plane) (hz : z ∈ openCore χ a k c ρ) :=
    core_immersion hc he hs hn hm ha ak cc B mem nm sl size rfl (by linarith) (openCore_subset hz)
  have ev (z : Plane) (hz : z ∈ openCore χ a k c ρ) : ∀ᶠ w in 𝓝[halfStrip] z, Y w ∈ P := by
    have cont : Continuous fun p : Plane => forcedFactor χ a k c p.1 p.2 := (forced_radius_smooth hc true a k 0 c).continuous
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (cont.continuousAt.eventually_lt_const hz.2)] with w hw hw2
    exact hP w (openCore_subset ⟨hw,hw2⟩)
  have T := tube true jet (by linarith) hk2 ha
    (show |(0:ℝ)|+|c| ≤ K*a by rw [abs_zero,zero_add]; exact h3.trans (mul_le_mul_of_nonneg_right AK ha.le)) p q (good p hp) (good q hq)
    (by rw [← (germ p hp).eq_of_nhds,← (germ q hq).eq_of_nhds]; exact hpq)
  rw [← (germ p hp).eq_of_nhds,← (germ q hq).eq_of_nhds,← (germ p hp).fderiv_eq,← (germ q hq).fderiv_eq] at T
  obtain ⟨T₁,n,n0,T₂⟩ := T
  have n0 := n0 rfl
  subst n0
  have e : (q+(0,((0:ℤ):ℝ)*(2*Real.pi)) : Plane) = q := by ext <;> simp
  rw [e] at T₂
  refine ⟨T₂,?_⟩
  exact unitNormalOn.pair hμ (f := Y) (g := Y) (hP p (openCore_subset hp)) (hP q (openCore_subset hq))
    ((reg p hp).1.differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt
    ((reg q hq).1.differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt
    (halfStrip_uniqueDiff p hp.1) (halfStrip_uniqueDiff q hq.1) (reg p hp).2 (reg q hq).2 (ev p hp) (ev q hq) T₁

end SteklovLean.Realization.Embedding
