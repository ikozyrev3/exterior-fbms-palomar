module

public import SteklovLean.Realization.Embedding.CollarPair
public import SteklovLean.Realization.Embedding.OuterStack
public import SteklovLean.Realization.Embedding.StackSameSheet
public import SteklovLean.Realization.Finite.StackCollarNhds

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Two close points of one collar of an actual half bridge. -/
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

theorem toComplex_norm_eq (x : Plane) : ‖toComplex x‖ = Real.sqrt (articlePregluingRadiusSq x) := by
  rw [toComplex_apply,Complex.norm_eq_sqrt_sq_add_sq]; rfl

theorem halfCollar_ring {ρ : ℝ} (hρ : 0 < ρ) : halfCollar ρ = planeRing true ρ := by
  ext x
  have n0 : 0 ≤ articlePregluingRadiusSq x := by unfold articlePregluingRadiusSq; positivity
  have e : x ∈ planeRing true ρ ↔ (ρ ≤ ‖toComplex x‖ ∧ ‖toComplex x‖ ≤ 4*ρ) ∧ 0 ≤ x.1 := Iff.rfl
  rw [e,toComplex_norm_eq,Real.le_sqrt hρ.le n0,Real.sqrt_le_left (by positivity)]
  exact and_comm

theorem collar_eq (χ : ℝ → ℝ) (a c : ℝ) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ) (O : ℝ → Plane → ℝ) (ρ d : ℝ) (x : Plane) :
    (halfBridgeOf χ a c B v O).collar ρ d x = interpolant χ a (articleBridgeMiddleGraphTraceFreeCoefficient B) c ρ B
      (gapPlane v) O d ((toComplex x).re,(toComplex x).im) := rfl

/-- The data of a half bridge which the tube estimate uses. In comparison with `halfInnerData` the middle graph is
known only on the disk of radius `4√τ`, where it agrees with a graph `B'` of fixed size, and for one exponent. -/
def halfTubeData (A r τ a c β : ℝ) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ) : Prop :=
  (∃ (B' : Plane → ℝ) (k t : ℝ), EqOn (uncurry B) B' (closedBall 0 (4*Real.sqrt τ)) ∧
    BridgeTail.MiddleGraph true β A r k t (A*(τ*|Real.log τ|)^2) B') ∧
  0 < a ∧ τ ≤ A*a ∧ a ≤ A*τ ∧ |c| ≤ A*a ∧ halfGapEstimate A τ a c β v ∧
  ContDiffOn ℝ ∞ v (BridgeTail.ringP true (Real.sqrt τ))

theorem halfTubeData.of_inner {A r τ a c β : ℝ} {B : ℝ → ℝ → ℝ} {v : ℂ → ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (h : halfInnerData A r τ a c β B v) : halfTubeData A r τ a c β B v := by
  obtain ⟨⟨k,t,m⟩,h⟩ := h
  exact ⟨⟨uncurry B,k,t,fun _ _ => rfl,m β hβ hβ1⟩,h⟩

/-- The two height functions of one collar, for the actual data of a half bridge. -/
theorem half_collar_sizes {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ) {A r C₁ β : ℝ}
    (hr : 0 < r) (hC₁ : 0 < C₁) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ N : ℝ, 0 < N ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (a c : ℝ) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ) (O : ℝ → Plane → ℝ),
      halfTubeData A r τ a c β B v → halfOuterSize C₁ τ B v O → ∀ d : ℝ, |d| = 1 →
      ∃ g₁ g₂ : ℂ → ℝ, RingSize true (Real.sqrt τ) (N*(τ*|Real.log τ|)) g₁ ∧
        RingSize true (Real.sqrt τ) (N*(τ*|Real.log τ|)) g₂ ∧
        (∀ x ∈ planeRing true (Real.sqrt τ), ‖toComplex x‖ ≤ 3*Real.sqrt τ →
          (halfBridgeOf χ a c B v O).collar (Real.sqrt τ) d x = g₁ (toComplex x)) ∧
        ∀ x ∈ planeRing true (Real.sqrt τ), 2*Real.sqrt τ ≤ ‖toComplex x‖ →
          (halfBridgeOf χ a c B v O).collar (Real.sqrt τ) d x = g₂ (toComplex x) := by
  have hK : 1 ≤ max A 1 := le_max_right _ _
  have AK : A ≤ max A 1 := le_max_left _ _
  obtain ⟨C₂,hC₂,inner⟩ := half_interpolant_size hc he hs hn hm hK hr hβ hβ1
  refine ⟨max C₁ C₂,hC₁.trans_le (le_max_left _ _),?_⟩
  filter_upwards [inner,self_mem_nhdsWithin] with τ inner ht a c B v O data outer d hd
  have ht : 0 < τ := ht
  have ρ0 : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  have T0 : 0 ≤ τ*|Real.log τ| := by positivity
  obtain ⟨⟨B',k,t,eB,mid⟩,ha,h₁,h₂,h₃,gap,_⟩ := data
  have mid' : BridgeTail.MiddleGraph true β (max A 1) r k t (A*(τ*|Real.log τ|)^2) B' :=
    { mid with norm := mid.norm.trans AK }
  have gap' : halfGapEstimate (max A 1) τ a c β v := by
    intro r hr
    refine ⟨(gap r hr).1,(gap r hr).2.trans ?_⟩
    have q₁ : 0 ≤ a*(|Real.log τ|^2*r^2) := by positivity
    have := mul_le_mul_of_nonneg_right AK q₁
    linarith
  obtain ⟨g₁,m₁,n₁,e₁⟩ := inner a c k t _ B B' v ha
    (h₁.trans (mul_le_mul_of_nonneg_right AK ha.le)) (h₂.trans (mul_le_mul_of_nonneg_right AK ht.le))
    (h₃.trans (mul_le_mul_of_nonneg_right AK ha.le)) eB mid' gap' d hd O
  obtain ⟨g₂,m₂,_,e₂⟩ := outer d hd
  exact ⟨g₁,g₂,(RingSize.of_holder (by norm_num) ρ0 m₁ n₁).mono ρ0
      (mul_le_mul_of_nonneg_right (le_max_right _ _) T0),
    m₂.mono ρ0 (mul_le_mul_of_nonneg_right (le_max_left _ _) T0),
    fun z hz h => (collar_eq χ a c B v O _ d z).trans (e₁ (toComplex z) hz h),
    fun z hz h => (collar_eq χ a c B v O _ d z).trans
      (e₂ (toComplex z) hz h χ a (articleBridgeMiddleGraphTraceFreeCoefficient B) c)⟩

/-- **One collar of a half bridge.** The constant depends only on the bounds of the bridge data. -/
theorem half_collar_pair {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ) {A r C₁ β : ℝ}
    (hr : 0 < r) (hC₁ : 0 < C₁) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (a c : ℝ) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ) (O : ℝ → Plane → ℝ),
      halfTubeData A r τ a c β B v → halfOuterSize C₁ τ B v O → ∀ d : ℝ, |d| = 1 →
      let Y := collarGraph (halfBridgeOf χ a c B v O) (Real.sqrt τ) d
      ∀ {P : Set E} {μ : E → E}, unitNormalOn P μ → (∀ x ∈ halfCollar (Real.sqrt τ), Y x ∈ P) →
      ∀ x ∈ halfCollar (Real.sqrt τ), ∀ y ∈ halfCollar (Real.sqrt τ), ‖x-y‖ ≤ Real.sqrt τ/8 →
        1/2*‖x-y‖ ≤ ‖Y x-Y y‖ ∧ ‖Y x-Y y‖ ≤ C*‖x-y‖ ∧
        tubePair (C*|Real.log τ|) (Y x) (Y y) (μ (Y x)) (μ (Y y)) := by
  obtain ⟨ε,C₀,hε,hC₀,pair⟩ := collar_pair sphereChart_first_order.1 sphereChart_first_order.2
  obtain ⟨N,hN,sizes⟩ := half_collar_sizes hc he hs hn hm (A := A) hr hC₁ hβ hβ1
  refine ⟨C₀*(1+N),by positivity,?_⟩
  have hrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0)
      |>.tendsto
  filter_upwards [sizes,self_mem_nhdsWithin,hrt.eventually_le_const hε,
    sqrt_log_small (show 0 < ε/N by positivity),
    Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-1)] with τ sizes ht ρε small hlog
      a c B v O data outer d hd
  have ht : 0 < τ := ht
  obtain ⟨g₁,g₂,r₁,r₂,e₁,e₂⟩ := sizes a c B v O data outer d hd
  generalize hD : halfBridgeOf χ a c B v O = D at e₁ e₂ ⊢
  clear sizes data outer hD
  intro Y P μ hμ hP x hx y hy hxy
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
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left q ht.le) hN.le).trans h
  have ratio : N*(τ*|Real.log τ|)/(Real.sqrt τ)^2 = N*|Real.log τ| := by
    rw [Real.sq_sqrt ht.le]; field_simp
  rw [halfCollar_ring ρ0] at hP hx hy
  obtain ⟨p₁,p₂,p₃⟩ := pair true ρ0 ρε (by positivity) hS r₁ r₂ (h := D.collar (Real.sqrt τ) d) e₁ e₂
    hμ hP x hx y hy hxy
  rw [ratio] at p₃
  refine ⟨p₁,p₂.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)),p₃.mono ?_⟩
  · have := mul_pos hC₀ hN
    linarith
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hC₀.le

end SteklovLean.Realization.Embedding
