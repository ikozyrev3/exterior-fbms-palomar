module

public import SteklovLean.Realization.Embedding.HalfCollarPair

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The two sides of the collar of an actual half bridge. Over one point their heights differ at least by the
waist `a`, on the whole closed half ring, and any two points of the two sides have distance at least `c a`. -/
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

/-- A gap survives a blend. -/
theorem blend_gap {u v e : ℝ} {f g F G : Plane → ℝ} {x : Plane} (hf : f x+e ≤ F x) (hg : g x+e ≤ G x) :
    articlePregluingGraphBlend u v f g x+e ≤ articlePregluingGraphBlend u v F G x := by
  obtain ⟨h0,h1⟩ := articlePregluingRadialWeight_mem_Icc (r₀ := u) (r₁ := v) x
  unfold articlePregluingGraphBlend
  have a₁ := mul_le_mul_of_nonneg_left hf h0
  have a₂ := mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr h1)
  linarith

/-- The smallness conditions of the core, from the data of the bridge. -/
theorem half_core_small {A r β : ℝ} (hr : 0 < r) (hβ : 0 < β) (hβ1 : β < 1) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (a c : ℝ) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ), halfTubeData A r τ a c β B v →
      let k := articleBridgeMiddleGraphTraceFreeCoefficient B
      let ρ := Real.sqrt τ
      (a*(14+3*|k|/4) ≤ 1/4 ∧ |c| ≤ 1/24 ∧ a*(Real.cosh 1+1) ≤ ρ) ∧
      ScaledHolder.MemScaledHolder (ball (0 : ℝ × ℝ) (5/2*ρ)) 6 β (5/2*ρ) (uncurry B) ∧
      ScaledHolder.scaledHolderNorm (ball (0 : ℝ × ℝ) (5/2*ρ)) 6 β (5/2*ρ) (uncurry B) ≤ 5/2*ρ/64 ∧
      fderiv ℝ (uncurry B) 0 = 0 ∧ (|c| * (5/2*ρ) ≤ a/64 ∧ 5/2*ρ ≤ 1/64) ∧ ∃ (B' : Plane → ℝ) (t : ℝ),
        EqOn (uncurry B) B' (closedBall 0 (4*ρ)) ∧ |k| ≤ max A 1 ∧ |t| ≤ 2*max A 1 ∧
        BridgeCurvature.MiddleJet B' r (2*max A 1) k t := by
  let K := max A 1
  have K1 : 1 ≤ K := le_max_right _ _
  have K0 : 0 < K := by linarith
  have AK : A ≤ K := le_max_left _ _
  have hrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0)
      |>.tendsto
  filter_upwards [self_mem_nhdsWithin,hrt.eventually_lt_const (show 0 < min (1/(1280*K)) (r/5) by positivity),
    hrt.eventually_lt_const (show 0 < 1/(K*(Real.cosh 1+1)) by positivity),
    hrt.eventually_lt_const (show 0 < 1/(4*K*(14+3*K/4)) by positivity)] with τ ht s₁ s₂ s₃
  intro a c B v data k ρ
  have ht : 0 < τ := ht
  obtain ⟨⟨B',k',t,eB,mg⟩,ha,-,h2,h3,-,-⟩ := data
  have m := InitialError.middleGraph_weaken AK le_rfl mg
  have ρ0 : 0 < ρ := Real.sqrt_pos.mpr ht
  have ek : k = k' := InitialError.traceFree_eq (by positivity) eB m
  obtain ⟨hk,hk2⟩ := m.coeff hr
  rw [← ek] at m hk
  have ρρ : ρ*ρ = τ := Real.mul_self_sqrt ht.le
  have p₁ : ρ < 1/(1280*K) := s₁.trans_le (min_le_left _ _)
  have p₂ : ρ < r/5 := s₁.trans_le (min_le_right _ _)
  change ρ < _ at s₂ s₃
  rw [lt_div_iff₀ (by positivity)] at p₁ s₂ s₃
  have Kρ : ρ ≤ ρ*K := le_mul_of_one_le_right ρ0.le K1
  have ρ1 : ρ < 1 := by linarith
  have h2' : a ≤ K*(ρ*ρ) := by rw [ρρ]; exact h2.trans (mul_le_mul_of_nonneg_right AK ht.le)
  have h2'' : a ≤ K*ρ := h2'.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left ρ0.le ρ1.le) K0.le)
  have h3' : |c| ≤ K*a := h3.trans (mul_le_mul_of_nonneg_right AK ha.le)
  have R0 : 0 < 5/2*ρ := by positivity
  obtain ⟨mem,nm⟩ := m.ball_norm (R := 5/2*ρ) R0 (by linarith) (by linarith)
  have eB' : EqOn B' (uncurry B) (ball 0 (5/2*ρ)) := fun x hx =>
    (eB (ball_subset_closedBall (ball_subset_ball (by linarith) hx))).symm
  have mem' := mem.congr eB'
  have nm' : ScaledHolder.scaledHolderNorm (ball (0 : ℝ × ℝ) (5/2*ρ)) 6 β (5/2*ρ) (uncurry B) =
      ScaledHolder.scaledHolderNorm (ball (0 : ℝ × ℝ) (5/2*ρ)) 6 β (5/2*ρ) B' := by
    unfold ScaledHolder.scaledHolderNorm
    rw [ScaledHolder.eScaledHolderNorm_congr _ _ _ _ eB']
  have sl : fderiv ℝ (uncurry B) 0 = 0 := by
    rw [Filter.EventuallyEq.fderiv_eq (eventually_of_mem (ball_mem_nhds 0 R0) fun x hx => (eB' hx).symm)]
    exact m.slope
  refine ⟨⟨?_,?_,?_⟩,mem',?_,sl,⟨?_,by linarith⟩,B',t,eB,hk,hk2,m.middleJet hr (by linarith)⟩
  · have h₁ : a*(14+3*|k|/4) ≤ K*ρ*(14+3*K/4) := by gcongr
    linarith
  · have h₁ : K*a ≤ K*(K*(ρ*ρ)) := mul_le_mul_of_nonneg_left h2' K0.le
    have h₂ : K*(K*(ρ*ρ)) = (ρ*K)*(ρ*K) := by ring
    have h₃ : ρ*K ≤ 1/1280 := by linarith
    have h₄ : (ρ*K)*(ρ*K) ≤ 1/1280*1 := mul_le_mul h₃ (by linarith) (by positivity) (by norm_num)
    linarith
  · have h₁ := mul_le_mul_of_nonneg_right h2' (show 0 ≤ Real.cosh 1+1 by positivity)
    have h₂ := mul_le_mul_of_nonneg_left s₂.le ρ0.le
    linarith
  · refine (nm'.trans_le nm).trans ?_
    have := mul_le_mul_of_nonneg_left p₁.le (show 0 ≤ 5/2*ρ by positivity)
    linarith
  · have h₁ := mul_le_mul_of_nonneg_right h3' R0.le
    have h₂ := mul_le_mul_of_nonneg_left p₁.le ha.le
    linarith

/-- The tails of the two ends of a half bridge differ by at least the waist. -/
theorem half_tail_gap {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ) {A r β : ℝ}
    (hr : 0 < r) (hβ : 0 < β) (hβ1 : β < 1) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (a c : ℝ) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ), halfTubeData A r τ a c β B v →
      ∀ x ∈ halfCollar (Real.sqrt τ), articlePregluingRadiusSq x ≤ (2*Real.sqrt τ)^2 →
        tailHeight χ a (articleBridgeMiddleGraphTraceFreeCoefficient B) c (-1) B x+a <
          tailHeight χ a (articleBridgeMiddleGraphTraceFreeCoefficient B) c 1 B x := by
  filter_upwards [half_core_small hr hβ hβ1,self_mem_nhdsWithin] with τ small ht a c B v data x hx hx2
  have ρ0 : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  obtain ⟨⟨-,-,hw⟩,mem,hM,sl,⟨hca,hRs⟩,-⟩ := small a c B v data
  have ha := data.2.1
  have hφ := half_angle_bound hx.1
  refine forced_tail_gap hc he hs hn hm ha hw B hRs mem hM sl rfl rfl hca hφ ⟨?_,?_⟩
  · exact Real.le_sqrt_of_sq_le hx.2.1
  · exact Real.sqrt_le_iff.mpr ⟨by positivity,hx2⟩

/-- **The gap of the two sides over one point.** -/
theorem half_collar_gap {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ) {A r C₁ β : ℝ}
    (hr : 0 < r) (hC₁ : 0 < C₁) (hβ : 0 < β) (hβ1 : β < 1) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (a c : ℝ) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ) (O : ℝ → Plane → ℝ),
      halfTubeData A r τ a c β B v → halfOuterSize C₁ τ B v O → ∀ x ∈ halfCollar (Real.sqrt τ),
        (halfBridgeOf χ a c B v O).collar (Real.sqrt τ) (-1) x+a ≤
          (halfBridgeOf χ a c B v O).collar (Real.sqrt τ) 1 x := by
  let K := max A 1
  have K0 : 0 < K := lt_of_lt_of_le one_pos (le_max_right _ _)
  have AK : A ≤ K := le_max_left _ _
  have hrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0)
      |>.tendsto
  filter_upwards [half_tail_gap hc he hs hn hm hr hβ hβ1,eventually_gap_lower K0,self_mem_nhdsWithin,
    sqrt_log_small (show 0 < 1/(2*C₁*K) by positivity),hrt.eventually_le_const one_pos]
    with τ tail low ht small ρ1 a c B v O data outer x hx
  have ht : 0 < τ := ht
  have tail' := tail a c B v data x hx
  obtain ⟨-,ha,h1,h2,h3,gap,-⟩ := data
  set ρ := Real.sqrt τ
  have ρ0 : 0 < ρ := Real.sqrt_pos.mpr ht
  have ρρ : ρ*ρ = τ := Real.mul_self_sqrt ht.le
  have gap' : halfGapEstimate K τ a c β v := InitialError.halfGapEstimate_mono AK ha gap
  have hx' : x ∈ planeRing true ρ := by rw [← halfCollar_ring ρ0]; exact hx
  have hv : a ≤ v (toComplex x) := low a c β v ha (h2.trans (mul_le_mul_of_nonneg_right AK ht.le))
    (h3.trans (mul_le_mul_of_nonneg_right AK ha.le)) gap' _ hx'
  have nx := toComplex_norm_eq x
  rcases le_or_gt (articlePregluingRadiusSq x) ((2*ρ)^2) with near | far
  · have h3ρ : articlePregluingRadiusSq x ≤ (3*ρ)^2 := near.trans (by nlinarith)
    change articlePregluingGraphBlend ρ (2*ρ) _ (articlePregluingOuterInterpolation ρ _ _) x+a ≤
      articlePregluingGraphBlend ρ (2*ρ) _ (articlePregluingOuterInterpolation ρ _ _) x
    refine blend_gap (tail' near).le ?_
    rw [articlePregluingOuterInterpolation_eq_plateau ρ0 _ _ _ h3ρ,
      articlePregluingOuterInterpolation_eq_plateau ρ0 _ _ _ h3ρ]
    unfold articlePregluingPlateauGraph
    change uncurry B x+(-1)*v (toComplex x)+a ≤ uncurry B x+1*v (toComplex x)
    linarith
  · have far' : 2*ρ ≤ ‖toComplex x‖ := by rw [nx]; exact Real.le_sqrt_of_sq_le far.le
    obtain ⟨g₁,-,w₁,e₁⟩ := outer 1 abs_one
    obtain ⟨g₂,-,w₂,e₂⟩ := outer (-1) (by norm_num)
    have q₁ := (abs_le.mp (w₁ _ hx')).1
    have q₂ := (abs_le.mp (w₂ _ hx')).2
    rw [collar_eq,collar_eq,e₁ _ hx' far' χ a _ c,e₂ _ hx' far' χ a _ c]
    have h₄ : C₁*(τ*|Real.log τ|)^2 ≤ a/2 := by
      have t₁ : ρ*(ρ*|Real.log τ|^2) ≤ 1/(2*C₁*K) := (mul_le_of_le_one_left (by positivity) ρ1).trans small
      have t₂ : τ*|Real.log τ|^2 ≤ 1/(2*C₁*K) := by rwa [← mul_assoc,ρρ] at t₁
      have t₃ : τ ≤ K*a := h1.trans (mul_le_mul_of_nonneg_right AK ha.le)
      calc C₁*(τ*|Real.log τ|)^2 = C₁*τ*(τ*|Real.log τ|^2) := by ring
        _ ≤ C₁*(K*a)*(1/(2*C₁*K)) := by gcongr
        _ = a/2 := by field_simp
    linarith

/-- The collars are Lipschitz graphs near the origin of the chart. -/
theorem half_collar_lipschitz {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ) {A r C₁ β ε : ℝ}
    (hr : 0 < r) (hC₁ : 0 < C₁) (hβ : 0 < β) (hβ1 : β < 1) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (a c : ℝ) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ) (O : ℝ → Plane → ℝ),
      halfTubeData A r τ a c β B v → halfOuterSize C₁ τ B v O → ∀ d : ℝ, |d| = 1 →
      let D := halfBridgeOf χ a c B v O
      let ρ := Real.sqrt τ
      (∀ x ∈ halfCollar ρ, articlePregluingVerticalGraphPoint (D.collar ρ d) x ∈ ball (0:E) ε) ∧
      ∀ x ∈ halfCollar ρ, ∀ y ∈ halfCollar ρ, ‖x-y‖ ≤ ρ/8 →
        ‖collarGraph D ρ d x-collarGraph D ρ d y‖ ≤ C*‖x-y‖ := by
  obtain ⟨ε₁,C,hε₁,hC,pair⟩ := ring_pair sphereChart_first_order.1 sphereChart_first_order.2
  obtain ⟨N,hN,sizes⟩ := half_collar_sizes hc he hs hn hm (A := A) hr hC₁ hβ hβ1
  refine ⟨C,hC,?_⟩
  let e := min (min ε₁ 1) (ε/16)
  have he0 : 0 < e := by positivity
  have hrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0)
      |>.tendsto
  filter_upwards [sizes,self_mem_nhdsWithin,hrt.eventually_le_const he0,
    sqrt_log_small (show 0 < e/N by positivity),
    Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-1)] with τ sizes ht ρe small hlog
      a c B v O data outer d hd
  have ht : 0 < τ := ht
  obtain ⟨g₁,g₂,r₁,r₂,e₁,e₂⟩ := sizes a c B v O data outer d hd
  generalize halfBridgeOf χ a c B v O = D at e₁ e₂ ⊢
  clear sizes data outer
  intro D' ρ
  have s1 : 1 ≤ |Real.log τ| := by linarith [neg_le_abs (Real.log τ)]
  have ρ0 : 0 < ρ := Real.sqrt_pos.mpr ht
  have ρρ : ρ*ρ = τ := Real.mul_self_sqrt ht.le
  have hS : N*(τ*|Real.log τ|) ≤ e*ρ := by
    have h := mul_le_mul_of_nonneg_left small (show 0 ≤ N*ρ by positivity)
    have q₁ : N*ρ*(e/N) = e*ρ := by field_simp
    have q₂ : N*ρ*(ρ*|Real.log τ|^2) = N*(τ*|Real.log τ|^2) := by linear_combination N*|Real.log τ|^2*ρρ
    change N*ρ*(ρ*|Real.log τ|^2) ≤ _ at h
    rw [q₁,q₂] at h
    have q : |Real.log τ| ≤ |Real.log τ|^2 := by nlinarith
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left q ht.le) hN.le).trans h
  have l₁ : e ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have l₂ : e ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have l₃ : e ≤ ε/16 := min_le_right _ _
  have S₁ : N*(τ*|Real.log τ|) ≤ ε₁*ρ := hS.trans (mul_le_mul_of_nonneg_right l₁ ρ0.le)
  have S₂ : N*(τ*|Real.log τ|) ≤ ρ := hS.trans (mul_le_of_le_one_left ρ0.le l₂)
  have S0 : 0 ≤ N*(τ*|Real.log τ|) := by positivity
  have eq {f : ℂ → ℝ} {x : Plane} (h : D.collar ρ d x = f (toComplex x)) :
      articlePregluingVerticalGraphPoint (D.collar ρ d) x =
        articlePregluingVerticalGraphPoint (fun x => f (toComplex x)) x := by
    rw [graph_point_eq,graph_point_eq,h]
  rw [halfCollar_ring ρ0]
  refine ⟨fun x hx => ?_,fun x hx y hy hxy => ?_⟩
  · rcases le_total ‖toComplex x‖ (3*ρ) with h | h
    · rw [eq (e₁ x hx h)]; exact ring_graph_small ρ0 (ρe.trans l₃) S₂ r₁ hx
    · rw [eq (e₂ x hx (by linarith))]; exact ring_graph_small ρ0 (ρe.trans l₃) S₂ r₂ hx
  have dc : ‖toComplex x-toComplex y‖ ≤ ρ/4 := by
    rw [← map_sub]; exact (toComplex_norm _).trans (by linarith)
  have n₁ := norm_sub_norm_le (toComplex x) (toComplex y)
  have n₂ := norm_sub_norm_le (toComplex y) (toComplex x)
  rw [norm_sub_rev] at n₂
  change ‖sphereChart (articlePregluingVerticalGraphPoint (D.collar ρ d) x)-
    sphereChart (articlePregluingVerticalGraphPoint (D.collar ρ d) y)‖ ≤ _
  rcases le_or_gt (5/2*ρ) ‖toComplex x‖ with far | close
  · rw [eq (e₂ x hx (by linarith)),eq (e₂ y hy (by linarith))]
    exact (pair true ρ0 (ρe.trans l₁) S0 S₁ r₂ x y hx hy hxy).2.1
  · rw [eq (e₁ x hx (by linarith)),eq (e₁ y hy (by linarith))]
    exact (pair true ρ0 (ρe.trans l₁) S0 S₁ r₁ x y hx hy hxy).2.1

/-- **The two sides of a collar have distance at least `c a`.** -/
theorem half_sides_apart {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ) {A r C₁ β : ℝ}
    (hr : 0 < r) (hC₁ : 0 < C₁) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (a c : ℝ) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ) (O : ℝ → Plane → ℝ),
      halfTubeData A r τ a c β B v → halfOuterSize C₁ τ B v O →
      let Y := collarGraph (halfBridgeOf χ a c B v O) (Real.sqrt τ)
      ∀ x ∈ halfCollar (Real.sqrt τ), ∀ y ∈ halfCollar (Real.sqrt τ), c₀*a ≤ ‖Y 1 x-Y (-1) y‖ := by
  obtain ⟨ε,hε,near⟩ := chart_near sphereChart_first_order.1 sphereChart_first_order.2
  obtain ⟨C,hC,lip⟩ := half_collar_lipschitz hc he hs hn hm (A := A) hr hC₁ hβ hβ1 hε
  let K := max A 1
  have K0 : 0 < K := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0)
      |>.tendsto
  refine ⟨min (1/16) (1/(2*(1+2*C))),by positivity,?_⟩
  filter_upwards [lip,half_collar_gap hc he hs hn hm (A := A) hr hC₁ hβ hβ1,self_mem_nhdsWithin,
    hrt.eventually_le_const (show 0 < 1/K by positivity)] with τ lip gap ht ρK a c B v O data outer
  have ht : 0 < τ := ht
  obtain ⟨b₁,_⟩ := lip a c B v O data outer 1 abs_one
  obtain ⟨b₂,l₂⟩ := lip a c B v O data outer (-1) (by norm_num)
  have g := gap a c B v O data outer
  obtain ⟨-,ha,-,h2,-⟩ := data
  generalize halfBridgeOf χ a c B v O = D at b₁ b₂ l₂ g ⊢
  intro Y x hx y hy
  have ρ0 : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  have aρ : a ≤ Real.sqrt τ := by
    have h₁ : a ≤ K*τ := h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ht.le)
    rw [le_div_iff₀ K0] at ρK
    have h₂ := mul_le_mul_of_nonneg_left ρK ρ0.le
    have h₃ := Real.mul_self_sqrt ht.le
    nlinarith
  -- the horizontal distance
  have d₁ : 1/2*‖x-y‖ ≤ ‖Y 1 x-Y (-1) y‖ := by
    have h := (near _ (b₁ x hx) _ (b₂ y hy)).1
    have h' : ‖x-y‖ ≤ ‖articlePregluingVerticalGraphPoint (D.collar (Real.sqrt τ) 1) x-
        articlePregluingVerticalGraphPoint (D.collar (Real.sqrt τ) (-1)) y‖ := by
      have c₀ := PiLp.norm_apply_le (articlePregluingVerticalGraphPoint (D.collar (Real.sqrt τ) 1) x-
        articlePregluingVerticalGraphPoint (D.collar (Real.sqrt τ) (-1)) y) 0
      have c₁ := PiLp.norm_apply_le (articlePregluingVerticalGraphPoint (D.collar (Real.sqrt τ) 1) x-
        articlePregluingVerticalGraphPoint (D.collar (Real.sqrt τ) (-1)) y) 1
      refine max_le (le_trans (le_of_eq ?_) c₀) (le_trans (le_of_eq ?_) c₁) <;>
        simp [articlePregluingVerticalGraphPoint]
    change _ ≤ ‖Y 1 x-Y (-1) y‖ at h
    linarith
  rcases le_or_gt ‖x-y‖ (Real.sqrt τ/8) with close | far
  · have d₂ : 1/2*a ≤ ‖Y 1 x-Y (-1) x‖ := by
      have h := (near _ (b₁ x hx) _ (b₂ x hx)).1
      have h' : a ≤ ‖articlePregluingVerticalGraphPoint (D.collar (Real.sqrt τ) 1) x-
          articlePregluingVerticalGraphPoint (D.collar (Real.sqrt τ) (-1)) x‖ := by
        have c₂ := PiLp.norm_apply_le (articlePregluingVerticalGraphPoint (D.collar (Real.sqrt τ) 1) x-
          articlePregluingVerticalGraphPoint (D.collar (Real.sqrt τ) (-1)) x) 2
        refine le_trans ?_ c₂
        have e : (articlePregluingVerticalGraphPoint (D.collar (Real.sqrt τ) 1) x-
            articlePregluingVerticalGraphPoint (D.collar (Real.sqrt τ) (-1)) x).ofLp 2 =
              D.collar (Real.sqrt τ) 1 x-D.collar (Real.sqrt τ) (-1) x := by
          simp [articlePregluingVerticalGraphPoint]
        rw [e]
        exact (by linarith [g x hx] : a ≤ D.collar (Real.sqrt τ) 1 x-D.collar (Real.sqrt τ) (-1) x).trans
          (le_abs_self _)
      change _ ≤ ‖Y 1 x-Y (-1) x‖ at h
      linarith
    have d₃ : ‖Y (-1) x-Y (-1) y‖ ≤ C*‖x-y‖ := l₂ x hx y hy close
    have d₄ := norm_sub_le_norm_sub_add_norm_sub (Y 1 x) (Y (-1) y) (Y (-1) x)
    rw [norm_sub_rev (Y (-1) y)] at d₄
    have d₅ := mul_le_mul_of_nonneg_left d₁ hC.le
    have d₆ : 1/2*a ≤ (1+2*C)*‖Y 1 x-Y (-1) y‖ := by linarith
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) ha.le).trans ?_
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith
  · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) ha.le).trans ?_
    linarith

end SteklovLean.Realization.Embedding
