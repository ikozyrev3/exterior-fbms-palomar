module

public import SteklovLean.Realization.Embedding.RingTube
public import SteklovLean.Realization.Finite.InitialFullInner

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The interpolated collars of the actual bridges on `√τ ≤ |x| ≤ 3√τ`. The estimate of the initial error bounds the mean curvature of this graph; the tube needs the height itself in the scaled `C^{4,α}` norm. Its size is
`O(τ |log τ|)`, so the second derivative is `O(|log τ|)`. -/
noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Embedding
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale
open SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.BridgeCurvature
open SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.BridgeTail (forcedTail lg blend_size forced_tail_ring)
private abbrev Plane := ℝ × ℝ

/-- The tail of a forced bridge, the plateau graph and their blend have scaled size `O(τ |log τ|)`
on the matching ring, for both kinds of bridges. -/
theorem inner_blend_size {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ) {α N r₀ : ℝ}
    (half : Bool) (n1 : 1 ≤ N) (hr₀ : 0 < r₀) (ha : 0 < α) (ha1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (a b c k t η : ℝ) (B : ℝ × ℝ → ℝ) (v : ℂ → ℝ),
      0 < a → τ ≤ N*a → a ≤ N*τ → |b|+|c| ≤ N*a → BridgeTail.MiddleGraph half α N r₀ k t η B →
      let ρ := Real.sqrt τ
      let Q := fun x : ℂ => v x-(articleCatenoidLogTail a ‖x‖+sphericalTail half a x+(b*x.re+c*x.im))
      MemScaledHolder (matchingRing half ρ) 4 α ρ Q →
      scaledHolderNorm (matchingRing half ρ) 4 α ρ Q ≤ N*(a*|Real.log τ|^2*τ) →
      ∀ sign : ℝ, |sign| = 1 →
      let G := fun x : ℂ => pull B x+sign*v x
      ∃ F : ℂ → ℝ, (∀ x ∈ matchingRing half ρ, ∃ σ : ℝ, 1 < sign*σ ∧
          forcedRadius half χ a k b c x.arg σ = ‖x‖ ∧
          (∀ u, 0 ≤ sign*u → forcedRadius half χ a k b c x.arg u = ‖x‖ → u = σ) ∧
          let X := rawPoint half a k (fun u v => B (u,v)) σ x.arg+forceVector χ a b c σ x.arg
          X 0 = x.re ∧ X 1 = x.im ∧ X 2 = F x) ∧
        (MemScaledHolder (matchingRing half ρ) 4 α ρ G ∧
          scaledHolderNorm (matchingRing half ρ) 4 α ρ G ≤ C*(τ*|Real.log τ|)) ∧
        MemScaledHolder (matchingRing half ρ) 4 α ρ (physicalPregluingBlend (1*ρ) (2*ρ) F G) ∧
        scaledHolderNorm (matchingRing half ρ) 4 α ρ (physicalPregluingBlend (1*ρ) (2*ρ) F G) ≤
          C*(τ*|Real.log τ|) := by
  have N0 : 0 < N := by linarith
  obtain ⟨ε₁,C₁,hε₁,hC₁,tail⟩ := forced_tail_ring hc he hs hn hm (α := α) (M := 8*N) (U := N)
    (by positivity) n1 half ha ha1
  obtain ⟨C₂,hC₂,size⟩ := forcedTail_size half (M := 8*N) (U := N) ha ha1 (by positivity) N0.le
  obtain ⟨L,hL,logt⟩ := log_tail_bound ha ha1 half
  obtain ⟨P,hP,bs⟩ := blend_size half ha ha1 1 2
  let Z := 2+Real.log N
  have hZ : 2 ≤ Z := by unfold Z; linarith [Real.log_nonneg n1]
  let D := C₁+N*N+L*N^3
  have hD : 0 < D := by positivity
  refine ⟨P*D+C₂*(1+N*Z),by positivity,?_⟩
  have hlim : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0)
      |>.tendsto
  have small (e : ℝ) (h : 0 < e) : ∀ᶠ t : ℝ in 𝓝[>] 0, Real.sqrt t < e :=
    hlim.eventually (gt_mem_nhds h)
  have hlog : Tendsto (fun t => (Real.log t*Real.sqrt t)^2) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t => Real.log t*Real.sqrt t) (𝓝[>] 0) (𝓝 0) := by
      simp_rw [Real.sqrt_eq_rpow]
      exact tendsto_log_mul_rpow_nhdsGT_zero (by norm_num)
    simpa using this.pow 2
  filter_upwards [self_mem_nhdsWithin,small (r₀/16) (by positivity),
    small (1/16) (by norm_num),small (1/(8*N)) (by positivity),
    (eventually_lt_nhds hε₁).filter_mono nhdsWithin_le_nhds,
    Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-1),
    hlog.eventually (gt_mem_nhds one_pos)]
    with τ ht h₂ h₆ h₇ h₈ h₉ h₁₀
  intro a b c k t η B' v hp hτa aN hc' mid ρ Q mQ nQ sign hsg G
  change 0 < τ at ht
  have hρ : 0 < ρ := Real.sqrt_pos.mpr ht
  have ρ2 : ρ*ρ = τ := Real.mul_self_sqrt ht.le
  change ρ < r₀/16 at h₂; change ρ < 1/16 at h₆; change ρ < _ at h₇
  let l := |Real.log τ|
  have el : l = -Real.log τ := abs_of_nonpos (by linarith)
  have hl : 1 ≤ l := by rw [el]; linarith
  have hk : |k| ≤ N := (mid.coeff hr₀).1
  have aq : a/ρ ≤ 1/8 := by
    have h := (lt_div_iff₀ (by positivity)).mp h₇
    rw [div_le_iff₀ hρ]
    rw [← ρ2] at aN
    nlinarith
  have ball₀ := mid.ball_norm (R := 16*ρ) (by positivity) (by linarith) (by linarith)
  have sB : ContDiffOn ℝ ∞ B' (Metric.ball 0 (16*ρ)) :=
    mid.smooth.mono (Metric.ball_subset_ball (by linarith))
  obtain ⟨E,mE,nE,-,tail⟩ := tail τ a k b c sign ht h₈.le hp aN hk hc' hsg B' sB ball₀.1 ball₀.2
  obtain ⟨mT,nT⟩ := size a b c sign ρ B' hp hsg hρ (by linarith) aq hc' mid.value ball₀.1 ball₀.2
  obtain ⟨ml,nl⟩ := logt a ρ hp hρ (by linarith)
  have hu := matching_unique half hρ
  let T := forcedTail half a b c sign B'
  let F := fun x : ℂ => T x+E x
  -- both graphs are close to the explicit tail
  let e := D*(τ*l)
  have sτ : τ*l^2 ≤ 1 := by
    have : (Real.log τ*Real.sqrt τ)^2 = l^2*τ := by rw [mul_pow,Real.sq_sqrt ht.le,sq_abs]
    linarith
  have τ1 : τ ≤ 1 := by nlinarith
  have τl : τ ≤ τ*l := le_mul_of_one_le_right ht.le hl
  have τ0 : 0 < τ*l := by positivity
  have b₁ : C₁*τ^2 ≤ C₁*(τ*l) := mul_le_mul_of_nonneg_left (by nlinarith) hC₁.le
  have b₂ : N*(a*l^2*τ) ≤ N*N*(τ*l) := by
    have : a*(l^2*τ) ≤ N*(τ*l) := by
      calc a*(l^2*τ) ≤ a*1 := mul_le_mul_of_nonneg_left (by linarith) hp.le
        _ ≤ N*τ := by linarith
        _ ≤ N*(τ*l) := mul_le_mul_of_nonneg_left τl N0.le
    calc N*(a*l^2*τ) = N*(a*(l^2*τ)) := by ring
      _ ≤ N*(N*(τ*l)) := mul_le_mul_of_nonneg_left this N0.le
      _ = _ := by ring
  have b₃ : L*a^3/ρ^2 ≤ L*N^3*(τ*l) := by
    rw [div_le_iff₀ (by positivity),show ρ^2 = τ by rw [sq]; exact ρ2]
    have h := pow_le_pow_left₀ hp.le aN 3
    have h' : τ^3 ≤ τ*l*τ := by nlinarith [mul_pos ht ht]
    calc L*a^3 ≤ L*(N*τ)^3 := by gcongr
      _ = L*N^3*τ^3 := by ring
      _ ≤ L*N^3*(τ*l*τ) := mul_le_mul_of_nonneg_left h' (by positivity)
      _ = _ := by ring
  have p₁ : 0 ≤ C₁*(τ*l) := by positivity
  have p₂ : 0 ≤ N*N*(τ*l) := by positivity
  have p₃ : 0 ≤ L*N^3*(τ*l) := by positivity
  have ee : e = C₁*(τ*l)+N*N*(τ*l)+L*N^3*(τ*l) := by unfold e D; ring
  have eF : (fun x => F x-T x) = E := by ext x; simp [F]
  have mF : MemScaledHolder (matchingRing half ρ) 4 α ρ (fun x => F x-T x) := by rw [eF]; exact mE
  have nF : scaledHolderNorm (matchingRing half ρ) 4 α ρ (fun x => F x-T x) ≤ e := by
    rw [eF,ee]
    linarith [nE.trans b₁]
  have eG : (fun x => G x-T x) = fun x => sign*((v x-(articleCatenoidLogTail a ‖x‖+
      sphericalTail half a x+(b*x.re+c*x.im)))+
      (articleCatenoidLogTail a ‖x‖-articleCatenoidTail a ‖x‖)) := by
    ext x; simp only [G,T,forcedTail,pull,articleCatenoidTail]; ring
  have mv := mQ.add ml hu
  have mG : MemScaledHolder (matchingRing half ρ) 4 α ρ (fun x => G x-T x) := by
    rw [eG]; exact mv.const_smul hu sign
  have nG : scaledHolderNorm (matchingRing half ρ) 4 α ρ (fun x => G x-T x) ≤ e := by
    rw [eG]
    refine (scaledHolderNorm_smul _ hu mv sign).le.trans ?_
    rw [Real.norm_eq_abs,hsg,one_mul]
    refine (add_estimate hu mQ ml).trans ((add_le_add nQ nl).trans ?_)
    rw [ee]
    linarith
  obtain ⟨mX,nX⟩ := bs ρ e _ _ hρ mF nF mG nG
  let X := physicalPregluingBlend (1*ρ) (2*ρ) F G
  have eX : X = fun x => T x+physicalPregluingBlend (1*ρ) (2*ρ) (fun x => F x-T x)
      (fun x => G x-T x) x := by
    ext x; simp only [X,physicalPregluingBlend]; ring
  have lam : lg (a/ρ) ≤ Z*l := by
    have h₇ : Real.log (ρ/a) ≤ Real.log (N/ρ) := by
      refine Real.log_le_log (by positivity) ?_
      rw [div_le_div_iff₀ hp hρ,ρ2]; exact hτa
    have h₈ : Real.log (N/ρ) = Real.log N+l/2 := by
      rw [Real.log_div N0.ne' hρ.ne',Real.log_sqrt ht.le,el]; ring
    have := mul_le_mul_of_nonneg_left hl (Real.log_nonneg n1)
    unfold lg
    rw [inv_div]
    simp only [Z]; linarith
  have total {Y : ℂ → ℝ} {q : ℝ} (hq0 : q ≤ P*e) (h₁ : MemScaledHolder (matchingRing half ρ) 4 α ρ Y)
      (h₂ : scaledHolderNorm (matchingRing half ρ) 4 α ρ Y ≤ q) :
      MemScaledHolder (matchingRing half ρ) 4 α ρ (fun x => T x+Y x) ∧
      scaledHolderNorm (matchingRing half ρ) 4 α ρ (fun x => T x+Y x) ≤
        (P*D+C₂*(1+N*Z))*(τ*l) := by
    refine ⟨mT.add h₁ hu,(add_estimate hu mT h₁).trans ((add_le_add nT (h₂.trans hq0)).trans ?_)⟩
    have i₁ : a*lg (a/ρ) ≤ N*Z*(τ*l) := by
      calc a*lg (a/ρ) ≤ a*(Z*l) := mul_le_mul_of_nonneg_left lam hp.le
        _ ≤ N*τ*(Z*l) := mul_le_mul_of_nonneg_right aN (by positivity)
        _ = _ := by ring
    have i₂ := mul_le_mul_of_nonneg_left (add_le_add (show ρ^2 ≤ τ*l by rw [sq,ρ2]; exact τl) i₁)
      hC₂.le
    change C₂*(ρ^2+a*lg (a/ρ))+P*(D*(τ*l)) ≤ (P*D+C₂*(1+N*Z))*(τ*l)
    linarith
  have e0 : 0 ≤ e := by unfold e; positivity
  have eG' : G = fun x => T x+(G x-T x) := by ext x; ring
  refine ⟨F,tail,?_,?_⟩
  · rw [eG']; exact total (le_mul_of_one_le_left e0 hP) mG nG
  · change MemScaledHolder (matchingRing half ρ) 4 α ρ X ∧ _
    change _ ∧ scaledHolderNorm (matchingRing half ρ) 4 α ρ X ≤ _
    rw [eX]; exact total le_rfl mX nX

/-- **Size of the collar of a half bridge.** The quantifiers are those of `half_interpolant`; the
closed ring and its straight edge are included. -/
theorem half_interpolant_size {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ) {α K r₀ : ℝ}
    (hK : 1 ≤ K) (hr₀ : 0 < r₀) (ha : 0 < α) (ha1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (a c k t η : ℝ) (B : ℝ → ℝ → ℝ) (B' : ℝ × ℝ → ℝ)
      (v : ℂ → ℝ), 0 < a → τ ≤ K*a → a ≤ K*τ → |c| ≤ K*a →
      EqOn (uncurry B) B' (closedBall 0 (4*Real.sqrt τ)) →
      BridgeTail.MiddleGraph true α K r₀ k t η B' → halfGapEstimate K τ a c α v →
      ∀ sign : ℝ, |sign| = 1 → ∀ outer : ℝ → ℝ × ℝ → ℝ,
      let ρ := Real.sqrt τ
      ∃ g : ℂ → ℝ, MemScaledHolder (matchingRing true ρ) 4 α ρ g ∧
        scaledHolderNorm (matchingRing true ρ) 4 α ρ g ≤ C*(τ*|Real.log τ|) ∧
        ∀ x ∈ matchingRing true ρ, ‖x‖ ≤ 3*ρ →
          interpolant χ a (articleBridgeMiddleGraphTraceFreeCoefficient B) c ρ B (gapPlane v) outer
            sign (x.re,x.im) = g x := by
  let N := 28*K
  have n1 : 1 ≤ N := by unfold N; linarith
  have n4 : K ≤ N := by unfold N; linarith
  have N0 : 0 < N := by linarith
  have K0 : 0 < K := by linarith
  obtain ⟨C,hC,inner⟩ := inner_blend_size hc he hs hn hm true n1 hr₀ ha ha1
  refine ⟨C,hC,?_⟩
  have hlim : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0)
      |>.tendsto
  have small (e : ℝ) (h : 0 < e) : ∀ᶠ t : ℝ in 𝓝[>] 0, Real.sqrt t < e :=
    hlim.eventually (gt_mem_nhds h)
  filter_upwards [inner,self_mem_nhdsWithin,
    small (1/(N*(56+3*N))) (by positivity),small (1/(N*(Real.cosh 1+1))) (by positivity),
    small (1/(24*N^2)) (by positivity),small 1 one_pos] with τ inner ht h₃ h₄ h₅ h₆
  intro a c k t η B B' v hp hτa haτ hβ eB mid hgap sign hsg outer ρ
  change 0 < τ at ht
  have hρ : 0 < ρ := Real.sqrt_pos.mpr ht
  have ρ2 : ρ*ρ = τ := Real.mul_self_sqrt ht.le
  change ρ < _ at h₃; change ρ < _ at h₄; change ρ < _ at h₅; change ρ < 1 at h₆
  have ek := traceFree_eq (by positivity) eB mid
  have hk : |k| ≤ N := (mid.coeff hr₀).1.trans n4
  obtain ⟨mQ,nQ⟩ := BridgeTail.half_gap_ring ht K0.le hp ha ha1 hgap
  have hc' : |(0:ℝ)|+|c| ≤ N*a := by
    rw [abs_zero,zero_add]; exact hβ.trans (mul_le_mul_of_nonneg_right n4 hp.le)
  have aN : a ≤ N*τ := haτ.trans (mul_le_mul_of_nonneg_right n4 ht.le)
  have aρ : a ≤ N*ρ := aN.trans (mul_le_mul_of_nonneg_left (by nlinarith) N0.le)
  obtain ⟨F,tail,_,mX,nX⟩ := inner a 0 c k t η B' v hp
    (hτa.trans (mul_le_mul_of_nonneg_right n4 hp.le)) aN hc' (middleGraph_mono n4 mid) mQ nQ sign hsg
  let G := fun x : ℂ => pull B' x+sign*v x
  refine ⟨_,mX,nX,?_⟩
  intro x hx hx3
  -- the graph of the construction
  have ak : a*(14+3*|k|/4) ≤ 1/4 := by
    have h := (lt_div_iff₀ (by positivity)).mp h₃
    have : a*(14+3*|k|/4) ≤ N*ρ*(14+3*N/4) := by gcongr
    nlinarith
  have ac : |c| ≤ 1/24 := by
    have h := (lt_div_iff₀ (by positivity)).mp h₅
    rw [abs_zero,zero_add] at hc'
    have : N*a ≤ N*(N*ρ) := mul_le_mul_of_nonneg_left aρ N0.le
    nlinarith
  have ar : a*(Real.cosh 1+1) ≤ ρ := by
    have h := (lt_div_iff₀ (by positivity)).mp h₄
    calc a*(Real.cosh 1+1) ≤ N*τ*(Real.cosh 1+1) := by gcongr
      _ = ρ*(ρ*(N*(Real.cosh 1+1))) := by rw [← ρ2]; ring
      _ ≤ ρ := mul_le_of_le_one_right hρ.le h.le
  have hx' := hx
  have hx0 : x ≠ 0 := norm_pos_iff.mp (hρ.trans_le hx.1.1)
  have hφ : |x.arg| ≤ Real.pi/2 := Complex.abs_arg_le_pi_div_two_iff.mpr hx.2
  have eray : ((x.re,x.im) : Plane) = ray x.arg ‖x‖ := by
    unfold ray
    rw [Complex.norm_mul_cos_arg,Complex.norm_mul_sin_arg]
  have esq : articlePregluingRadiusSq (x.re,x.im) = ‖x‖^2 := by rw [eray]; exact ray_square _ _
  -- the actual tail is the tail of the smooth middle graph
  have etail : tailHeight χ a k c sign B (x.re,x.im) = F x := by
    obtain ⟨σ,s₁,s₂,s₃,_,_,s₄⟩ := tail x hx'
    obtain ⟨u₁,u₂,_⟩ := tailParam_spec hc he hs hn hm hp ak ac (ar.trans hx.1.1) hsg hφ
    have eσ : tailParam χ a k c sign ‖x‖ x.arg = σ := s₃ _ (by linarith) u₂
    have ang : articlePregluingHalfAngle (x.re,x.im) = x.arg := by
      rw [eray]; exact ray_half_angle (hρ.trans_le hx.1.1) hφ
    have dev := (abs_le.mp (forced_deviation hc he hs hn hm hp ak ac σ hφ)).1
    have s₂' : forcedFactor χ a k c σ x.arg = ‖x‖ := s₂
    rw [s₂'] at dev
    have co : 0 < a*Real.cosh σ := mul_pos hp (Real.cosh_pos _)
    have aρ' : a ≤ ρ := (le_mul_of_one_le_right hp.le (by linarith [Real.cosh_pos 1])).trans ar
    have mem : ((a*Real.cosh σ*Real.cos x.arg,a*Real.cosh σ*Real.sin x.arg) : Plane) ∈
        closedBall (0:Plane) (4*ρ) := by
      rw [mem_closedBall_zero_iff,Prod.norm_def]
      refine max_le ?_ ?_ <;> rw [Real.norm_eq_abs,abs_mul,abs_of_pos co]
      · exact (mul_le_of_le_one_right co.le (Real.abs_cos_le_one _)).trans (by linarith)
      · exact (mul_le_of_le_one_right co.le (Real.abs_sin_le_one _)).trans (by linarith)
    have eb := eB mem
    change B _ _ = _ at eb
    unfold tailHeight
    simp only [ang,esq,Real.sqrt_sq (norm_nonneg x),eσ]
    refine Eq.trans ?_ s₄
    change (articleHalfBridgeRaw a k B σ x.arg+forceVector χ a 0 c σ x.arg) 2 =
      (articleHalfBridgeRaw a k (fun u v => B' (u,v)) σ x.arg+forceVector χ a 0 c σ x.arg) 2
    rw [PiLp.add_apply,PiLp.add_apply,articleHalfBridgeRaw_coord2,articleHalfBridgeRaw_coord2,eb]
  have eplate : articlePregluingPlateauGraph sign (uncurry B) (gapPlane v) (x.re,x.im) = G x := by
    have : ((x.re,x.im) : Plane) ∈ closedBall (0:Plane) (4*ρ) := by
      rw [mem_closedBall_zero_iff]; exact (sup_le x).trans hx.1.2
    unfold articlePregluingPlateauGraph
    rw [eB this]
    rfl
  have three : interpolant χ a k c ρ B (gapPlane v) outer sign (x.re,x.im) =
      articlePregluingGraphBlend ρ (2*ρ) (tailHeight χ a k c sign B)
        (articlePregluingPlateauGraph sign (uncurry B) (gapPlane v)) (x.re,x.im) := by
    have h : articlePregluingOuterInterpolation ρ
        (articlePregluingPlateauGraph sign (uncurry B) (gapPlane v)) (outer sign) (x.re,x.im) =
        articlePregluingPlateauGraph sign (uncurry B) (gapPlane v) (x.re,x.im) := by
      refine articlePregluingGraphBlend_eq_inner (by positivity) (by linarith) _ _ _ ?_
      rw [esq]
      exact pow_le_pow_left₀ (norm_nonneg _) hx3 2
    unfold interpolant articlePregluingThreeStageInterpolation
    simp only [articlePregluingGraphBlend] at h ⊢
    rw [h]
  rw [ek,three]
  change _ = physicalPregluingBlend (1*ρ) (2*ρ) F G x
  rw [one_mul,physicalPregluingBlend_eq]
  simp only [articlePregluingGraphBlend]
  rw [etail,eplate]

/-- **Size of the collar of a full bridge.** The middle graph is centred, as in
`doubling_full_data`, which provides `B'` for the actual doubling. -/
theorem full_interpolant_size {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ) {α K r₀ : ℝ}
    (hK : 1 ≤ K) (hr₀ : 0 < r₀) (ha : 0 < α) (ha1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (a b c k t η : ℝ) (B B' v : ℝ × ℝ → ℝ), 0 < a → τ ≤ K*a → a ≤ K*τ → |b|+|c| ≤ K*a →
      EqOn B B' (closedBall 0 (4*Real.sqrt τ)) →
      BridgeTail.MiddleGraph false α K r₀ k t η B' → fullGapEstimate K τ a b c α v →
      ∀ sign : ℝ, |sign| = 1 → ∀ outer : ℝ → ℝ × ℝ → ℝ,
      let ρ := Real.sqrt τ
      ∃ g : ℂ → ℝ, MemScaledHolder (matchingRing false ρ) 4 α ρ g ∧
        scaledHolderNorm (matchingRing false ρ) 4 α ρ g ≤ C*(τ*|Real.log τ|) ∧
        ∀ x ∈ matchingRing false ρ, ‖x‖ ≤ 3*ρ →
          fullInterpolant χ a (articleBridgeMiddleGraphTraceFreeCoefficient (curry B)) b c ρ (curry B)
            v outer sign (x.re,x.im) = g x := by
  let N := 196*K
  have n1 : 1 ≤ N := by unfold N; linarith
  have n4 : K ≤ N := by unfold N; linarith
  have N0 : 0 < N := by linarith
  have K0 : 0 < K := by linarith
  obtain ⟨C,hC,inner⟩ := inner_blend_size hc he hs hn hm false n1 hr₀ ha ha1
  refine ⟨C,hC,?_⟩
  have hlim : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0)
      |>.tendsto
  have small (e : ℝ) (h : 0 < e) : ∀ᶠ t : ℝ in 𝓝[>] 0, Real.sqrt t < e :=
    hlim.eventually (gt_mem_nhds h)
  filter_upwards [inner,self_mem_nhdsWithin,
    small (1/(N*(56+3*N))) (by positivity),small (1/(N*(Real.cosh 1+1))) (by positivity),
    small (1/(24*N^2)) (by positivity),small 1 one_pos] with τ inner ht h₃ h₄ h₅ h₆
  intro a b c k t η B B' v hp hτa haτ hβ eB mid hgap sign hsg outer ρ
  change 0 < τ at ht
  have hρ : 0 < ρ := Real.sqrt_pos.mpr ht
  have ρ2 : ρ*ρ = τ := Real.mul_self_sqrt ht.le
  change ρ < _ at h₃; change ρ < _ at h₄; change ρ < _ at h₅; change ρ < 1 at h₆
  have ek := traceFree_eq (B := curry B) (by positivity) eB mid
  have hk : |k| ≤ N := (mid.coeff hr₀).1.trans n4
  obtain ⟨mQ,nQ⟩ := BridgeTail.full_gap_ring ht K0.le hp ha ha1 hgap
  have hc' : |b|+|c| ≤ N*a := hβ.trans (mul_le_mul_of_nonneg_right n4 hp.le)
  have aN : a ≤ N*τ := haτ.trans (mul_le_mul_of_nonneg_right n4 ht.le)
  have aρ : a ≤ N*ρ := aN.trans (mul_le_mul_of_nonneg_left (by nlinarith) N0.le)
  obtain ⟨F,tail,_,mX,nX⟩ := inner a b c k t η B' (pull v) hp
    (hτa.trans (mul_le_mul_of_nonneg_right n4 hp.le)) aN hc' (middleGraph_mono n4 mid) mQ nQ sign hsg
  let G := fun x : ℂ => pull B' x+sign*(pull v) x
  refine ⟨_,mX,nX,?_⟩
  intro x hx hx3
  have hx' : x ∈ matchingRing false ρ := hx
  have hx0 : x ≠ 0 := norm_pos_iff.mp (hρ.trans_le hx.1)
  have esq : articlePregluingRadiusSq (x.re,x.im) = ‖x‖^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [articlePregluingRadiusSq,sq]
  -- numerical conditions
  have ak : a*(14+3*|k|/4) ≤ 1/4 := by
    have h := (lt_div_iff₀ (by positivity)).mp h₃
    have : a*(14+3*|k|/4) ≤ N*ρ*(14+3*N/4) := by gcongr
    nlinarith
  have ac : |b|+|c| ≤ 1/24 := by
    have h := (lt_div_iff₀ (by positivity)).mp h₅
    have : N*a ≤ N*(N*ρ) := mul_le_mul_of_nonneg_left aρ N0.le
    nlinarith
  have ar : a*(Real.cosh 1+1) ≤ ρ := by
    have h := (lt_div_iff₀ (by positivity)).mp h₄
    calc a*(Real.cosh 1+1) ≤ N*τ*(Real.cosh 1+1) := by gcongr
      _ = ρ*(ρ*(N*(Real.cosh 1+1))) := by rw [← ρ2]; ring
      _ ≤ ρ := mul_le_of_le_one_right hρ.le h.le
  -- the actual tail is the tail of the smooth middle graph
  have etail : fullTailHeight χ a k b c sign (curry B) (x.re,x.im) = F x := by
    obtain ⟨σ,s₁,s₂,s₃,_,_,s₄⟩ := tail x hx'
    obtain ⟨u₁,u₂,_⟩ := fullCut_spec hc he hs hn hm hp ak ac (ar.trans hx.1) hsg (x.arg : Real.Angle)
    rw [fullRadius_coe] at u₂
    have eσ : fullCut χ a k b c sign ‖x‖ (x.arg : Real.Angle) = σ := s₃ _ (by linarith) u₂
    have dev := (abs_le.mp (full_radius_error hc he hs hn hm hp ak ac σ (x.arg : Real.Angle))).1
    rw [fullRadius_coe,s₂] at dev
    have co : 0 < a*Real.cosh σ := mul_pos hp (Real.cosh_pos _)
    have aρ' : a ≤ ρ := (le_mul_of_one_le_right hp.le (by linarith [Real.cosh_pos 1])).trans ar
    have mem : ((a*Real.cosh σ*Real.cos x.arg,a*Real.cosh σ*Real.sin x.arg) : Plane) ∈
        closedBall (0:Plane) (4*ρ) := by
      rw [mem_closedBall_zero_iff,Prod.norm_def]
      refine max_le ?_ ?_ <;> rw [Real.norm_eq_abs,abs_mul,abs_of_pos co]
      · exact (mul_le_of_le_one_right co.le (Real.abs_cos_le_one _)).trans (by linarith)
      · exact (mul_le_of_le_one_right co.le (Real.abs_sin_le_one _)).trans (by linarith)
    unfold fullTailHeight
    have ang : fullAngle (x.re,x.im) = (x.arg : Real.Angle) := rfl
    rw [ang,esq,Real.sqrt_sq (norm_nonneg x),eσ,fullPoint_raw,
      rawPoint_congr (B := curry B) (C := fun u v => B' (u,v)) (eB mem)]
    exact s₄
  have eplate : articlePregluingPlateauGraph sign (uncurry (curry B)) v (x.re,x.im) = G x := by
    have : ((x.re,x.im) : Plane) ∈ closedBall (0:Plane) (4*ρ) := by
      rw [mem_closedBall_zero_iff]; exact (sup_le x).trans hx.2
    unfold articlePregluingPlateauGraph
    rw [uncurry_curry,eB this]
    rfl
  have three : fullInterpolant χ a k b c ρ (curry B) v outer sign (x.re,x.im) =
      articlePregluingGraphBlend ρ (2*ρ) (fullTailHeight χ a k b c sign (curry B))
        (articlePregluingPlateauGraph sign (uncurry (curry B)) v) (x.re,x.im) := by
    have h : articlePregluingOuterInterpolation ρ
        (articlePregluingPlateauGraph sign (uncurry (curry B)) v) (outer sign) (x.re,x.im) =
        articlePregluingPlateauGraph sign (uncurry (curry B)) v (x.re,x.im) := by
      refine articlePregluingGraphBlend_eq_inner (by positivity) (by linarith) _ _ _ ?_
      rw [esq]
      exact pow_le_pow_left₀ (norm_nonneg _) hx3 2
    unfold fullInterpolant articlePregluingThreeStageInterpolation
    simp only [articlePregluingGraphBlend] at h ⊢
    rw [h]
  rw [ek,three]
  change _ = physicalPregluingBlend (1*ρ) (2*ρ) F G x
  rw [one_mul,physicalPregluingBlend_eq]
  simp only [articlePregluingGraphBlend]
  rw [etail,eplate]

end SteklovLean.Realization.Embedding
