module

public import SteklovLean.Realization.Finite.GapOnRing
public import SteklovLean.Realization.Finite.InitialHalfData
public import SteklovLean.Realization.Finite.InnerMatching

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The inner matching annulus at the half centres of the doubling

The interpolation used in the actual half bridges (`interpolant`) has normalized curvature
`O(τ² |log τ|²)` on the part `√τ ≤ |x| ≤ 3√τ` of the matching ring.
-/

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.InitialError
open BridgeScale ScaledHolder BridgeCurvature
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
private abbrev Plane := ℝ × ℝ

theorem middleGraph_mono {half : Bool} {α K K' r₀ k t η : ℝ} {B : Plane → ℝ} (h : K ≤ K')
    (m : BridgeTail.MiddleGraph half α K r₀ k t η B) : BridgeTail.MiddleGraph half α K' r₀ k t η B :=
  ⟨m.smooth,m.mem,m.norm.trans h,m.value,m.slope,m.hessian,m.center,m.defect⟩

/-- The trace-free coefficient used in the construction is the one of the Hessian at the centre. -/
theorem traceFree_eq {half : Bool} {α K r₀ k t η ρ : ℝ} {B : ℝ → ℝ → ℝ} {B' : Plane → ℝ} (hρ : 0 < ρ)
    (e : EqOn (uncurry B) B' (closedBall 0 ρ)) (m : BridgeTail.MiddleGraph half α K r₀ k t η B') :
    articleBridgeMiddleGraphTraceFreeCoefficient B = k := by
  have ev : uncurry B =ᶠ[𝓝 0] B' := e.eventuallyEq_of_mem (closedBall_mem_nhds _ hρ)
  have h : articleBridgeMiddleGraphHessian B = middleHessian k t := by
    rw [← m.hessian]
    exact ev.fderiv.fderiv_eq
  unfold articleBridgeMiddleGraphTraceFreeCoefficient
  rw [h]
  simp [middleHessian]

theorem halfGapEstimate_mono {K K' t a c α : ℝ} {v : ℂ → ℝ} (h : K ≤ K') (hp : 0 < a)
    (m : halfGapEstimate K t a c α v) : halfGapEstimate K' t a c α v := fun r hr =>
  ⟨(m r hr).1,(m r hr).2.trans (by gcongr)⟩

/-- **The interpolation of a half bridge.** For every middle graph and every half gap with the known
expansion, the three-stage interpolation has normalized curvature `O(τ² |log τ|² + η τ)` on the part
`√τ ≤ |x| ≤ 3√τ` of the matching ring. -/
theorem half_interpolant {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ) {α K r₀ : ℝ}
    (hK : 1 ≤ K) (hr₀ : 0 < r₀) (ha : 0 < α) (ha1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (a c k t η : ℝ) (B : ℝ → ℝ → ℝ) (B' : Plane → ℝ)
      (v : ℂ → ℝ), 0 < a → τ ≤ K*a → a ≤ K*τ → |c| ≤ K*a →
      EqOn (uncurry B) B' (closedBall 0 (4*Real.sqrt τ)) →
      BridgeTail.MiddleGraph true α K r₀ k t η B' →
      ContDiffOn ℝ ∞ v (BridgeTail.ringP true (Real.sqrt τ)) → halfGapEstimate K τ a c α v →
      ∀ sign : ℝ, |sign| = 1 → ∀ outer : ℝ → Plane → ℝ,
      let ρ := Real.sqrt τ
      ∃ g : ℂ → ℝ, BridgeTail.ringJet true ρ g ∧
        BridgeTail.RingBound true α ρ (C*(τ^2*|Real.log τ|^2+η*τ))
          (fun x => ρ^2*BridgeTail.graphCurv true g x) ∧
        ∀ x ∈ BridgeTail.ringP true ρ, ‖x‖ ≤ 3*ρ →
          interpolant χ a (articleBridgeMiddleGraphTraceFreeCoefficient B) c ρ B (gapPlane v) outer sign
            (x.re,x.im) = g x := by
  let N := 28*K
  have n1 : 1 ≤ N := by unfold N; linarith
  have n4 : K ≤ N := by unfold N; linarith
  obtain ⟨C,hC,inner⟩ := BridgeTail.inner_matching hc he hs hn hm n1 hr₀ true ha ha1 1 2
  refine ⟨C,hC,?_⟩
  have hlim : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0)
      |>.tendsto
  have small (e : ℝ) (h : 0 < e) : ∀ᶠ t : ℝ in 𝓝[>] 0, Real.sqrt t < e :=
    hlim.eventually (gt_mem_nhds h)
  have N0 : 0 < N := by linarith
  filter_upwards [inner,self_mem_nhdsWithin,small (r₀/8) (by positivity),
    small (1/(N*(56+3*N))) (by positivity),small (1/(N*(Real.cosh 1+1))) (by positivity),
    small (1/(24*N^2)) (by positivity),small 1 one_pos]
    with τ inner ht h₂ h₃ h₄ h₅ h₆
  intro a c k t η B B' v hp hτa haτ hβ eB mid sv hgap sign hsg outer ρ
  change 0 < τ at ht
  have hρ : 0 < ρ := Real.sqrt_pos.mpr ht
  have ρ2 : ρ*ρ = τ := Real.mul_self_sqrt ht.le
  change ρ < r₀/8 at h₂; change ρ < _ at h₃; change ρ < _ at h₄
  change ρ < _ at h₅; change ρ < 1 at h₆
  have ek := traceFree_eq (by positivity) eB mid
  have hk : |k| ≤ N := (mid.coeff hr₀).1.trans n4
  obtain ⟨mQ,nQ⟩ := BridgeTail.half_gap_ring ht (by linarith) hp ha ha1 hgap
  have hc' : |(0:ℝ)|+|c| ≤ N*a := by
    rw [abs_zero,zero_add]; exact hβ.trans (mul_le_mul_of_nonneg_right n4 hp.le)
  have aN : a ≤ N*τ := haτ.trans (mul_le_mul_of_nonneg_right n4 ht.le)
  have aρ : a ≤ N*ρ := aN.trans (mul_le_mul_of_nonneg_left (by nlinarith) N0.le)
  obtain ⟨F,tail,_,_,_,bound⟩ := inner a 0 c sign k t η B' v hp
    (hτa.trans (mul_le_mul_of_nonneg_right n4 hp.le)) aN hc' hsg (middleGraph_mono n4 mid) sv mQ nQ
  rw [one_mul] at bound
  let G := fun x : ℂ => pull B' x+sign*v x
  refine ⟨physicalPregluingBlend ρ (2*ρ) F G,bound.2,bound.1,?_⟩
  intro x hx hx3
  have hx' : x ∈ matchingRing true ρ := ⟨⟨hx.1.le,hx.2.1.le⟩,(hx.2.2 rfl).le⟩
  have hx0 : x ≠ 0 := norm_pos_iff.mp (hρ.trans hx.1)
  have hφ : |x.arg| ≤ Real.pi/2 := Complex.abs_arg_le_pi_div_two_iff.mpr (hx.2.2 rfl).le
  have eray : ((x.re,x.im) : Plane) = ray x.arg ‖x‖ := by
    unfold ray
    rw [Complex.norm_mul_cos_arg,Complex.norm_mul_sin_arg]
  have esq : articlePregluingRadiusSq (x.re,x.im) = ‖x‖^2 := by rw [eray]; exact ray_square _ _
  -- numerical conditions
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
  -- the actual tail is the tail of the smooth middle graph
  have etail : tailHeight χ a k c sign B (x.re,x.im) = F x := by
    obtain ⟨σ,s₁,s₂,s₃,_,_,s₄⟩ := tail x hx'
    obtain ⟨u₁,u₂,_⟩ := tailParam_spec hc he hs hn hm hp ak ac (ar.trans hx.1.le) hsg hφ
    have eσ : tailParam χ a k c sign ‖x‖ x.arg = σ := s₃ _ (by linarith) u₂
    have ang : articlePregluingHalfAngle (x.re,x.im) = x.arg := by
      rw [eray]; exact ray_half_angle (hρ.trans hx.1) hφ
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
    rw [← s₄]
    change (articleHalfBridgeRaw a k B σ x.arg+forceVector χ a 0 c σ x.arg) 2 =
      (articleHalfBridgeRaw a k (fun u v => B' (u,v)) σ x.arg+forceVector χ a 0 c σ x.arg) 2
    rw [PiLp.add_apply,PiLp.add_apply,articleHalfBridgeRaw_coord2,articleHalfBridgeRaw_coord2,eb]
  have eplate : articlePregluingPlateauGraph sign (uncurry B) (gapPlane v) (x.re,x.im) = G x := by
    have : ((x.re,x.im) : Plane) ∈ closedBall (0:Plane) (4*ρ) := by
      rw [mem_closedBall_zero_iff]; exact (sup_le x).trans hx.2.1.le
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
  rw [ek,three,physicalPregluingBlend_eq]
  simp only [articlePregluingGraphBlend]
  rw [etail,eplate]

/-- **The inner matching annulus at the half centres of the doubling.** -/
theorem doubling_half_inner {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ) {α K : ℝ}
    (_hK : 0 < K) (ha : 0 < α) (ha1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ d : ℝ, 0 < d → d ≤ 1/2 →
      ∀ {U V : Type} [Fintype U] [Fintype V] (A : FiniteDoublingData (realizationCriticalParameter d) U V),
      (∀ i, Real.artanh (realizationCriticalParameter d)+1 ≤ ((A.fullPole i).1.1 : ℝ)) →
      ∀ (j : V) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ), forcedHalfData A τ d α K j B v →
      ∀ sign : ℝ, |sign| = 1 → ∀ outer : ℝ → Plane → ℝ,
      let a := τ*A.boundaryWeight j
      let c := a*finiteDoublingBoundaryForce d A j/realizationCriticalParameter d
      let ρ := Real.sqrt τ
      ∃ g : ℂ → ℝ, BridgeTail.ringJet true ρ g ∧
        BridgeTail.RingBound true α ρ (C*(τ^2*|Real.log τ|^2))
          (fun x => ρ^2*BridgeTail.graphCurv true g x) ∧
        ∀ x ∈ BridgeTail.ringP true ρ, ‖x‖ ≤ 3*ρ →
          interpolant χ a (articleBridgeMiddleGraphTraceFreeCoefficient B) c ρ B (gapPlane v) outer sign
            (x.re,x.im) = g x := by
  obtain ⟨ε,r₀,K₁,hε,hr₀,hK₁,data⟩ := doubling_half_data ha ha1
  let N := max 1 (max K₁ K)
  have n1 : 1 ≤ N := le_max_left _ _
  have n2 : K₁ ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have n4 : K ≤ N := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨C,hC,inner⟩ := half_interpolant hc he hs hn hm n1 hr₀ ha ha1
  have hlim : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0)
      |>.tendsto
  refine ⟨C,hC,?_⟩
  filter_upwards [inner,self_mem_nhdsWithin,hlim.eventually (gt_mem_nhds hε)] with τ inner ht h₁
  intro d hd hd1 U V _ _ A hp j B v hdata sign hsg outer a c ρ
  change 0 < τ at ht
  obtain ⟨B',k,eB,mid,sv,_⟩ := data d hd hd1 τ ht h₁.le A hp K j B v hdata
  obtain ⟨hp,hτa,haτ,hβ,_,_,_,_,_,hgap,_⟩ := hdata
  change 0 < a at hp; change τ ≤ K*a at hτa; change a ≤ K*τ at haτ; change |c| ≤ K*a at hβ
  have res := inner a c k 0 0 B B' v hp (hτa.trans (mul_le_mul_of_nonneg_right n4 hp.le))
    (haτ.trans (mul_le_mul_of_nonneg_right n4 ht.le))
    (hβ.trans (mul_le_mul_of_nonneg_right n4 hp.le)) eB (middleGraph_mono n2 mid) sv
    (halfGapEstimate_mono n4 hp hgap) sign hsg outer
  rw [zero_mul,add_zero] at res
  exact res

end SteklovLean.Realization.Finite.InitialError
