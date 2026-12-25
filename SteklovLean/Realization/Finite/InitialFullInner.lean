module

public import SteklovLean.Realization.Finite.ArticleFullGapRegular
public import SteklovLean.Realization.Finite.InitialFullMiddle
public import SteklovLean.Realization.Finite.InitialHalfInner

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The inner matching annulus at the full centres of the doubling

The analogue of `doubling_half_data` and `doubling_half_inner` at the full centres.
-/

noncomputable section
open Set Filter Metric Function Manifold
open scoped Topology ContDiff Manifold
namespace SteklovLean.Realization.Finite.InitialError
open BridgeScale ScaledHolder BridgeCurvature MazetMendesHalfCylinder
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
private abbrev Plane := ℝ × ℝ

theorem ring_annulus {ρ : ℝ} (hρ : 0 < ρ) {y : ℂ} (hy : y ∈ BridgeTail.ringP false ρ) :
    ((y.re,y.im) : Plane) ∈ fullAnnulus ρ := by
  have e : articlePregluingRadiusSq (y.re,y.im) = ‖y‖^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [articlePregluingRadiusSq,sq]
  change articlePregluingRadiusSq _ ∈ Icc _ _
  rw [e]
  exact ⟨pow_le_pow_left₀ hρ.le hy.1.le 2,pow_le_pow_left₀ (norm_nonneg _) hy.2.1.le 2⟩

/-- **The matched data at a full centre of the doubling.** -/
theorem doubling_full_data (U V : Type) [Fintype U] [Fintype V] {α : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    ∃ ε r₀ K' : ℝ, 0 < ε ∧ 0 < r₀ ∧ 0 < K' ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ τ : ℝ, 0 < τ →
      Real.sqrt τ ≤ ε → ∀ (A : FiniteDoublingData (realizationCriticalParameter d) U V),
      (∀ i, Real.artanh (realizationCriticalParameter d)+1 ≤ ((A.fullPole i).1.1 : ℝ)) →
      (∀ i, |((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d| ≤ 1) → separateShells A τ →
      ∀ (K : ℝ) (i : U) (B gap : Plane → ℝ), fullMatchedData A τ d α K i B gap →
      ∃ (B' : Plane → ℝ) (k : ℝ), EqOn B B' (closedBall 0 (4*Real.sqrt τ)) ∧
        BridgeTail.MiddleGraph false α K' r₀ k 0 0 B' ∧
        ContDiffOn ℝ ∞ (pull gap) (BridgeTail.ringP false (Real.sqrt τ)) ∧
        let c := realizationCriticalParameter d
        let p := (A.fullPole i).val
        ∀ w ∈ ball (0 : Plane) ε,
          tangentProjection c p (extChartAt (𝓡∂ 2) p p+increment w) ∈ ball (0 : Plane) r₀ →
          B' (tangentProjection c p (extChartAt (𝓡∂ 2) p p+increment w)) =
            height c p (extChartAt (𝓡∂ 2) p p+increment w) := by
  obtain ⟨ε₁,r₀,K',h₁,hr₀,hK',mid⟩ := doubling_full_middle ha ha1
  obtain ⟨ε₂,h₂,lift⟩ := full_gap_lift (U := U) (V := V)
  obtain ⟨δ,hδ,chart⟩ := cylinder_tangent_chart_unique
  let ε := min (min (ε₁/400) (r₀/8)) (min (min ε₂ (δ/400)) (1/400))
  have hε : 0 < ε := by unfold ε; positivity
  refine ⟨ε,r₀,K',hε,hr₀,hK',?_⟩
  filter_upwards [mid,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds] with d mid hd hd1
  change 0 < d at hd
  intro τ ht hτ A hp hh hsep K i B gap hdata
  let c := realizationCriticalParameter d
  let ρ := Real.sqrt τ
  let p := (A.fullPole i).val
  let L := annulusRadius c p.1
  let R := articleInitialErrorMatchingRadius τ
  have hρ : 0 < ρ := Real.sqrt_pos.mpr ht
  simp only [ε,le_min_iff] at hτ
  obtain ⟨⟨s₁,s₂⟩,⟨s₃,s₄⟩,s₅⟩ := hτ
  change ρ ≤ _ at s₁ s₂ s₃ s₄ s₅
  have hc : c ∈ Ioo (0:ℝ) 1 := realizationCriticalParameter_mem_Ioo ⟨hd,by linarith⟩
  have hR : R = 5/2*ρ := rfl
  have hR0 : 0 < R := by rw [hR]; positivity
  have hL : 1/4 ≤ L := (critical_neck_lower hd hd1).trans
    (le_mul_of_one_le_right (neckScale_pos hc.1 hc.2).le (Real.one_le_cosh _))
  have hL0 : 0 < L := by linarith
  have rr : 16*(R/L) ≤ 160*ρ := by
    have h : R/L ≤ 10*ρ := by
      rw [div_le_iff₀ hL0,hR]
      nlinarith
    linarith
  have smooth := lift d hd hd1 τ ht s₃ A hp hsep α K i B gap hdata
  obtain ⟨_,_,_,_,_,_,_,_,val,_,_⟩ := hdata
  obtain ⟨B',_,_,hB',hmid⟩ := mid p (hh i)
  refine ⟨B',_,?_,hmid,?_,fun w hw h => hB' w (ball_subset_ball (by
    have h₁ : ε ≤ ε₁/400 := (min_le_left _ _).trans (min_le_left _ _)
    linarith) hw) h⟩
  · intro x hx
    rw [mem_closedBall_zero_iff] at hx
    change ‖x‖ ≤ 4*ρ at hx
    obtain ⟨e₁,e₂,_,_⟩ := val x (by
      rw [mem_closedBall_zero_iff]; change ‖x‖ ≤ 2*R; rw [hR]; linarith)
    have hm : L⁻¹ • x ∈ ball (0:Plane) (16*(R/L)/4) := by
      rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hL0),
        inv_mul_lt_iff₀ hL0]
      have : L*(16*(R/L)/4) = 4*R := by field_simp; ring
      rw [this,hR]
      linarith
    obtain ⟨q,⟨h1,h2,_,_⟩,_⟩ := chart c hc.1 hc.2 p (16*(R/L))
      (mul_pos (by norm_num) (div_pos hR0 hL0)) (rr.trans (by linarith))
      (by have h5 : Real.artanh c + 1 ≤ (p.1 : ℝ) := hp i
          linarith) _ hm
    rw [h2] at h1
    have h := hB' _ (show _ ∈ ball (0:Plane) ε₁ by
      rw [mem_ball_zero_iff]; exact h1.trans_le (rr.trans (by linarith))) (by
        rw [e₂,mem_ball_zero_iff]; linarith)
    rw [e₂] at h
    exact e₁.trans h.symm
  · intro x hx
    have hopen := BridgeTail.ringP_open false hρ
    let L' : ℂ →L[ℝ] Plane := Complex.reCLM.prod Complex.imCLM
    obtain ⟨_,H,hH,e⟩ := smooth (L' x) (ring_annulus hρ hx)
    have c := ContDiffAt.comp (g := H) (f := L') x hH L'.contDiff.contDiffAt
    refine (c.congr_of_eventuallyEq ?_).contDiffWithinAt
    have t : Tendsto L' (𝓝 x) (𝓝[fullAnnulus ρ] (L' x)) :=
      tendsto_nhdsWithin_iff.mpr ⟨L'.continuous.continuousAt,by
        filter_upwards [hopen.mem_nhds hx] with y hy using ring_annulus hρ hy⟩
    exact t.eventually e

/-- The forced full bridge in the coordinates of the bridge estimates. -/
theorem fullPoint_raw (χ : ℝ → ℝ) (a k b c σ φ : ℝ) (B : ℝ → ℝ → ℝ) :
    fullPoint χ a k b c B (σ,φ) = rawPoint false a k B σ φ+forceVector χ a b c σ φ := by
  simp [fullPoint,rawPoint,forceVector,forceHeight,forceAngle]

theorem rawPoint_congr {a k σ φ : ℝ} {B C : ℝ → ℝ → ℝ}
    (h : B (a*Real.cosh σ*Real.cos φ) (a*Real.cosh σ*Real.sin φ) =
      C (a*Real.cosh σ*Real.cos φ) (a*Real.cosh σ*Real.sin φ)) :
    rawPoint false a k B σ φ = rawPoint false a k C σ φ := by
  simp only [rawPoint,Bool.false_eq_true,ite_false,articleFullBridgeMap,articleBridgeCatenoid_coord0,
    articleBridgeCatenoid_coord1,Real.Angle.cos_coe,Real.Angle.sin_coe,h]

/-- **The inner matching annulus at the full centres of the doubling.** -/
theorem doubling_full_inner (U V : Type) [Fintype U] [Fintype V] {χ : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ) {α K : ℝ}
    (hK : 0 < K) (ha : 0 < α) (ha1 : α < 1) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ τ : ℝ, 0 < τ → τ ≤ ε →
      ∀ (A : FiniteDoublingData (realizationCriticalParameter d) U V),
      (∀ i, Real.artanh (realizationCriticalParameter d)+1 ≤ ((A.fullPole i).1.1 : ℝ)) →
      (∀ i, |((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d| ≤ 1) → separateShells A τ →
      ∀ (i : U) (B gap : Plane → ℝ), 1/2 ≤ A.fullWeight i → fullMatchedData A τ d α K i B gap →
      ∀ sign : ℝ, |sign| = 1 → ∀ outer : ℝ → Plane → ℝ,
      let L := annulusRadius (realizationCriticalParameter d) (A.fullPole i).val.1
      let a := τ*A.fullWeight i
      let b := a/L*finiteDoublingFullRadialForce d A i
      let c := a/L*finiteDoublingFullAngularForce d A i
      let ρ := Real.sqrt τ
      ∃ g : ℂ → ℝ, BridgeTail.ringJet false ρ g ∧
        BridgeTail.RingBound false α ρ (C*(τ^2*|Real.log τ|^2))
          (fun x => ρ^2*BridgeTail.graphCurv false g x) ∧
        ∀ x ∈ BridgeTail.ringP false ρ, ‖x‖ ≤ 3*ρ →
          fullInterpolant χ a (articleBridgeMiddleGraphTraceFreeCoefficient (curry B)) b c ρ (curry B)
            gap outer sign (x.re,x.im) = g x := by
  obtain ⟨ε,r₀,K₁,hε,hr₀,hK₁,data⟩ := doubling_full_data U V ha ha1
  let N := max 2 (max K₁ (196*K))
  have n1 : 2 ≤ N := le_max_left _ _
  have n2 : K₁ ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have n3 : 196*K ≤ N := (le_max_right _ _).trans (le_max_right _ _)
  have n4 : K ≤ N := by linarith
  obtain ⟨C,hC,inner⟩ := BridgeTail.inner_matching hc he hs hn hm (by linarith : 1 ≤ N) hr₀ false ha ha1 1 2
  have hlim : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0)
      |>.tendsto
  have small (e : ℝ) (h : 0 < e) : ∀ᶠ t : ℝ in 𝓝[>] 0, Real.sqrt t < e :=
    hlim.eventually (gt_mem_nhds h)
  have N0 : 0 < N := by linarith
  have ev := inner.and ((small ε hε).and ((small (r₀/8) (by positivity)).and
    ((small (1/(N*(56+3*N))) (by positivity)).and ((small (1/(N*(Real.cosh 1+1))) (by positivity)).and
    ((small (1/(24*N^2)) (by positivity)).and (small 1 one_pos))))))
  obtain ⟨ε',hε',ev⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp ev
  refine ⟨C,ε',hC,hε',?_⟩
  filter_upwards [data,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds] with d data hd hd1
  intro τ ht hτ A hp hh hsep i B gap hw hdata sign hsg outer L a b c ρ
  obtain ⟨inner,h₁,h₂,h₃,h₄,h₅,h₆⟩ := ev ⟨ht,hτ⟩
  have hρ : 0 < ρ := Real.sqrt_pos.mpr ht
  have ρ2 : ρ*ρ = τ := Real.mul_self_sqrt ht.le
  change ρ < ε at h₁; change ρ < r₀/8 at h₂; change ρ < _ at h₃; change ρ < _ at h₄
  change ρ < _ at h₅; change ρ < 1 at h₆
  obtain ⟨B',k,eB,mid,sv,_⟩ := data τ ht h₁.le A hp hh hsep K i B gap hdata
  obtain ⟨hp,haτ,hβ,_,_,_,_,_,_,hgap,_⟩ := hdata
  change 0 < a at hp; change a ≤ K*τ at haτ; change |b|+|c| ≤ K*a at hβ
  have hτa : τ ≤ 2*a := by
    have := mul_le_mul_of_nonneg_left hw ht.le
    change _ ≤ a at this; linarith
  have ek := traceFree_eq (B := curry B) (by positivity) eB mid
  have hk : |k| ≤ N := (mid.coeff hr₀).1.trans n2
  obtain ⟨mQ,nQ⟩ := BridgeTail.full_gap_ring ht hK.le hp ha ha1 hgap
  have hc' : |b|+|c| ≤ N*a := hβ.trans (mul_le_mul_of_nonneg_right n4 hp.le)
  have aN : a ≤ N*τ := haτ.trans (mul_le_mul_of_nonneg_right n4 ht.le)
  have aρ : a ≤ N*ρ := aN.trans (mul_le_mul_of_nonneg_left (by nlinarith) N0.le)
  obtain ⟨F,tail,_,_,_,bound⟩ := inner a b c sign k 0 0 B' (pull gap) hp
    (hτa.trans (mul_le_mul_of_nonneg_right n1 hp.le)) aN hc' hsg (middleGraph_mono n2 mid) sv mQ
    (nQ.trans (mul_le_mul_of_nonneg_right n3 (by positivity)))
  rw [zero_mul,add_zero,one_mul] at bound
  let G := fun x : ℂ => pull B' x+sign*pull gap x
  refine ⟨physicalPregluingBlend ρ (2*ρ) F G,bound.2,bound.1,?_⟩
  intro x hx hx3
  have hx' : x ∈ matchingRing false ρ := ⟨hx.1.le,hx.2.1.le⟩
  have hx0 : x ≠ 0 := norm_pos_iff.mp (hρ.trans hx.1)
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
    obtain ⟨u₁,u₂,_⟩ := fullCut_spec hc he hs hn hm hp ak ac (ar.trans hx.1.le) hsg (x.arg : Real.Angle)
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
    rw [ang,esq,Real.sqrt_sq (norm_nonneg x),eσ,← s₄,fullPoint_raw,
      rawPoint_congr (B := curry B) (C := fun u v => B' (u,v)) (eB mem)]
  have eplate : articlePregluingPlateauGraph sign (uncurry (curry B)) gap (x.re,x.im) = G x := by
    have : ((x.re,x.im) : Plane) ∈ closedBall (0:Plane) (4*ρ) := by
      rw [mem_closedBall_zero_iff]; exact (sup_le x).trans hx.2.1.le
    unfold articlePregluingPlateauGraph
    rw [uncurry_curry,eB this]
    rfl
  have three : fullInterpolant χ a k b c ρ (curry B) gap outer sign (x.re,x.im) =
      articlePregluingGraphBlend ρ (2*ρ) (fullTailHeight χ a k b c sign (curry B))
        (articlePregluingPlateauGraph sign (uncurry (curry B)) gap) (x.re,x.im) := by
    have h : articlePregluingOuterInterpolation ρ
        (articlePregluingPlateauGraph sign (uncurry (curry B)) gap) (outer sign) (x.re,x.im) =
        articlePregluingPlateauGraph sign (uncurry (curry B)) gap (x.re,x.im) := by
      refine articlePregluingGraphBlend_eq_inner (by positivity) (by linarith) _ _ _ ?_
      rw [esq]
      exact pow_le_pow_left₀ (norm_nonneg _) hx3 2
    unfold fullInterpolant articlePregluingThreeStageInterpolation
    simp only [articlePregluingGraphBlend] at h ⊢
    rw [h]
  rw [ek,three,physicalPregluingBlend_eq]
  simp only [articlePregluingGraphBlend]
  rw [etail,eplate]

end SteklovLean.Realization.Finite.InitialError
