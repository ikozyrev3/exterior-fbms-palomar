module

public import SteklovLean.Realization.Finite.ArticleFullMatchedData
public import SteklovLean.Realization.Finite.InitialFullWide
public import SteklovLean.Realization.Finite.InitialHalfInner

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The outer matching annulus at the full centres of the doubling: plateau and gap
-/

noncomputable section
open Set Filter Metric Function Manifold
open scoped Topology ContDiff Manifold
namespace SteklovLean.Realization.Finite.InitialError
open BridgeScale ScaledHolder ForceBallField MazetMendesHalfCylinder
open FraserSargentProperEmbedding (HalfCylinder)
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
private abbrev Plane := ℝ × ℝ

/-- The curvature trace of a plane graph depends on the germ of the height only. -/
theorem graphCurv_germ_full {f g : ℂ → ℝ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) :
    BridgeTail.graphCurv false f z = BridgeTail.graphCurv false g z := by
  have e₁ : horizontalEndGraphPoint f =ᶠ[𝓝 z] horizontalEndGraphPoint g :=
    h.mono fun y hy => by simp only [horizontalEndGraphPoint,hy]
  have e₂ (v : ℂ) : (fun y => fderiv ℝ (horizontalEndGraphPoint f) y v) =ᶠ[𝓝 z]
      fun y => fderiv ℝ (horizontalEndGraphPoint g) y v :=
    (e₁.fderiv (𝕜 := ℝ)).mono fun y hy => congrArg (fun T : ℂ →L[ℝ] ExteriorAmbient => T v) hy
  change heightGraphMeanCurvatureTrace f z = heightGraphMeanCurvatureTrace g z
  simp only [heightGraphMeanCurvatureTrace,heightGraphSecondFormMatrix,h.fderiv_eq (𝕜 := ℝ),
    fun v => (e₂ v).fderiv_eq (𝕜 := ℝ)]

theorem ringBound_congr_full {α R δ : ℝ} {f g : ℂ → ℝ}
    (h : ∀ x ∈ BridgeTail.ringP false R, f x = g x)
    (hb : BridgeTail.RingBound false α R δ f) : BridgeTail.RingBound false α R δ g := by
  intro x hx
  obtain ⟨a,b⟩ := hb x hx
  rw [← h x hx]
  exact ⟨a,fun y hy => by rw [← h y hy]; exact b y hy⟩

theorem middle_ring_norm_full {α K r₀ : ℝ} (ha : 0 < α) (ha1 : α < 1) (hK : 0 < K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k t η : ℝ) (B : Plane → ℝ), BridgeTail.MiddleGraph false α K r₀ k t η B →
      ∀ R : ℝ, 0 < R → 16*R ≤ 1 → 16*R ≤ r₀ →
        MemScaledHolder (matchingRing false R) 4 α R (pull B) ∧
        scaledHolderNorm (matchingRing false R) 4 α R (pull B) ≤ C*R^2 := by
  obtain ⟨C,middle⟩ := BridgeTail.middle_ring false ha ha1 (show 0 < 8*K by positivity)
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro k t η B m R hR h₁ h₂
  obtain ⟨mb,nb⟩ := m.ball_norm (show 0 < 16*R by positivity) h₁ h₂
  obtain ⟨mb,nb⟩ := middle R B hR m.value mb nb
  exact BridgeTail.ring_undilate false (f := pull B) hR (sq_nonneg R) mb (nb.trans (le_max_left _ _))
    fun y _ => by field_simp

/-- The plateau graph `B ± v` at a full centre has curvature of size `τ² |log τ|²` on the whole ring. -/
theorem full_plateau {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ) {α K r₀ : ℝ}
    (hK : 1 ≤ K) (hr₀ : 0 < r₀) (ha : 0 < α) (ha1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (a b c k t η : ℝ) (B : Plane → ℝ)
      (v : Plane → ℝ), 0 < a → τ ≤ K*a → a ≤ K*τ → |b|+|c| ≤ K*a →
      BridgeTail.MiddleGraph false α K r₀ k t η B →
      ContDiffOn ℝ ∞ (pull v) (BridgeTail.ringP false (Real.sqrt τ)) → fullGapEstimate K τ a b c α v →
      ∀ sign : ℝ, |sign| = 1 →
        BridgeTail.RingBound false α (Real.sqrt τ) (C*(τ^2*|Real.log τ|^2+η*τ))
          (fun x => (Real.sqrt τ)^2*BridgeTail.graphCurv false (fun x => pull B x+sign*pull v x) x) := by
  have n1 : 1 ≤ 196*K := by linarith
  have n4 : K ≤ 196*K := by linarith
  obtain ⟨C,hC,inner⟩ := BridgeTail.inner_matching hc he hs hn hm n1 hr₀ false ha ha1 1 2
  refine ⟨C,hC,?_⟩
  filter_upwards [inner,self_mem_nhdsWithin] with τ inner ht
  intro a b c k t η B v hp hτa haτ hβ mid sv hgap sign hsg
  change 0 < τ at ht
  obtain ⟨mQ,nQ⟩ := BridgeTail.full_gap_ring ht (by linarith) hp ha ha1 hgap
  obtain ⟨_,_,_,_,bound,_⟩ := inner a b c sign k t η B (pull v) hp
    (hτa.trans (mul_le_mul_of_nonneg_right n4 hp.le))
    (haτ.trans (mul_le_mul_of_nonneg_right n4 ht.le))
    (hβ.trans (mul_le_mul_of_nonneg_right n4 hp.le)) hsg (middleGraph_mono n4 mid) sv mQ nQ
  exact bound

theorem fullGapEstimate_mono {K K' t a b c α : ℝ} {v : Plane → ℝ} (hK : K ≤ K') (ha : 0 < a)
    (h : fullGapEstimate K t a b c α v) : fullGapEstimate K' t a b c α v := by
  intro r hr
  obtain ⟨m,n⟩ := h r hr
  exact ⟨m,n.trans (by gcongr)⟩

/-- The gap of the matched data is the wide gap. -/
theorem full_gap_eq : ∃ ε : ℝ, 0 < ε ∧ ∀ d : ℝ, 0 < d → d < 1/2 → ∀ τ : ℝ, 0 < τ → Real.sqrt τ ≤ ε →
    ∀ {U V : Type} [Fintype U] [Fintype V] (A : FiniteDoublingData (realizationCriticalParameter d) U V)
    (α K : ℝ) (i : U) (B gap : Plane → ℝ), fullMatchedData A τ d α K i B gap →
    let c := realizationCriticalParameter d
    let p := (A.fullPole i).val
    let ρ := Real.sqrt τ
    Real.artanh c+1 ≤ (p.1 : ℝ) →
    ∀ (B' : Plane → ℝ) (q : ℂ → HalfCylinder (Real.artanh c)), EqOn B B' (closedBall 0 (4*ρ)) →
      (∀ x : ℂ, ‖x‖ < 32*ρ → physicalProjectedCoordinates p (q x) = (x.re,x.im) ∧
        ‖cylinderPoleCoordinates p (q x)‖ ≤ 128*ρ) →
      ∀ z ∈ BridgeTail.ringP false ρ, pull gap z =
        fullBaseDensity B' (z.re,z.im)*finiteDoublingField τ d A (q z) := by
  obtain ⟨δ₁,h₁,near⟩ := normalizedCoordinates_near
  obtain ⟨δ₂,h₂,chart⟩ := cylinder_tangent_chart_unique
  refine ⟨min (δ₁/400) (min (δ₂/400) (1/400)),by positivity,?_⟩
  intro d hd hd1 τ ht hτ U V _ _ A α K i B gap hdata c p ρ hu B' q eB hq z hz
  simp only [le_min_iff] at hτ
  obtain ⟨s₁,s₂,s₃⟩ := hτ
  change ρ ≤ _ at s₁ s₂ s₃
  have hρ : 0 < ρ := Real.sqrt_pos.mpr ht
  have hc : c ∈ Ioo (0:ℝ) 1 := realizationCriticalParameter_mem_Ioo ⟨hd,by linarith⟩
  let L := annulusRadius c p.1
  let R := articleInitialErrorMatchingRadius τ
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
  let x : Plane := (z.re,z.im)
  have fx : physicalRadiusFlatDisplacement x = ‖z‖ := flat_norm z
  have nx : ‖x‖ ≤ ‖z‖ := sup_le z
  have z1 := hz.1
  have z2 := hz.2.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hgap⟩ := hdata
  have get : ∃ q', q' ≠ p ∧ cylinderPoleCoordinates p q' =
      invFunOn (physicalRadiusNormalizedCoordinates p.1) (ball 0 (16*(R/L))) (L⁻¹ • x) ∧
      physicalProjectedCoordinates p q' = x ∧
      gap x = fullBaseDensity B x*finiteDoublingField τ d A q' := by
    rcases le_total ‖z‖ (2*ρ) with h | h
    · exact hgap ρ ⟨le_rfl,by change ρ ≤ 2*ρ; linarith⟩ x ⟨by rw [fx]; exact z1.le,by rw [fx]; exact h⟩
    · exact hgap (2*ρ) ⟨by change ρ ≤ 2*ρ; linarith,le_rfl⟩ x ⟨by rw [fx]; exact h,by rw [fx]; linarith⟩
  obtain ⟨q',_,cq,pq,val⟩ := get
  have small : ‖cylinderPoleCoordinates p q'‖ ≤ δ₁ := by
    have hm : L⁻¹ • x ∈ ball (0:Plane) (16*(R/L)/4) := by
      rw [mem_ball_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hL0),
        inv_mul_lt_iff₀ hL0]
      have : L*(16*(R/L)/4) = 4*R := by field_simp; ring
      rw [this,hR]; linarith
    obtain ⟨q₀,⟨h1,h2,_,_⟩,_⟩ := chart c hc.1 hc.2 p (16*(R/L))
      (mul_pos (by norm_num) (div_pos hR0 hL0)) (by linarith) (by linarith) _ hm
    rw [h2,← cq] at h1
    linarith
  obtain ⟨j₁,j₂⟩ := hq z (by linarith)
  have eq : q z = q' := by
    apply cylinderPoleCoordinates_injective p
    have e : physicalRadiusNormalizedCoordinates p.1 (cylinderPoleCoordinates p (q z)) =
        physicalRadiusNormalizedCoordinates p.1 (cylinderPoleCoordinates p q') :=
      smul_right_injective _ hL0.ne' (j₁.trans pq.symm)
    have h := near p.1 _ _ (j₂.trans (by linarith)) small
    rw [e,sub_self,zero_sub,norm_neg] at h
    have h' := norm_nonneg (cylinderPoleCoordinates p (q z)-cylinderPoleCoordinates p q')
    exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith only [h,h']))
  have ed : fderiv ℝ B x = fderiv ℝ B' x := by
    apply Filter.EventuallyEq.fderiv_eq
    have : x ∈ ball (0:Plane) (4*ρ) := by rw [mem_ball_zero_iff]; linarith
    filter_upwards [isOpen_ball.mem_nhds this] with y hy using eB (ball_subset_closedBall hy)
  change gap x = _
  rw [val,eq]
  unfold fullBaseDensity
  rw [ed]

end SteklovLean.Realization.Finite.InitialError
