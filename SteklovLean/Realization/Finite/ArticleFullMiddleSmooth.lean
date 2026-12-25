module

public import SteklovLean.Realization.Finite.ArticleDoublingGapRegular
public import SteklovLean.Realization.Finite.ArticleFullMatchedData
public import SteklovLean.Realization.Finite.ArticleFullSheetRegular

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The middle graph of a full bridge is smooth of infinite order. -/
noncomputable section
open Set Filter Topology Metric Function Manifold
open scoped ContDiff NNReal Manifold
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)
open ForceBallField MazetMendesHalfCylinder
private abbrev Plane := ℝ × ℝ
variable {U V : Type} [Fintype U] [Fintype V]

/-- The middle graph of a full bridge is smooth on the whole matching disk. -/
theorem full_middle_smooth :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d : ℝ, 0 < d → d < 1/2 → ∀ τ : ℝ, 0 < τ → Real.sqrt τ ≤ ε →
      ∀ A : FiniteDoublingData (realizationCriticalParameter d) U V,
      (∀ k, Real.artanh (realizationCriticalParameter d) + 1 ≤ ((A.fullPole k).1.1 : ℝ)) →
      separateShells A τ → ∀ (α K : ℝ) (i : U) (B gap : ℝ × ℝ → ℝ), fullMatchedData A τ d α K i B gap →
        ∀ x ∈ ball (0 : Plane) (articleInitialErrorMatchingRadius τ), ContDiffAt ℝ ∞ B x := by
  obtain ⟨δ₁,h₁,near⟩ := normalizedCoordinates_near
  obtain ⟨δ₂,h₂,chart⟩ := cylinder_tangent_chart_unique
  refine ⟨min (min (δ₁/400) (δ₂/400)) (1/400),by positivity,?_⟩
  intro d hd hd1 τ ht hτ A hp hsep α K i B gap hdata x hx
  let c := realizationCriticalParameter d
  let ρ := Real.sqrt τ
  let p := (A.fullPole i).val
  let L := annulusRadius c p.1
  let R := articleInitialErrorMatchingRadius τ
  let N := physicalRadiusNormalizedCoordinates p.1
  let Q := fun x : ℝ × ℝ => invFunOn N (Metric.ball 0 (16*(R/L))) (L⁻¹ • x)
  have hρ : 0 < ρ := Real.sqrt_pos.mpr ht
  obtain ⟨hs,s3⟩ := le_min_iff.mp hτ
  obtain ⟨s1,s2⟩ := le_min_iff.mp hs
  change ρ ≤ _ at s1 s2 s3
  have hc : c ∈ Ioo (0:ℝ) 1 := realizationCriticalParameter_mem_Ioo ⟨hd,by linarith⟩
  have hcrit : criticality c ≠ 0 := by
    rw [realizationCriticalParameter_criticality (show d ≤ 1 by linarith)]
    exact hd.ne'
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
  -- the chart at a point of the ball
  have src (y : Plane) (hy : ‖y‖ < 2*R) : ∃ q : HalfCylinder (Real.artanh c),
      cylinderPoleCoordinates p q = Q y ∧ ‖Q y‖ < 16*(R/L) ∧ N (Q y) = L⁻¹ • y := by
    have hm : L⁻¹ • y ∈ ball (0:Plane) (16*(R/L)/4) := by
      rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hL0),
        inv_mul_lt_iff₀ hL0]
      have : L*(16*(R/L)/4) = 4*R := by field_simp; ring
      rw [this]
      linarith [norm_nonneg y]
    obtain ⟨q,⟨h1,h2,h3,_⟩,_⟩ := chart c hc.1 hc.2 p (16*(R/L)) (mul_pos (by norm_num) (div_pos hR0 hL0)) (rr.trans (by linarith))
      (by have h5 : Real.artanh c + 1 ≤ (p.1 : ℝ) := hp i
          linarith) _ hm
    change cylinderPoleCoordinates p q = Q y at h2
    refine ⟨q,h2,h2 ▸ h1,?_⟩
    have h4 : L • N (cylinderPoleCoordinates p q) = L • (L⁻¹ • y) := h3
    rw [h2] at h4
    exact smul_right_injective _ hL0.ne' h4
  have inball (y : Plane) (hy : ‖y‖ < 2*R) : Q y ∈ ball (0:Plane) δ₁ := by
    obtain ⟨_,_,h,_⟩ := src y hy
    rw [mem_ball,dist_zero_right]
    linarith
  have hx2 : ‖x‖ < 2*R := by
    have h := mem_ball.mp hx
    rw [dist_zero_right] at h
    change ‖x‖ < R at h
    linarith
  obtain ⟨q₀,cq₀,wb,Nw⟩ := src x hx2
  have smN : ContDiff ℝ ∞ N := physicalRadiusNormalizedCoordinates_contDiff p.1
  have lip : LipschitzOnWith (1/2 : ℝ≥0) (fun w => (1:ℝ)⁻¹ • N w-w) (ball 0 δ₁) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro w hw z hz
    rw [mem_ball,dist_zero_right] at hw hz
    have h := near p.1 w z hw.le hz.le
    rw [dist_eq_norm,dist_eq_norm]
    have e : (1:ℝ)⁻¹ • N w - w - ((1:ℝ)⁻¹ • N z - z) = N w - N z - (w-z) := by
      rw [inv_one,one_smul,one_smul]
      abel
    rw [e]
    have h0 := norm_nonneg (w-z)
    refine h.trans ?_
    norm_num
    linarith
  obtain ⟨Ψ,hΨ,_,uniq⟩ := near_identity_inverse (H := N) one_pos lip
    (fun w _ => ((contDiffAt_const (c := (1:ℝ)⁻¹)).smul smN.contDiffAt).sub contDiffAt_id)
    (inball x hx2)
  rw [Nw] at hΨ uniq
  have op : ∀ᶠ y in 𝓝 x, ‖y‖ < 2*R := continuous_norm.continuousAt.eventually_lt_const hx2
  have scale : ContDiff ℝ ∞ (fun y : Plane => L⁻¹ • y) := contDiff_id.const_smul L⁻¹
  have eQ : Q =ᶠ[𝓝 x] fun y => Ψ (L⁻¹ • y) := by
    filter_upwards [scale.continuous.continuousAt.eventually uniq,op] with y y1 y2
    obtain ⟨_,_,_,h⟩ := src y y2
    exact y1 (Q y) (inball y y2) h
  have hQ : ContDiffAt ℝ ∞ Q x :=
    (ContDiffAt.comp (g := Ψ) (f := fun y : Plane => L⁻¹ • y) x hΨ scale.contDiffAt).congr_of_eventuallyEq eQ
  obtain ⟨_,_,_,_,_,_,_,_,mid,_,_⟩ := hdata
  -- the middle graph
  have inc : ContDiff ℝ ∞ increment := by
    unfold increment
    refine (PiLp.contDiff_toLp (p := 2)).comp (contDiff_pi.mpr fun j => ?_)
    fin_cases j
    · exact contDiff_fst
    · exact contDiff_snd
  have h1 : ContDiffAt ℝ ∞ (fun y => height c p (extChartAt (𝓡∂ 2) p p + increment (Q y))) x :=
    ContDiffAt.comp (g := height c p) (f := fun y => extChartAt (𝓡∂ 2) p p + increment (Q y)) x
      (height_smooth c p).contDiffAt
      (contDiffAt_const.add (ContDiffAt.comp (g := increment) (f := Q) x inc.contDiffAt hQ))
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [op] with y hy
  exact (mid y (by rw [mem_closedBall,dist_zero_right]; exact hy.le)).1

end SteklovLean.Realization.Finite.BridgeScale
