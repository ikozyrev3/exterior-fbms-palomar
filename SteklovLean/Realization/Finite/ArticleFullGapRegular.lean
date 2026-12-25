module

public import SteklovLean.Realization.Finite.ArticleDoublingGapRegular
public import SteklovLean.Realization.Finite.ArticleFullMatchedData
public import SteklovLean.Realization.Finite.ArticleFullSheetRegular

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The middle graph and the gap of a full bridge are regular on the whole interpolation
annulus. The horizontal chart about the pole is inverted near each point. -/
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

theorem fullBaseDensity_smooth {B : ℝ × ℝ → ℝ} {x : ℝ × ℝ} (h : ContDiffAt ℝ ∞ B x) :
    ContDiffAt ℝ ∞ (fullBaseDensity B) x := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ B) x := h.fderiv_right (by simp)
  have h1 := hd.clm_apply (contDiffAt_const (c := ((1,0) : ℝ × ℝ)))
  have h2 := hd.clm_apply (contDiffAt_const (c := ((0,1) : ℝ × ℝ)))
  change ContDiffAt ℝ ∞ (fun x => Real.sqrt (1+(fderiv ℝ B x (1,0))^2+(fderiv ℝ B x (0,1))^2)) x
  refine ContDiffAt.sqrt ((contDiffAt_const.add (h1.pow 2)).add (h2.pow 2)) ?_
  positivity

theorem poleCoordinates_point {c : ℝ} (p q : HalfCylinder (Real.artanh c)) :
    ∃ h : Real.artanh c ≤ (p.1 : ℝ) + (cylinderPoleCoordinates p q).1,
      ((⟨⟨(p.1 : ℝ) + (cylinderPoleCoordinates p q).1,h⟩,
        ((Real.Angle.toReal p.2 + (cylinderPoleCoordinates p q).2 : ℝ) : AddCircle (2*Real.pi))⟩) :
          HalfCylinder (Real.artanh c)) = q := by
  have e : (p.1 : ℝ) + (cylinderPoleCoordinates p q).1 = q.1 := add_sub_cancel _ _
  refine ⟨e ▸ q.1.property,Prod.ext (Subtype.ext e) ?_⟩
  change ((Real.Angle.toReal p.2 + (cylinderPoleCoordinates p q).2 : ℝ) : AddCircle (2*Real.pi)) = q.2
  rw [circle_toReal_add_coe,show ((cylinderPoleCoordinates p q).2 : AddCircle (2*Real.pi)) =
    q.2 - p.2 from Real.Angle.coe_toReal _]
  abel

/-- The middle graph and the gap extend smoothly near every point of the interpolation annulus. -/
theorem full_gap_lift :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d : ℝ, 0 < d → d < 1/2 → ∀ τ : ℝ, 0 < τ → Real.sqrt τ ≤ ε →
      ∀ A : FiniteDoublingData (realizationCriticalParameter d) U V,
      (∀ k, Real.artanh (realizationCriticalParameter d) + 1 ≤ ((A.fullPole k).1.1 : ℝ)) →
      separateShells A τ → ∀ (α K : ℝ) (i : U) (B gap : ℝ × ℝ → ℝ), fullMatchedData A τ d α K i B gap →
        ∀ x ∈ fullAnnulus (Real.sqrt τ), ContDiffAt ℝ ∞ B x ∧
          ∃ H, ContDiffAt ℝ ∞ H x ∧ gap =ᶠ[𝓝[fullAnnulus (Real.sqrt τ)] x] H := by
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
  have nm (y : Plane) (hy : y ∈ fullAnnulus ρ) : ‖y‖ ≤ 4*ρ :=
    (physicalRadiusFlatDisplacement_norm_bounds y).1.trans
      (Real.sqrt_le_iff.mpr ⟨by positivity,hy.2⟩)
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
  have hx2 : ‖x‖ < 2*R := (nm x hx).trans_lt (by rw [hR]; linarith)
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
  obtain ⟨_,_,_,_,_,_,_,_,mid,_,hgap⟩ := hdata
  -- the middle graph
  have inc : ContDiff ℝ ∞ increment := by
    unfold increment
    refine (PiLp.contDiff_toLp (p := 2)).comp (contDiff_pi.mpr fun j => ?_)
    fin_cases j
    · exact contDiff_fst
    · exact contDiff_snd
  have hB : ContDiffAt ℝ ∞ B x := by
    have h1 : ContDiffAt ℝ ∞ (fun y => height c p (extChartAt (𝓡∂ 2) p p + increment (Q y))) x :=
      ContDiffAt.comp (g := height c p) (f := fun y => extChartAt (𝓡∂ 2) p p + increment (Q y)) x
        (height_smooth c p).contDiffAt
        (contDiffAt_const.add (ContDiffAt.comp (g := increment) (f := Q) x inc.contDiffAt hQ))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [op] with y hy
    exact (mid y (by rw [mem_closedBall,dist_zero_right]; exact hy.le)).1
  -- the gap at a point of the annulus
  have gapv (y : Plane) (hy : y ∈ fullAnnulus ρ) : ∃ q, q ≠ p ∧ cylinderPoleCoordinates p q = Q y ∧
      gap y = fullBaseDensity B y * finiteDoublingField τ d A q := by
    have l1 : ρ ≤ physicalRadiusFlatDisplacement y := Real.le_sqrt_of_sq_le hy.1
    have l2 : physicalRadiusFlatDisplacement y ≤ 4*ρ := Real.sqrt_le_iff.mpr ⟨by positivity,hy.2⟩
    rcases le_total (physicalRadiusFlatDisplacement y) (2*ρ) with h | h
    · obtain ⟨q,a1,a2,_,a4⟩ := hgap ρ ⟨le_rfl,by linarith⟩ y ⟨l1,h⟩
      exact ⟨q,a1,a2,a4⟩
    · obtain ⟨q,a1,a2,_,a4⟩ := hgap (2*ρ) ⟨by linarith,le_rfl⟩ y ⟨h,by linarith⟩
      exact ⟨q,a1,a2,a4⟩
  obtain ⟨q₁,ne₁,cq₁,_⟩ := gapv x hx
  have e01 : q₁ = q₀ := cylinderPoleCoordinates_injective p (cq₁.trans cq₀.symm)
  subst e01
  have dist0 : centreDistance p q₁ ≤ 16*ρ := by
    have h1 := centreDistance_flat_upper (neckScale_pos hc.1 hc.2) p q₁ (by rw [cq₀]; linarith)
    have z0 : N 0 = 0 := physicalRadiusNormalizedCoordinates_zero p.1
    have h2 := near p.1 (Q x) 0 (by linarith) (by simpa using h₁.le)
    change ‖N (Q x) - N 0 - (Q x - 0)‖ ≤ _ at h2
    rw [z0,sub_zero,sub_zero,Nw,norm_sub_rev] at h2
    have h3 := norm_sub_norm_le (Q x) (L⁻¹ • x)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hL0)] at h3
    have h4 : L*‖Q x‖ ≤ L*(L⁻¹*‖x‖) + L*(1/8*‖Q x‖) := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith) hL0.le
    rw [mul_inv_cancel_left₀ hL0.ne'] at h4
    rw [cq₀] at h1
    change _ ≤ 3*L*‖Q x‖ at h1
    linarith [nm x hx]
  have npole (k : U ⊕ V) : q₁ ≠ seamPole A k := by
    by_cases h : Sum.inl i = k
    · subst k
      exact ne₁
    · rintro e
      refine disjoint_left.mp (hsep h) (show centreDistance p q₁ ≤ 16*ρ from dist0) ?_
      change centreDistance (seamPole A k) q₁ ≤ 16*ρ
      rw [← e]
      unfold centreDistance
      rw [dist_self]
      positivity
  obtain ⟨low,pt⟩ := poleCoordinates_point p q₁
  obtain ⟨G,hG,eG⟩ := doubling_lifts hc.1 hc.2 hcrit τ d A hp
    (t := (p.1 : ℝ) + (cylinderPoleCoordinates p q₁).1)
    (φ := Real.Angle.toReal p.2 + (cylinderPoleCoordinates p q₁).2) low
    (fun k => by rw [pt]; exact npole k) 1
  rw [cq₀] at hG eG
  let Z : Plane → Plane := fun y => ((p.1 : ℝ)+(Q y).1,Real.Angle.toReal p.2+(Q y).2)
  have hZ : ContDiffAt ℝ ∞ Z x :=
    (contDiffAt_const.add hQ.fst).prodMk (contDiffAt_const.add hQ.snd)
  have hGZ : ContDiffAt ℝ ∞ (fun y => G (Z y)) x :=
    ContDiffAt.comp (g := G) (f := Z) x hG hZ
  refine ⟨hB,fun y => fullBaseDensity B y*G (Z y),(fullBaseDensity_smooth hB).mul hGZ,?_⟩
  filter_upwards [(hZ.continuousAt.eventually eG).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with y y1 hy
  obtain ⟨q,_,cq,eg⟩ := gapv y hy
  obtain ⟨l1,pt1⟩ := poleCoordinates_point p q
  have y1' : ∀ h : Real.artanh c ≤ (p.1 : ℝ) + (Q y).1, doublingSheets τ d A 1
      (⟨(p.1 : ℝ) + (Q y).1,h⟩,((Real.Angle.toReal p.2 + (Q y).2 : ℝ) : AddCircle (2*Real.pi))) = G (Z y) := y1
  rw [← cq] at y1'
  have e1 := y1' l1
  rw [pt1] at e1
  have e2 : finiteDoublingField τ d A q = G (Z y) := e1
  rw [eg,e2]

theorem full_plateau_regular :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d : ℝ, 0 < d → d < 1/2 → ∀ τ : ℝ, 0 < τ → Real.sqrt τ ≤ ε →
      ∀ A : FiniteDoublingData (realizationCriticalParameter d) U V,
      (∀ k, Real.artanh (realizationCriticalParameter d) + 1 ≤ ((A.fullPole k).1.1 : ℝ)) →
      separateShells A τ → ∀ (α K : ℝ) (i : U) (B gap : ℝ × ℝ → ℝ), fullMatchedData A τ d α K i B gap →
        ∀ s : ℝ, annularRegular (Real.sqrt τ) (articlePregluingPlateauGraph s B gap) := by
  obtain ⟨ε,hε,lift⟩ := full_gap_lift (U := U) (V := V)
  refine ⟨ε,hε,?_⟩
  intro d hd hd1 τ ht hτ A hp hsep α K i B gap hdata s x hx
  obtain ⟨hB,H,hH,e⟩ := lift d hd hd1 τ ht hτ A hp hsep α K i B gap hdata x hx
  refine ⟨fun y => B y + s*H y,((hB.add (contDiffAt_const.mul hH)).of_le (by simp)),?_⟩
  filter_upwards [e] with y hy
  change B y + s*gap y = _
  rw [hy]

end SteklovLean.Realization.Finite.BridgeScale
