module

public import SteklovLean.Realization.Embedding.ParamNormal
public import SteklovLean.Realization.Embedding.RingPair

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Two close points on one collar of a bridge, with the unit normal of the surface. The height of the collar is
given by one function with two bounded derivatives for radii up to `3R` and by another one from `2R` on. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Embedding
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale

private abbrev Plane := ℝ × ℝ
private abbrev E := ExteriorAmbient

/-- The ring in the plane. -/
def planeRing (half : Bool) (R : ℝ) : Set Plane := toComplex ⁻¹' matchingRing half R

theorem planeRing_uniqueDiff (half : Bool) {R : ℝ} (hR : 0 < R) : UniqueDiffOn ℝ (planeRing half R) :=
  (Complex.equivRealProdCLM.symm.uniqueDiffOn_preimage_iff).mpr (matching_unique half hR)

theorem ring_norm {half : Bool} {R : ℝ} {z : ℂ} (hz : z ∈ matchingRing half R) : R ≤ ‖z‖ ∧ ‖z‖ ≤ 4*R := by
  cases half
  · exact hz
  · exact hz.1

/-- The graph over a small ring lies near the origin of the chart. -/
theorem ring_graph_small {half : Bool} {R S ε : ℝ} {f : ℂ → ℝ} (hR : 0 < R) (hRε : R ≤ ε/16) (hS : S ≤ R)
    (m : RingSize half R S f) {x : Plane} (hx : x ∈ planeRing half R) :
    articlePregluingVerticalGraphPoint (fun x => f (toComplex x)) x ∈ ball (0:E) ε := by
  have h := m.jet 0 (by norm_num) _ hx
  rw [norm_iteratedFDerivWithin_zero,pow_zero,div_one,Real.norm_eq_abs] at h
  have h₁ := (toComplex_lower x).trans (ring_norm hx).2
  have h₂ := (flatInclusion.le_opNorm x).trans (mul_le_mul_of_nonneg_right flatInclusion_norm (norm_nonneg _))
  have h₃ := norm_add_le (flatInclusion x) (f (toComplex x) • EuclideanSpace.single (2 : Fin 3) (1:ℝ))
  rw [norm_smul,PiLp.norm_single,norm_one,mul_one,Real.norm_eq_abs] at h₃
  rw [mem_ball_zero_iff,graph_point_eq]
  linarith

/-- The derivative of the chart graph. -/
theorem ring_graph_regular {Ψ : E → E} (hΨ : ContDiffAt ℝ 2 Ψ 0) (hid : fderiv ℝ Ψ 0 = ContinuousLinearMap.id ℝ E) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (half : Bool) {R S : ℝ} {f : ℂ → ℝ}, 0 < R → R ≤ ε → S ≤ R → RingSize half R S f →
      ∀ x ∈ planeRing half R,
        HasFDerivWithinAt (Ψ ∘ articlePregluingVerticalGraphPoint fun x => f (toComplex x))
          (ringDerivative Ψ half R f x) (planeRing half R) x ∧
        Function.Injective (ringDerivative Ψ half R f x) := by
  have dif : ∀ᶠ X in 𝓝 (0:E), DifferentiableAt ℝ Ψ X :=
    (hΨ.eventually (by simp)).mono fun X h => h.differentiableAt (by simp)
  have cont : ContinuousAt (fderiv ℝ Ψ) 0 := (hΨ.fderiv_right (m := 1) (by norm_num)).continuousAt
  have near : ∀ᶠ X in 𝓝 (0:E), ‖fderiv ℝ Ψ X-ContinuousLinearMap.id ℝ E‖ < 1/2 := by
    have := (cont.sub_const (ContinuousLinearMap.id ℝ E)).norm
    refine this.eventually_lt_const ?_
    rw [hid,sub_self,norm_zero]; norm_num
  obtain ⟨ε,hε,sub⟩ := Metric.eventually_nhds_iff_ball.mp (dif.and near)
  refine ⟨ε/16,by positivity,?_⟩
  intro half R S f hR hRε hS m x hx
  have g := ring_graph_small hR hRε hS m hx
  obtain ⟨g₁,g₂⟩ := sub _ g
  have df : HasFDerivWithinAt (fun x => f (toComplex x))
      ((fderivWithin ℝ f (matchingRing half R) (toComplex x)).comp toComplex) (planeRing half R) x :=
    (m.smooth.differentiableOn (by norm_num) _ hx).hasFDerivWithinAt.comp x toComplex.hasFDerivWithinAt
      (fun _ h => h)
  refine ⟨g₁.hasFDerivAt.comp_hasFDerivWithinAt x (graph_hasFDerivWithinAt df),?_⟩
  refine (injective_iff_map_eq_zero _).mpr fun w hw => ?_
  let l := (fderivWithin ℝ f (matchingRing half R) (toComplex x)).comp toComplex
  let v := graphDerivative l w
  have e : fderiv ℝ Ψ (articlePregluingVerticalGraphPoint (fun x => f (toComplex x)) x) v = 0 := hw
  have h₁ := (fderiv ℝ Ψ (articlePregluingVerticalGraphPoint (fun x => f (toComplex x)) x)-
    ContinuousLinearMap.id ℝ E).le_opNorm v
  have h₂ := mul_le_mul_of_nonneg_right g₂.le (norm_nonneg v)
  rw [sub_apply,e,ContinuousLinearMap.id_apply,zero_sub,norm_neg] at h₁
  have v0 : v = 0 := norm_eq_zero.mp (le_antisymm (by linarith [norm_nonneg v]) (norm_nonneg v))
  have c (i : Fin 3) : v.ofLp i = 0 := by rw [v0]; rfl
  have c₀ := c 0
  have c₁ := c 1
  simp [v,graphDerivative,flatInclusion] at c₀ c₁
  exact Prod.ext c₀ c₁

/-- **Two close points of one collar.** -/
theorem collar_pair {Ψ : E → E} (hΨ : ContDiffAt ℝ 2 Ψ 0) (hid : fderiv ℝ Ψ 0 = ContinuousLinearMap.id ℝ E) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ (half : Bool) {R S : ℝ} {h : Plane → ℝ} {f₁ f₂ : ℂ → ℝ},
      0 < R → R ≤ ε → 0 ≤ S → S ≤ ε*R → RingSize half R S f₁ → RingSize half R S f₂ →
      (∀ x ∈ planeRing half R, ‖toComplex x‖ ≤ 3*R → h x = f₁ (toComplex x)) →
      (∀ x ∈ planeRing half R, 2*R ≤ ‖toComplex x‖ → h x = f₂ (toComplex x)) →
      ∀ {P : Set E} {μ : E → E}, unitNormalOn P μ →
      let Y := fun x => Ψ (articlePregluingVerticalGraphPoint h x)
      (∀ x ∈ planeRing half R, Y x ∈ P) →
      ∀ x ∈ planeRing half R, ∀ y ∈ planeRing half R, ‖x-y‖ ≤ R/8 →
        1/2*‖x-y‖ ≤ ‖Y x-Y y‖ ∧ ‖Y x-Y y‖ ≤ C*‖x-y‖ ∧
        tubePair (C*(1+S/R^2)) (Y x) (Y y) (μ (Y x)) (μ (Y y)) := by
  obtain ⟨ε₁,C,hε₁,hC,pair⟩ := ring_pair hΨ hid
  obtain ⟨ε₂,hε₂,reg⟩ := ring_graph_regular hΨ hid
  refine ⟨min (min ε₁ 1) ε₂,C,by positivity,hC,?_⟩
  intro half R S h f₁ f₂ hR hRε S0 hS m₁ m₂ e₁ e₂ P μ hμ Y hY x hx y hy hxy
  have R₁ : R ≤ ε₁ := hRε.trans ((min_le_left _ _).trans (min_le_left _ _))
  have S₁ : S ≤ ε₁*R :=
    hS.trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) hR.le)
  have S₂ : S ≤ R := by
    have := hS.trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) hR.le)
    linarith
  have un := planeRing_uniqueDiff half hR
  have cn : Continuous fun z : Plane => ‖toComplex z‖ := toComplex.continuous.norm
  -- one of the two functions, on an open set of radii
  have one {f : ℂ → ℝ} (m : RingSize half R S f) {U : Set Plane} (hU : IsOpen U)
      (e : ∀ z ∈ planeRing half R, z ∈ U → h z = f (toComplex z)) (xU : x ∈ U) (yU : y ∈ U) :
      1/2*‖x-y‖ ≤ ‖Y x-Y y‖ ∧ ‖Y x-Y y‖ ≤ C*‖x-y‖ ∧
        tubePair (C*(1+S/R^2)) (Y x) (Y y) (μ (Y x)) (μ (Y y)) := by
    let F : Plane → E := Ψ ∘ articlePregluingVerticalGraphPoint fun x => f (toComplex x)
    have eF (z : Plane) (hz : z ∈ planeRing half R) (zU : z ∈ U) : F z = Y z := by
      change Ψ _ = Ψ _
      rw [graph_point_eq,graph_point_eq,e z hz zU]
    have ev (z : Plane) (zU : z ∈ U) : ∀ᶠ w in 𝓝[planeRing half R] z, F w ∈ P := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (hU.mem_nhds zU)] with w hw wU
      rw [eF w hw wU]; exact hY w hw
    obtain ⟨p₁,p₂,p₃⟩ := pair half hR R₁ S0 S₁ m x y hx hy hxy
    obtain ⟨dx,ix⟩ := reg half hR (hRε.trans (min_le_right _ _)) S₂ m x hx
    obtain ⟨dy,iy⟩ := reg half hR (hRε.trans (min_le_right _ _)) S₂ m y hy
    have t := unitNormalOn.pair hμ (f := F) (g := F) (by rw [eF x hx xU]; exact hY x hx)
      (by rw [eF y hy yU]; exact hY y hy) dx dy (un x hx) (un y hy) ix iy (ev x xU) (ev y yU) p₃
    change 1/2*‖x-y‖ ≤ ‖F x-F y‖ at p₁
    change ‖F x-F y‖ ≤ _ at p₂
    rw [eF x hx xU,eF y hy yU] at p₁ p₂ t
    exact ⟨p₁,p₂,t⟩
  have dc : ‖toComplex x-toComplex y‖ ≤ R/4 := by
    rw [← map_sub]; exact (toComplex_norm _).trans (by linarith)
  have n₁ := norm_sub_norm_le (toComplex x) (toComplex y)
  have n₂ := norm_sub_norm_le (toComplex y) (toComplex x)
  rw [norm_sub_rev] at n₂
  rcases le_or_gt (5/2*R) ‖toComplex x‖ with far | close
  · exact one m₂ (U := {z | 2*R < ‖toComplex z‖}) (isOpen_lt continuous_const cn)
      (fun z hz hU => e₂ z hz (le_of_lt hU)) (show 2*R < _ by linarith) (show 2*R < _ by linarith)
  · exact one m₁ (U := {z | ‖toComplex z‖ < 3*R}) (isOpen_lt cn continuous_const)
      (fun z hz hU => e₁ z hz (le_of_lt hU)) (show _ < 3*R by linarith) (show _ < 3*R by linarith)

end SteklovLean.Realization.Embedding
