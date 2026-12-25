module

public import SteklovLean.Realization.Embedding.RingDetour
public import SteklovLean.Realization.Embedding.RingTube
public import SteklovLean.Realization.Embedding.TubeGluing

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The tube condition for any two close points over a closed ring or half ring. The straight segment may leave
the ring; then the points are compared through the detour point. -/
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

/-- The derivative of the chart graph of `f` over the ring. -/
def ringDerivative (Ψ : E → E) (half : Bool) (R : ℝ) (f : ℂ → ℝ) (x : Plane) : Plane →L[ℝ] E :=
  (fderiv ℝ Ψ (articlePregluingVerticalGraphPoint (fun x => f (toComplex x)) x)).comp (graphDerivative
    ((fderivWithin ℝ f (matchingRing half R) (toComplex x)).comp toComplex))

/-- The horizontal distance bounds the distance of the graph points from below. -/
theorem graph_point_lower (h : Plane → ℝ) (x y : Plane) :
    ‖x-y‖ ≤ ‖articlePregluingVerticalGraphPoint h x-articlePregluingVerticalGraphPoint h y‖ := by
  have c₀ := PiLp.norm_apply_le (articlePregluingVerticalGraphPoint h x-articlePregluingVerticalGraphPoint h y) 0
  have c₁ := PiLp.norm_apply_le (articlePregluingVerticalGraphPoint h x-articlePregluingVerticalGraphPoint h y) 1
  refine max_le (le_trans (le_of_eq ?_) c₀) (le_trans (le_of_eq ?_) c₁) <;>
    simp [articlePregluingVerticalGraphPoint]

/-- The chart is almost an isometry near the origin. -/
theorem chart_near {Ψ : E → E} (hΨ : ContDiffAt ℝ 2 Ψ 0) (hid : fderiv ℝ Ψ 0 = ContinuousLinearMap.id ℝ E) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ X ∈ ball (0:E) ε, ∀ Y ∈ ball (0:E) ε,
      1/2*‖X-Y‖ ≤ ‖Ψ X-Ψ Y‖ ∧ ‖Ψ X-Ψ Y‖ ≤ 2*‖X-Y‖ := by
  have h := (hΨ.hasStrictFDerivAt (by norm_num)).isLittleO.def (show (0:ℝ) < 1/2 by norm_num)
  rw [hid,nhds_prod_eq] at h
  obtain ⟨ε,hε,sub⟩ := Metric.eventually_nhds_iff.mp (by rw [← nhds_prod_eq] at h; exact h)
  refine ⟨ε,hε,fun X hX Y hY => ?_⟩
  have k : ‖Ψ X-Ψ Y-(X-Y)‖ ≤ 1/2*‖X-Y‖ :=
    sub (y := (X,Y)) (max_lt (mem_ball.mp hX) (mem_ball.mp hY))
  have h₁ := norm_sub_norm_le (X-Y) (Ψ X-Ψ Y)
  have h₂ := norm_sub_norm_le (Ψ X-Ψ Y) (X-Y)
  rw [norm_sub_rev (X-Y)] at h₁
  exact ⟨by linarith,by linarith⟩

/-- Detour in the ring. The two points are joined directly when both have radius at least `2R`. -/
theorem ring_segments {half : Bool} {R : ℝ} (hR : 0 < R) {x y : ℂ} (hx : x ∈ matchingRing half R)
    (hy : y ∈ matchingRing half R) (h : ‖x-y‖ ≤ R/4) :
    segment ℝ x y ⊆ matchingRing half R ∨ ∃ z, segment ℝ x z ⊆ matchingRing half R ∧
      segment ℝ z y ⊆ matchingRing half R ∧ ‖x-z‖ ≤ ‖x-y‖ ∧ ‖z-y‖ ≤ 2*‖x-y‖ := by
  have mk (w : ℂ) (h₁ : R ≤ ‖w‖) (h₂ : ‖w‖ ≤ 4*R) (h₃ : half = true → 0 ≤ w.re) : w ∈ matchingRing half R := by
    cases half
    · exact ⟨h₁,h₂⟩
    · exact ⟨⟨h₁,h₂⟩,h₃ rfl⟩
  have rd (w : ℂ) (hw : w ∈ matchingRing half R) : R ≤ ‖w‖ ∧ ‖w‖ ≤ 4*R ∧ (half = true → 0 ≤ w.re) := by
    cases half
    · exact ⟨hw.1,hw.2,fun h => by simp at h⟩
    · exact ⟨hw.1.1,hw.1.2,fun _ => hw.2⟩
  have cv : Convex ℝ {w : ℂ | 0 ≤ w.re} := convex_halfSpace_re_ge 0
  obtain ⟨x₁,x₂,x₃⟩ := rd x hx
  obtain ⟨y₁,y₂,y₃⟩ := rd y hy
  by_cases far : 2*R ≤ ‖x‖
  · left
    intro w hw
    have hb := (convex_closedBall (0:ℂ) (4*R)).segment_subset (mem_closedBall_zero_iff.mpr x₂)
      (mem_closedBall_zero_iff.mpr y₂) hw
    refine mk w ?_ (mem_closedBall_zero_iff.mp hb) fun e => cv.segment_subset (x₃ e) (y₃ e) hw
    have hd := (convex_closedBall x (R/4)).segment_subset (mem_closedBall_self (by positivity))
      (mem_closedBall.mpr (by rw [dist_comm,dist_eq_norm]; exact h)) hw
    rw [mem_closedBall,dist_eq_norm,norm_sub_rev] at hd
    linarith [norm_sub_norm_le x w]
  · right
    push Not at far
    obtain ⟨d₁,d₂,d₃,d₄⟩ := detour_spec hR x₁ y₁ (h.trans (by linarith))
    have z₃ (e : half = true) : 0 ≤ (detour x y).re := by
      have hs : 0 ≤ ‖x-y‖/‖y‖ := by positivity
      have : (detour x y).re = x.re+‖x-y‖/‖y‖*y.re := by simp [detour]
      rw [this]
      have := mul_nonneg hs (y₃ e)
      linarith [x₃ e]
    refine ⟨detour x y,fun w hw => ?_,fun w hw => ?_,d₁.le,d₂⟩
    · exact mk w (d₃ w hw).1 (by linarith [(d₃ w hw).2]) fun e => cv.segment_subset (x₃ e) (z₃ e) hw
    · rw [segment_symm] at hw
      exact mk w (d₄ w hw).1 (by linarith [(d₄ w hw).2]) fun e => cv.segment_subset (y₃ e) (z₃ e) hw

/-- A graph point in terms of its base point and height. -/
theorem graph_point_eq (h : Plane → ℝ) (x : Plane) :
    articlePregluingVerticalGraphPoint h x = flatInclusion x+h x • EuclideanSpace.single (2 : Fin 3) (1:ℝ) := rfl

theorem graph_point_upper (h : Plane → ℝ) (x y : Plane) :
    ‖articlePregluingVerticalGraphPoint h x-articlePregluingVerticalGraphPoint h y‖ ≤ 2*‖x-y‖+|h x-h y| := by
  have e : articlePregluingVerticalGraphPoint h x-articlePregluingVerticalGraphPoint h y =
      flatInclusion (x-y)+(h x-h y) • EuclideanSpace.single (2 : Fin 3) (1:ℝ) := by
    rw [graph_point_eq,graph_point_eq,map_sub]; module
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ((flatInclusion.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right flatInclusion_norm (norm_nonneg _))) (le_of_eq ?_))
  rw [norm_smul,PiLp.norm_single,norm_one,mul_one,Real.norm_eq_abs]

theorem toComplex_lower (x : Plane) : ‖x‖ ≤ ‖toComplex x‖ :=
  max_le (Complex.abs_re_le_norm (toComplex x)) (Complex.abs_im_le_norm (toComplex x))

/-- **Any two close points over a ring.** The height `f` has scaled size `S` on `R ≤ |x| ≤ 4R`, up to the
straight edge for a half ring. Points at horizontal distance at most `R/8` satisfy the tube condition with
`κ = C (1 + S/R²)`, and the chart graph is bi-Lipschitz on them. -/
theorem ring_pair {Ψ : E → E} (hΨ : ContDiffAt ℝ 2 Ψ 0) (hid : fderiv ℝ Ψ 0 = ContinuousLinearMap.id ℝ E) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ (half : Bool) {R S : ℝ} {f : ℂ → ℝ}, 0 < R → R ≤ ε → 0 ≤ S → S ≤ ε*R →
      RingSize half R S f →
      let G := articlePregluingVerticalGraphPoint fun x => f (toComplex x)
      ∀ x y : Plane, toComplex x ∈ matchingRing half R → toComplex y ∈ matchingRing half R → ‖x-y‖ ≤ R/8 →
        1/2*‖x-y‖ ≤ ‖Ψ (G x)-Ψ (G y)‖ ∧ ‖Ψ (G x)-Ψ (G y)‖ ≤ C*‖x-y‖ ∧
        tubeCondition (C*(1+S/R^2)) (Ψ (G x)) (Ψ (G y)) (unitCross (ringDerivative Ψ half R f x))
          (unitCross (ringDerivative Ψ half R f y)) := by
  obtain ⟨ε₁,C,hε₁,hC,tube⟩ := ring_tube hΨ hid
  obtain ⟨ε₂,hε₂,near⟩ := chart_near hΨ hid
  refine ⟨min (min ε₁ 1) (ε₂/16),12416*C+48,by positivity,by positivity,?_⟩
  intro half R S f hR hRε S0 hS m G
  have R₁ : R ≤ ε₁ := hRε.trans ((min_le_left _ _).trans (min_le_left _ _))
  have R₂ : R ≤ ε₂/16 := hRε.trans (min_le_right _ _)
  have S₁ : S ≤ ε₁*R :=
    hS.trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) hR.le)
  have S₂ : S ≤ R := by
    have := hS.trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) hR.le)
    linarith
  have top (z : ℂ) (hz : z ∈ matchingRing half R) : ‖z‖ ≤ 4*R := by
    cases half
    · exact hz.2
    · exact hz.1.2
  have small (x : Plane) (hx : toComplex x ∈ matchingRing half R) : G x ∈ ball (0:E) ε₂ := by
    have h := m.jet 0 (by norm_num) _ hx
    rw [norm_iteratedFDerivWithin_zero,pow_zero,div_one,Real.norm_eq_abs] at h
    have h₁ := (toComplex_lower x).trans (top _ hx)
    have h₂ := (flatInclusion.le_opNorm x).trans (mul_le_mul_of_nonneg_right flatInclusion_norm (norm_nonneg _))
    have h₃ := norm_add_le (flatInclusion x) (f (toComplex x) • EuclideanSpace.single (2 : Fin 3) (1:ℝ))
    rw [norm_smul,PiLp.norm_single,norm_one,mul_one,Real.norm_eq_abs] at h₃
    rw [mem_ball_zero_iff]
    change ‖flatInclusion x+f (toComplex x) • EuclideanSpace.single (2 : Fin 3) (1:ℝ)‖ < ε₂
    linarith
  -- points joined by a segment in the ring
  have conv (x y : Plane) (sub : segment ℝ (toComplex x) (toComplex y) ⊆ matchingRing half R) :
      ‖Ψ (G x)-Ψ (G y)‖ ≤ 8*‖x-y‖ ∧
        tubeCondition (C*(1+S/R^2)) (Ψ (G x)) (Ψ (G y)) (unitCross (ringDerivative Ψ half R f x))
          (unitCross (ringDerivative Ψ half R f y)) := by
    have mx := left_mem_segment ℝ (toComplex x) (toComplex y)
    have my := right_mem_segment ℝ (toComplex x) (toComplex y)
    obtain ⟨D,_,eD,h⟩ := tube half hR R₁ S0 S₁ m (toComplex ⁻¹' segment ℝ (toComplex x) (toComplex y))
      ((convex_segment _ _).linear_preimage toComplex.toLinearMap) (fun z hz => sub hz)
    have t := (h x mx y my).2
    rw [eD x,eD y] at t
    refine ⟨?_,t⟩
    obtain ⟨s₁,s₂,_⟩ := ring_slope hR m (convex_segment (toComplex x) (toComplex y)) sub
    have s₃ := (convex_segment (toComplex x) (toComplex y)).norm_image_sub_le_of_norm_hasFDerivWithin_le s₁ s₂ my mx
    rw [Real.norm_eq_abs] at s₃
    have s₄ : S/R ≤ 1 := (div_le_one hR).mpr S₂
    have s₅ : ‖toComplex x-toComplex y‖ ≤ 2*‖x-y‖ := by rw [← map_sub]; exact toComplex_norm _
    have s₆ : S/R*‖toComplex x-toComplex y‖ ≤ 1*(2*‖x-y‖) :=
      mul_le_mul s₄ s₅ (norm_nonneg _) zero_le_one
    have u := graph_point_upper (fun x => f (toComplex x)) x y
    have v := (near _ (small x (sub mx)) _ (small y (sub my))).2
    change ‖G x-G y‖ ≤ 2*‖x-y‖+|f (toComplex x)-f (toComplex y)| at u
    linarith
  intro x y hx hy hxy
  have low : 1/2*‖x-y‖ ≤ ‖Ψ (G x)-Ψ (G y)‖ := by
    have h₁ := graph_point_lower (fun x => f (toComplex x)) x y
    have h₂ := (near _ (small x hx) _ (small y hy)).1
    change ‖x-y‖ ≤ ‖G x-G y‖ at h₁
    linarith
  have K0 : 0 ≤ 1+S/R^2 := by positivity
  have n0 := norm_nonneg (x-y)
  have dc : ‖toComplex x-toComplex y‖ ≤ 2*‖x-y‖ := by rw [← map_sub]; exact toComplex_norm _
  rcases ring_segments hR hx hy (by linarith) with sub | ⟨z,s₁,s₂,d₁,d₂⟩
  · obtain ⟨c₁,c₂⟩ := conv x y sub
    refine ⟨low,c₁.trans (mul_le_mul_of_nonneg_right (by linarith) n0),
      c₂.mono (mul_le_mul_of_nonneg_right (by linarith) K0)⟩
  · let w : Plane := (z.re,z.im)
    have ew : toComplex w = z := by rw [toComplex_apply]
    rw [← ew] at s₁ s₂ d₁ d₂
    obtain ⟨a₁,a₂⟩ := conv x w s₁
    obtain ⟨b₁,b₂⟩ := conv w y s₂
    have e₁ : ‖x-w‖ ≤ 2*‖x-y‖ := (toComplex_lower _).trans (by rw [map_sub]; linarith)
    have e₂ : ‖w-y‖ ≤ 4*‖x-y‖ := (toComplex_lower _).trans (by rw [map_sub]; linarith)
    have t := norm_sub_le_norm_sub_add_norm_sub (Ψ (G x)) (Ψ (G w)) (Ψ (G y))
    refine ⟨low,?_,?_⟩
    · have : 0 ≤ 12416*C*‖x-y‖ := by positivity
      linarith
    · refine (a₂.trans (m := 64) (by positivity) b₂ (by linarith) (by linarith)).mono ?_
      have : 0 ≤ C*(1+S/R^2) := by positivity
      linarith

end SteklovLean.Realization.Embedding
