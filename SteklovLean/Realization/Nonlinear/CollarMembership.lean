module

public import SteklovLean.Realization.Analytic.FullCollarOnSurface
public import SteklovLean.Realization.Nonlinear.HalfNeckSurface

@[expose] public section

/-! **lem:nonlinear, first assertion: the collar charts lie in the surface.** The chart `Z y` of a collar is a point of the graph over the plane of the centre. Up to the radius `4√τ` this graph is part of the bridge, and from `4√τ` on it is part of the sheet,
which the surface retains because the horizontal radius of the point is at least `4√τ`. -/
noncomputable section
open Set Metric Filter Topology Function
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.FreeBoundary
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Collar
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1600000
local instance localInstance_e02deea9_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem flatRadius_complex (z : ℂ) : flatRadius (z.re, z.im) = ‖z‖ := by
  unfold flatRadius articlePregluingRadiusSq
  rw [Complex.norm_def, Complex.normSq_apply]
  congr 1
  change z.re ^ 2 + z.im ^ 2 = _
  ring

/-- The coordinate of a centre depends on its angle only modulo `2π`. -/
theorem centreCoord_congr {θ θ' : ℝ} (h : (θ : Real.Angle) = θ') (t l : ℝ) : centreCoord t θ l = centreCoord t θ' l := by
  obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp h
  funext q
  have e : q.2 - θ' = q.2 - θ + 2 * Real.pi * n := by linarith
  simp only [centreCoord, e, wrap_add_int]

/-- The mark of a small coordinate has this coordinate. -/
theorem centreCoord_mark {t θ l : ℝ} (hl : 0 < l) {y : ℂ} (h : ‖y‖ < 3 * l) : centreCoord t θ l (t + y.re / l, θ + y.im / l) = y := by
  have a : |y.im / l| < Real.pi := by
    rw [abs_div, abs_of_pos hl, div_lt_iff₀ hl]
    have := (Complex.abs_im_le_norm y).trans_lt h
    nlinarith [Real.pi_gt_three]
  apply Complex.ext
  · simp only [centreCoord, add_sub_cancel_left]; field_simp
  · simp only [centreCoord, add_sub_cancel_left, wrap_of_abs_lt a]; field_simp

section Common
variable {U W : Type} [Fintype U] [Fintype W] {d τ : ℝ} {A : FiniteDoublingData (realizationCriticalParameter d) U W}

/-- The sheet belongs to the surface where it is at least `4√τ` from the axis of the centre, as `doubling_sheets_away` gives it. -/
def SheetRetained {J : Type} (A : FiniteDoublingData (realizationCriticalParameter d) U W) (τ : ℝ) (e : J ≃ U ⊕ W) (t θ : J → ℝ) (i : Fin 2) (M : Set ExteriorAmbient) : Prop :=
  ∀ y : ℝ × ℝ, Real.artanh (realizationCriticalParameter d) ≤ y.1 → (∀ j, 37 / 10 * Real.sqrt τ < annulusRadius (realizationCriticalParameter d) (t j) * holeDist (t j) (θ j) y) →
    (∀ j, 43 / 10 * Real.sqrt τ < annulusRadius (realizationCriticalParameter d) (t j) * holeDist (t j) (θ j) y ∨ 4 * Real.sqrt τ ≤ centreRadius A (e j) (doublingOuter d τ A i y)) → doublingOuter d τ A i y ∈ M

/-- A point of the sheet near one centre and far from its axis is retained. -/
theorem retained_near {J : Type} {e : J ≃ U ⊕ W} {t θ : J → ℝ} {i : Fin 2} {M : Set ExteriorAmbient} (ret : SheetRetained A τ e t θ i M) (hl : ∀ j, 0 < annulusRadius (realizationCriticalParameter d) (t j)) (ht : 0 < τ)
    (apart : CentresApart (5 * Real.sqrt τ) t θ fun j => annulusRadius (realizationCriticalParameter d) (t j)) (j : J) {q : ℝ × ℝ} (hq : Real.artanh (realizationCriticalParameter d) ≤ q.1)
    (h1 : 37 / 10 * Real.sqrt τ < ‖centreCoord (t j) (θ j) (annulusRadius (realizationCriticalParameter d) (t j)) q‖) (h2 : ‖centreCoord (t j) (θ j) (annulusRadius (realizationCriticalParameter d) (t j)) q‖ < 5 * Real.sqrt τ)
    (h3 : 4 * Real.sqrt τ ≤ centreRadius A (e j) (doublingOuter d τ A i q)) : doublingOuter d τ A i q ∈ M := by
  have s0 : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  have other (k : J) (hk : j ≠ k) : 9 * Real.sqrt τ ≤ annulusRadius (realizationCriticalParameter d) (t k) * holeDist (t k) (θ k) q := by
    have := (apart q j k hk (by linarith)).1
    rw [norm_centreCoord (hl k)] at this
    linarith
  refine ret q hq (fun k => ?_) fun k => ?_
  · rcases eq_or_ne j k with rfl | hk
    · rwa [norm_centreCoord (hl j)] at h1
    · linarith [other k hk]
  · rcases eq_or_ne j k with rfl | hk
    · exact .inr h3
    · exact .inl (by linarith [other k hk])
end Common

/-- **The chart in the collar of a half centre lies in the surface.** -/
theorem half_collar_mem {U W : Type} [Fintype U] [Fintype W] {d τ r₃ C sign : ℝ} {A : FiniteDoublingData (realizationCriticalParameter d) U W} {h : collarAtlas A τ d r₃} {i : W} {B : ℝ → ℝ → ℝ} {gap : ℂ → ℝ} {Z : ℂ → ExteriorAmbient}
    (hZ : IsHalfCollarChart h i B gap sign C Z) (hsg : |sign| = 1) (ht : 0 < τ) (small : 5 * Real.sqrt τ < 1) (hC : C * τ ≤ Real.sqrt τ / 10) (hc : 1 / 2 ≤ realizationCriticalParameter d) (hc1 : realizationCriticalParameter d < 1)
    {χ : ℝ → ℝ} {a c' : ℝ} (hv : (halfBridgeOf χ a c' B gap (h.outerData i)).valid (Real.sqrt τ)) (ha : a * 16 ≤ Real.sqrt τ) {M : Set ExteriorAmbient}
    (hM : halfFrame (realizationCriticalParameter d) (A.boundaryAngle i) '' range ((halfBridgeOf χ a c' B gap (h.outerData i)).rectangle (Real.sqrt τ)) ⊆ M)
    {J : Type} {e : J ≃ U ⊕ W} {t θ : J → ℝ} (marks : DoublingMarks A e t θ) (ret : SheetRetained A τ e t θ (sideSheet sign) M) (hl : ∀ j, 0 < annulusRadius (realizationCriticalParameter d) (t j))
    (apart : CentresApart (5 * Real.sqrt τ) t θ fun j => annulusRadius (realizationCriticalParameter d) (t j)) {j : J} (hj : e j = .inr i)
    {y : ℂ} (y0 : y ∈ side true) (y1 : 17 / 20 * (5 / 2 * Real.sqrt τ) ≤ ‖y‖) (y2 : ‖y‖ < 7 / 4 * (5 / 2 * Real.sqrt τ)) : Z y ∈ M := by
  obtain ⟨f, Ψ, -, f2, f3, f4, -⟩ := hZ
  let c := realizationCriticalParameter d
  have c0 : 0 < c := by linarith
  have s0 : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  obtain ⟨p0, p1, p2⟩ := f4 y y0 (by linarith) y2
  set x := Ψ y
  have x1 : ‖x‖ ≤ ‖y‖ + Real.sqrt τ / 10 := by linarith [norm_sub_norm_le x y]
  have x2 : ‖y‖ - Real.sqrt τ / 10 ≤ ‖x‖ := by have := norm_sub_norm_le y x; rw [norm_sub_rev] at this; linarith
  rw [p2]
  rcases lt_or_ge ‖x‖ (4 * Real.sqrt τ) with hx | hx
  · refine hM (mem_image_of_mem _ ?_)
    have c1' : Real.cosh 1 ≤ 3 := by
      rw [Real.cosh_eq]
      have h₁ := Real.exp_one_lt_d9
      have h₂ : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      linarith
    have a0 : 0 < a := hv.2.1.1
    have m := collar_mem_rectangle hv s0 hsg (y := (x.re, x.im)) ⟨p0, by rw [flatRadius_complex]; change a * _ ≤ _; nlinarith, by rw [flatRadius_complex]; exact hx.le⟩
    have g : articlePregluingVerticalGraphPoint f (x.re, x.im) = articlePregluingVerticalGraphPoint ((halfBridgeOf χ a c' B gap (h.outerData i)).collar (Real.sqrt τ) sign) (x.re, x.im) := by
      have := f2 x p0 (by linarith) hx χ a (articleBridgeMiddleGraphTraceFreeCoefficient B) c'
      unfold articlePregluingVerticalGraphPoint
      rw [← this]
      rfl
    change sphereChart (articlePregluingVerticalGraphPoint f (x.re, x.im)) ∈ _
    rw [g]
    exact m
  · obtain ⟨y', y0', d1, d2⟩ := f3 x p0 hx (by linarith)
    have n1 := norm_sub_norm_le y' x
    have n2 := norm_sub_norm_le x y'
    rw [norm_sub_rev] at n2
    have tj : t j = Real.artanh c := by rw [marks.height j, hj]; rfl
    have lj : annulusRadius c (t j) = c := by rw [tj]; exact annulusRadius_boundary c0 hc1
    let q : ℝ × ℝ := markPoint c (Real.Angle.toReal (A.boundaryAngle i)) y'
    have hq : Real.artanh c ≤ q.1 := by
      change _ ≤ Real.artanh c + y'.re / c
      have : 0 ≤ y'.re / c := div_nonneg y0' c0.le
      linarith
    have ang : ((θ j : ℝ) : Real.Angle) = ((Real.Angle.toReal (A.boundaryAngle i) : ℝ) : Real.Angle) := by
      rw [marks.angle j, hj, Real.Angle.coe_toReal]; rfl
    have cq : centreCoord (t j) (θ j) (annulusRadius c (t j)) q = y' := by
      rw [centreCoord_congr ang, lj, tj]
      exact centreCoord_mark c0 (by linarith)
    have eO : halfFrame c (A.boundaryAngle i) (sphereChart (articlePregluingVerticalGraphPoint f (x.re, x.im))) = doublingOuter d τ A (sideSheet sign) q := by
      rw [doublingOuter_eq A _ hq]; exact d2
    change halfFrame c (A.boundaryAngle i) (sphereChart (articlePregluingVerticalGraphPoint f (x.re, x.im))) ∈ M
    rw [eO]
    refine retained_near ret hl ht apart j hq (by rw [cq]; linarith) (by rw [cq]; linarith) ?_
    rw [← eO, hj]
    change _ ≤ flatRadius (chartPlane ((halfFrame c (A.boundaryAngle i)).symm (halfFrame c (A.boundaryAngle i) _)))
    rw [LinearIsometryEquiv.symm_apply_apply, (chartPlane_chart (by rw [articlePregluingVerticalGraphPoint_coord0]; exact (Complex.re_le_norm x).trans_lt (by linarith))).1, articlePregluingVerticalGraphProjection_point, flatRadius_complex]
    exact hx

/-- **The chart in the collar of a full centre lies in the surface.** -/
theorem full_collar_mem {U W : Type} [Fintype U] [Fintype W] {d τ C sign : ℝ} {A : FiniteDoublingData (realizationCriticalParameter d) U W} (hc : 0 < realizationCriticalParameter d) (hc1 : realizationCriticalParameter d < 1) {h : fullGraphs A τ d} {i : U} {B gap : ℝ × ℝ → ℝ} {Z : ℂ → ExteriorAmbient}
    (hZ : IsFullCollarChart hc hc1 h i B gap sign C Z) (hsg : |sign| = 1) (ht : 0 < τ) (hC : C * τ ≤ Real.sqrt τ / 10)
    {χ : ℝ → ℝ} (hv : (fullModel h hc hc1 i B gap χ).valid (Real.sqrt τ)) (ha : τ * A.fullWeight i * 16 ≤ Real.sqrt τ) {M : Set ExteriorAmbient}
    (hM : fullPlace hc hc1 (A.fullPole i).val '' (fullModel h hc hc1 i B gap χ).patch (Real.sqrt τ) ⊆ M)
    {J : Type} {e : J ≃ U ⊕ W} {t θ : J → ℝ} (marks : DoublingMarks A e t θ) (ret : SheetRetained A τ e t θ (sideSheet sign) M) (hl : ∀ j, 0 < annulusRadius (realizationCriticalParameter d) (t j))
    (apart : CentresApart (5 * Real.sqrt τ) t θ fun j => annulusRadius (realizationCriticalParameter d) (t j)) {j : J} (hj : e j = .inl i) (big : 5 * Real.sqrt τ ≤ annulusRadius (realizationCriticalParameter d) (t j))
    (high : Real.artanh (realizationCriticalParameter d) + 1 ≤ t j)
    {y : ℂ} (y1 : 17 / 20 * (5 / 2 * Real.sqrt τ) ≤ ‖y‖) (y2 : ‖y‖ < 7 / 4 * (5 / 2 * Real.sqrt τ)) : Z y ∈ M := by
  obtain ⟨f, Ψ, -, f2, f3, f4, -⟩ := hZ
  let c := realizationCriticalParameter d
  have s0 : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  obtain ⟨p1, p2⟩ := f4 y (by linarith) y2
  set x := Ψ y
  have x1 : ‖x‖ ≤ ‖y‖ + Real.sqrt τ / 10 := by linarith [norm_sub_norm_le x y]
  have x2 : ‖y‖ - Real.sqrt τ / 10 ≤ ‖x‖ := by have := norm_sub_norm_le y x; rw [norm_sub_rev] at this; linarith
  rw [p2]
  rcases lt_or_ge ‖x‖ (4 * Real.sqrt τ) with hx | hx
  · refine hM (mem_image_of_mem _ ?_)
    have c1' : Real.cosh 1 ≤ 3 := by
      rw [Real.cosh_eq]
      have h₁ := Real.exp_one_lt_d9
      have h₂ : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      linarith
    have a0 : 0 < τ * A.fullWeight i := hv.2.1.1
    have m := (full_collar_graph hv (full_model_tailed h hc hc1 i B gap χ hv) hsg).2.1 (x.re, x.im) ⟨by rw [flatRadius_complex]; change τ * A.fullWeight i * _ ≤ _; nlinarith, by rw [flatRadius_complex]; exact hx.le⟩
    have g : articlePregluingVerticalGraphPoint f (x.re, x.im) = flatGraph ((fullModel h hc hc1 i B gap χ).f sign) (x.re, x.im) := by
      have := f2 x (by linarith) hx χ (fullModel h hc hc1 i B gap χ).a (fullModel h hc hc1 i B gap χ).k (fullModel h hc hc1 i B gap χ).b (fullModel h hc hc1 i B gap χ).c
      change _ = articlePregluingVerticalGraphPoint _ _
      unfold articlePregluingVerticalGraphPoint
      rw [← this]
      rfl
    rw [g]
    exact m
  · obtain ⟨y', d1, d2⟩ := f3 x hx (by linarith)
    have n1 := norm_sub_norm_le y' x
    have n2 := norm_sub_norm_le x y'
    rw [norm_sub_rev] at n2
    have tj : t j = (A.fullPole i).val.1 := by rw [marks.height j, hj]; rfl
    have l0 := hl j
    let q : ℝ × ℝ := (t j + y'.re / annulusRadius c (t j), Real.Angle.toReal (A.fullPole i).val.2 + y'.im / annulusRadius c (t j))
    have hq : Real.artanh c ≤ q.1 := by
      change _ ≤ t j + y'.re / annulusRadius c (t j)
      have a1 : |y'.re / annulusRadius c (t j)| ≤ 1 := by
        rw [abs_div, abs_of_pos l0, div_le_one l0]
        have := Complex.abs_re_le_norm y'
        linarith
      linarith [(abs_le.mp a1).1]
    have ang : ((θ j : ℝ) : Real.Angle) = ((Real.Angle.toReal (A.fullPole i).val.2 : ℝ) : Real.Angle) := by
      rw [marks.angle j, hj, Real.Angle.coe_toReal]; rfl
    have cq : centreCoord (t j) (θ j) (annulusRadius c (t j)) q = y' := by
      rw [centreCoord_congr ang]
      exact centreCoord_mark l0 (by linarith)
    have eO : fullPlace hc hc1 (A.fullPole i).val (articlePregluingVerticalGraphPoint f (x.re, x.im)) = doublingOuter d τ A (sideSheet sign) q := by
      rw [doublingOuter_eq A _ hq]
      simp only [q, tj]
      exact d2
    change fullPlace hc hc1 (A.fullPole i).val (articlePregluingVerticalGraphPoint f (x.re, x.im)) ∈ M
    rw [eO]
    refine retained_near ret hl ht apart j hq (by rw [cq]; linarith) (by rw [cq]; linarith) ?_
    rw [← eO, hj]
    have r : fullHorizontalRadius (A.fullPole i).val (fullPlace hc hc1 (A.fullPole i).val (articlePregluingVerticalGraphPoint f (x.re, x.im))) = ‖x‖ := by
      have k := full_centreRadius A hc hc1 i f (x.re, x.im)
      rw [flatRadius_complex] at k
      exact k
    change _ ≤ fullHorizontalRadius (A.fullPole i).val _
    rw [r]
    exact hx


end Steklov.Realization.Nonlinear
