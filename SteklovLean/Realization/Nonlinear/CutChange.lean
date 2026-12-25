module

public import SteklovLean.Realization.Nonlinear.CutTransition

@[expose] public section

/-! **The coordinate change from the sheet to the neck at a half cut.** Near a half cut the neck and the collar chart are graphs of one function over the plane of the chart of the centre (`HalfCutGraph`). The projection to this plane is smooth, and
the coordinates `(σ, φ)` of the neck are smooth functions of the point of the plane. Hence there is a map `g` with `N (g x) = Z (R e^{ρ + iφ})`, as smooth as `Z`, which maps the cut `ρ = 0` to the end `σ = ±S` by the identity in `φ`. -/
noncomputable section
open scoped ContDiff
open Set Filter Topology Function
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Interface Analytic.Neck Analytic.Jets Analytic.Collar
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
local instance localInstance_ccc738ed_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ

/-- The coordinates `(σ, φ)`, on the end `s`, of a point of the plane. -/
def ringInverse (a s : ℝ) (w : ℂ) : Pl := (s * Real.arcosh (‖w‖ / a), w.arg)

theorem ringC_ringInverse {a s : ℝ} (ha : 0 < a) (hs : |s| = 1) {w : ℂ} (hw : a ≤ ‖w‖) : ringC a (ringInverse a s w) = w := by
  have h1 : 1 ≤ ‖w‖ / a := (one_le_div ha).mpr hw
  have h2 : Real.cosh (s * Real.arcosh (‖w‖ / a)) = ‖w‖ / a := by
    rw [← Real.cosh_abs, abs_mul, hs, one_mul, Real.cosh_abs, Real.cosh_arcosh h1]
  rw [ringC_eq]
  simp only [ringInverse]
  rw [h2, mul_div_cancel₀ _ ha.ne']
  exact_mod_cast Complex.norm_mul_cos_add_sin_mul_I w

theorem ringInverse_cut {a s S R φ : ℝ} (ha : 0 < a) (hS : 0 ≤ S) (hR : a * Real.cosh S = R) (hφ : |φ| ≤ Real.pi / 2) : ringInverse a s ((R : ℂ) * Complex.exp (Jets.planeC (0, φ))) = (s * S, φ) := by
  have R0 : 0 < R := hR ▸ mul_pos ha (Real.cosh_pos S)
  have e : Jets.planeC (0, φ) = (φ : ℂ) * Complex.I := by apply Complex.ext <;> simp [Jets.planeC_apply]
  have hp := Real.pi_pos
  unfold ringInverse
  rw [e]
  apply Prod.ext
  · change s * Real.arcosh (‖(R : ℂ) * Complex.exp (φ * Complex.I)‖ / a) = s * S
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg R0.le, ← hR, mul_div_cancel_left₀ _ ha.ne', Real.arcosh_cosh hS]
  · change ((R : ℂ) * Complex.exp (φ * Complex.I)).arg = φ
    rw [Complex.exp_mul_I]
    exact Complex.arg_mul_cos_add_sin_mul_I R0 ⟨by linarith [(abs_le.mp hφ).1], by linarith [(abs_le.mp hφ).2]⟩

theorem ringInverse_contDiffAt {a s : ℝ} (ha : 0 < a) {w : ℂ} (hw : a < ‖w‖) (hs : w ∈ Complex.slitPlane) {n : ℕ∞} : ContDiffAt ℝ n (ringInverse a s) w := by
  have w0 : w ≠ 0 := norm_pos_iff.mp (ha.trans hw)
  have h1 : ContDiffAt ℝ n (fun w : ℂ => ‖w‖ / a) w := (contDiffAt_norm ℝ w0).div_const a
  have h2 : ContDiffAt ℝ n (fun w : ℂ => Real.arcosh (‖w‖ / a)) w := ContDiffAt.comp (g := Real.arcosh) (f := fun w : ℂ => ‖w‖ / a) w (Real.contDiffAt_arcosh (show 1 < ‖w‖ / a from (one_lt_div ha).mpr hw)) h1
  have h3 : ContDiffAt ℝ n (fun w : ℂ => w.arg) w := by
    have h := Complex.imCLM.contDiff.contDiffAt.comp w ((Complex.contDiffAt_log (n := n) hs).restrict_scalars ℝ)
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun z => (Complex.log_im z).symm)
  exact (contDiffAt_const.mul h2).prodMk h3

/-- The projection to the plane of the chart of a half centre, with values in `ℂ`. -/
def planeProj : ExteriorAmbient → ℂ := fun X => (chartSplit (sphereChartInverse X)).1

/-- **The coordinate change** from the chart `(ρ, φ)` of the collar to the coordinates of the neck. -/
def cutChange (L : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) (a s R : ℝ) (Z : ℂ → ExteriorAmbient) (x : Pl) : Pl := ringInverse a s (planeProj (L.symm (cutChart R Z x)))

/-- **The coordinate change at a half cut.** It exists on the two-sided strip `|φ| ≤ π/2` near the cut. -/
theorem HalfCutGraph.change {N : Pl → ExteriorAmbient} {Z : ℂ → ExteriorAmbient} {a S s ρ₀ ε : ℝ} {f : Pl → ℝ} {Ψ : ℂ → ℂ} (L : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient)
    (h : HalfCutGraph N Z a S s ρ₀ ε (fun x => L (sphereChart (articlePregluingVerticalGraphPoint f (x.re, x.im)))) Ψ) (ha : 0 < a) (hS : 0 < S) (hs : |s| = 1) (hρ : 0 < ρ₀)
    (hcut : a * Real.cosh S = 5 / 2 * ρ₀) (small : 7 / 4 * (5 / 2 * ρ₀) + ε < 1) (hε : 0 ≤ ε) {n : ℕ∞} {φ : ℝ} (hφ : |φ| ≤ Real.pi / 2)
    (hZ : ContDiffWithinAt ℝ n (cutChart (5 / 2 * ρ₀) Z) {x | |x.2| ≤ Real.pi / 2} (0, φ)) :
    let g := cutChange L a s (5 / 2 * ρ₀) Z
    planeProj (L.symm (cutChart (5 / 2 * ρ₀) Z (0, φ))) = ((5 / 2 * ρ₀ : ℝ) : ℂ) * Complex.exp (Jets.planeC (0, φ)) ∧ g (0, φ) = (s * S, φ) ∧ ContDiffWithinAt ℝ n g {x | |x.2| ≤ Real.pi / 2} (0, φ) ∧
      ∀ᶠ x in 𝓝[{x | |x.2| ≤ Real.pi / 2}] ((0, φ) : Pl), |(g x).2| ≤ Real.pi / 2 ∧ N (g x) = cutChart (5 / 2 * ρ₀) Z x := by
  set R := 5 / 2 * ρ₀ with hRd
  have hR : 0 < R := by positivity
  have hp := Real.pi_pos
  let y : Pl → ℂ := fun x => (R : ℂ) * Complex.exp (Jets.planeC x)
  let P : ExteriorAmbient → ℂ := fun X => planeProj (L.symm X)
  have ny (x : Pl) : ‖y x‖ = R * Real.exp x.1 := by
    change ‖(R : ℂ) * Complex.exp (Jets.planeC x)‖ = _
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg hR.le]
    simp [Jets.planeC_apply]
  have sy {x : Pl} (hx : |x.2| ≤ Real.pi / 2) : y x ∈ side true := by
    have e : (y x).re = R * (Real.exp x.1 * Real.cos x.2) := by simp [y, Jets.planeC_apply, Complex.exp_re]
    change 0 ≤ (y x).re
    rw [e]
    exact mul_nonneg hR.le (mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (abs_le.mp hx).1 (abs_le.mp hx).2))
  have first (x : ℂ) : (articlePregluingVerticalGraphPoint f (x.re, x.im)).ofLp 0 = x.re := by simp [articlePregluingVerticalGraphPoint]
  have proj {x : ℂ} (hx : ‖x‖ < 1) : P (L (sphereChart (articlePregluingVerticalGraphPoint f (x.re, x.im)))) = x := by
    have lt : (articlePregluingVerticalGraphPoint f (x.re, x.im)).ofLp 0 < 1 := by rw [first]; exact (Complex.re_le_norm x).trans_lt hx
    change (⟨(chartPlane (L.symm _)).1, (chartPlane (L.symm _)).2⟩ : ℂ) = x
    rw [L.symm_apply_apply, (chartPlane_chart lt).1, articlePregluingVerticalGraphProjection_point]
  intro g
  have n0 : ‖y (0, φ)‖ = R := by rw [ny]; simp
  have R1 : R < 1 := by nlinarith
  have z0 : cutChart R Z (0, φ) = L (sphereChart (articlePregluingVerticalGraphPoint f ((y (0, φ)).re, (y (0, φ)).im))) := h.cut _ (sy hφ) n0
  have p0 : P (cutChart R Z (0, φ)) = y (0, φ) := by rw [z0]; exact proj (n0.trans_lt R1)
  have aR : a < R := by rw [← hcut]; exact lt_mul_of_one_lt_right ha (Real.one_lt_cosh.mpr hS.ne')
  have slit : y (0, φ) ∈ Complex.slitPlane := by
    have e1 : (y (0, φ)).re = R * Real.cos φ := by simp [y, Jets.planeC_apply, Complex.exp_re]
    have e2 : (y (0, φ)).im = R * Real.sin φ := by simp [y, Jets.planeC_apply, Complex.exp_im]
    have c0 := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (abs_le.mp hφ).1 (abs_le.mp hφ).2
    rcases c0.lt_or_eq with c | c
    · exact Or.inl (by rw [e1]; positivity)
    · refine Or.inr ?_
      rw [e2]
      refine mul_ne_zero hR.ne' fun z => ?_
      have := Real.sin_sq_add_cos_sq φ
      rw [z, ← c] at this
      norm_num at this
  have cP : ContDiffAt ℝ n P (cutChart R Z (0, φ)) := by
    have lt : (articlePregluingVerticalGraphPoint f ((y (0, φ)).re, (y (0, φ)).im)).ofLp 0 < 1 := by rw [first]; exact (Complex.re_le_norm _).trans_lt (n0.trans_lt R1)
    have c := ((chartPlane_chart lt).2.of_le (show (n : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top))
    have c' : ContDiffAt ℝ n (fun X => chartPlane (L.symm X)) (cutChart R Z (0, φ)) := by
      refine ContDiffAt.comp (g := chartPlane) _ ?_ L.symm.contDiff.contDiffAt
      rw [z0, L.symm_apply_apply]
      exact c
    exact Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp _ c'
  have cw : ContDiffWithinAt ℝ n (fun x => P (cutChart R Z x)) {x | |x.2| ≤ Real.pi / 2} (0, φ) := cP.comp_contDiffWithinAt _ hZ
  have g0 : g (0, φ) = (s * S, φ) := by
    change ringInverse a s (P (cutChart R Z (0, φ))) = _
    rw [p0]
    exact ringInverse_cut ha hS.le hcut hφ
  have cg : ContDiffWithinAt ℝ n g {x | |x.2| ≤ Real.pi / 2} (0, φ) := by
    refine ContDiffAt.comp_contDiffWithinAt (g := ringInverse a s) _ ?_ cw
    change ContDiffAt ℝ n (ringInverse a s) (P (cutChart R Z (0, φ)))
    rw [p0]
    exact ringInverse_contDiffAt ha (by rw [n0]; exact aR) slit
  refine ⟨p0, g0, cg, ?_⟩
  have near1 : ∀ᶠ x : Pl in 𝓝 (0, φ), 3 / 4 * R < ‖y x‖ ∧ ‖y x‖ < 7 / 4 * R := by
    have c : ContinuousAt (fun x : Pl => R * Real.exp x.1) (0, φ) := by fun_prop
    filter_upwards [c.eventually (lt_mem_nhds (show 3 / 4 * R < R * Real.exp ((0, φ) : Pl).1 by simp; linarith)), c.eventually (gt_mem_nhds (show R * Real.exp ((0, φ) : Pl).1 < 7 / 4 * R by simp; linarith))] with x h1 h2
    rw [ny]
    exact ⟨h1, h2⟩
  have nw : Tendsto (fun x => ‖P (cutChart R Z x)‖) (𝓝[{x | |x.2| ≤ Real.pi / 2}] ((0, φ) : Pl)) (𝓝 R) := by
    have := cw.continuousWithinAt.norm.tendsto
    rwa [p0, n0] at this
  have ng : Tendsto (fun x => s * (g x).1) (𝓝[{x | |x.2| ≤ Real.pi / 2}] ((0, φ) : Pl)) (𝓝 S) := by
    have := (cg.continuousWithinAt.fst.const_mul s).tendsto
    rwa [g0, ← mul_assoc, show s * s = 1 by rw [← sq, ← sq_abs, hs, one_pow], one_mul] at this
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds near1, nw.eventually (lt_mem_nhds aR), nw.eventually (lt_mem_nhds (show 2 * ρ₀ < R by linarith)), nw.eventually (gt_mem_nhds (show R < 4 * ρ₀ by linarith)),
    ng.eventually (lt_mem_nhds (show max 0 (S - 1 / 2) < S from max_lt hS (by linarith)))] with x hx h1 h2 h3 h4 h5
  obtain ⟨m1, m2, m3⟩ := h.collar (y x) (sy hx) h1.1 h1.2
  have lt1 : ‖Ψ (y x)‖ < 1 := by
    have := norm_le_norm_add_norm_sub' (Ψ (y x)) (y x)
    linarith [h1.2]
  have pw : P (cutChart R Z x) = Ψ (y x) := by
    change P (Z (y x)) = _
    rw [m3]
    exact proj lt1
  have r1 : ringC a (g x) = Ψ (y x) := (ringC_ringInverse ha hs h2.le).trans pw
  have r2 : |(g x).2| ≤ Real.pi / 2 := by
    change |(P (cutChart R Z x)).arg| ≤ _
    rw [pw]
    exact Complex.abs_arg_le_pi_div_two_iff.mpr m1
  have r3 : a * Real.cosh (g x).1 = ‖P (cutChart R Z x)‖ := by rw [← norm_ringC ha, r1, pw]
  refine ⟨r2, ?_⟩
  rw [h.neck (g x) (lt_of_le_of_lt (le_max_left _ _) h5) ?_ r2 (by rw [r3]; exact h3.le) (by rw [r3]; exact h4), r1]
  · exact m3.symm
  · calc S - 1 / 2 ≤ s * (g x).1 := (le_max_right _ _).trans h5.le
      _ ≤ |s * (g x).1| := le_abs_self _
      _ = |(g x).1| := by rw [abs_mul, hs, one_mul]


end Steklov.Realization.Nonlinear
