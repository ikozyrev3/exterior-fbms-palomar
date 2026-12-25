module

public import SteklovLean.Realization.Nonlinear.CutSides

@[expose] public section

/-! **The equation of a sheet in the chart of a half cut.** `cutPoint c θ R (ρ, φ)` is the point of the sheet with the coordinates `(ρ, φ)` at the cut; the glued chart of the sheet becomes the collar chart, and the operator is the same in both charts. -/
noncomputable section
open scoped ContDiff
open Set Filter Topology Metric
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Jets Analytic.Collar
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.FreeBoundary
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
local instance localInstance_89659e1a_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ

/-- The point of the sheet with the coordinates `(ρ, φ)` at the half cut. -/
def cutPoint (c θ R : ℝ) (x : Pl) : Pl := Analytic.Collar.markPoint c θ (polarPoint R x)

theorem polarPoint_contDiff (R : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (polarPoint R) := contDiff_const.mul ((Complex.contDiff_exp (𝕜 := ℝ)).comp Jets.planeC.contDiff)

theorem cutPoint_contDiff (c θ R : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (cutPoint c θ R) :=
  (contDiff_const.add ((Complex.reCLM.contDiff.comp (polarPoint_contDiff R)).div_const c)).prodMk (contDiff_const.add ((Complex.imCLM.contDiff.comp (polarPoint_contDiff R)).div_const c))

theorem cutPoint_jacobian {c R : ℝ} (hc : c ≠ 0) (hR : 0 < R) (θ : ℝ) (x : Pl) : planeJac (cutPoint c θ R) x ≠ 0 := by
  have h := polarPoint_hasFDerivAt R x
  have h1 := ((Complex.reCLM.hasFDerivAt.comp x h).const_smul c⁻¹).const_add (Real.artanh c)
  have h2 := ((Complex.imCLM.hasFDerivAt.comp x h).const_smul c⁻¹).const_add θ
  have d := ((h1.prodMk h2).congr_of_eventuallyEq (f₁ := cutPoint c θ R) (Eventually.of_forall fun z => Prod.ext (by simp [cutPoint, Analytic.Collar.markPoint, div_eq_inv_mul]) (by simp [cutPoint, Analytic.Collar.markPoint, div_eq_inv_mul]))).fderiv
  have e : planeJac (cutPoint c θ R) x = c⁻¹ ^ 2 * Complex.normSq (polarPoint R x) := by
    rw [planeJac, d, Complex.normSq_apply]
    simp [Jets.planeC_apply]
    ring
  rw [e]
  have n : 0 < ‖polarPoint R x‖ := by rw [norm_polarPoint hR]; positivity
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hc)) (Complex.normSq_pos.mpr (norm_pos_iff.mp n)).ne'

theorem centreCoord_cutPoint {c R : ℝ} (hc : 0 < c) (hR : 0 < R) (θ : ℝ) {x : Pl} (h : R * Real.exp x.1 < c * Real.pi) : centreCoord (Real.artanh c) θ c (cutPoint c θ R x) = polarPoint R x := by
  have k : |(polarPoint R x).im / c| < Real.pi := by
    rw [abs_div, abs_of_pos hc, div_lt_iff₀ hc]
    exact (Complex.abs_im_le_norm _).trans_lt (by rw [norm_polarPoint hR]; linarith)
  have w : wrap ((polarPoint R x).im / c) = (polarPoint R x).im / c := by
    have r : round ((polarPoint R x).im / c / (2 * Real.pi)) = 0 := by
      rw [round_eq_zero_iff]
      have hp := Real.pi_pos
      rw [abs_lt] at k
      constructor
      · rw [le_div_iff₀ (by positivity)]; linarith [k.1]
      · rw [div_lt_iff₀ (by positivity)]; linarith [k.2]
    rw [wrap, r]; simp
  apply Complex.ext
  · change c * (Real.artanh c + (polarPoint R x).re / c - Real.artanh c) = _
    field_simp; ring
  · change c * wrap (θ + (polarPoint R x).im / c - θ) = _
    rw [add_sub_cancel_left, w]
    field_simp

/-- **The glued chart of a sheet at the cut is the collar chart.** -/
theorem gluedChart_cutPoint {J : Type} [Fintype J] {R : ℝ} {t θ l : J → ℝ} {O : Pl → ExteriorAmbient} {Z : J → ℂ → ExteriorAmbient} (hv : CentresApart R t θ l) {c : ℝ} (hc : 0 < c) (hR : 0 < R) (hRc : 37 / 20 * R ≤ c * Real.pi) {j : J}
    (ht : t j = Real.artanh c) (hl : l j = c) {x : Pl} (hx : Real.exp x.1 < 37 / 20) : gluedChart R t θ l O Z (cutPoint c (θ j) R x) = cutChart R (Z j) x := by
  have e : centreCoord (t j) (θ j) (l j) (cutPoint c (θ j) R x) = polarPoint R x := by
    rw [ht, hl]; exact centreCoord_cutPoint hc hR (θ j) (by nlinarith)
  rw [gluedChart_near hv (j := j) (by rw [e, norm_polarPoint hR]; nlinarith), e]
  rfl


end Steklov.Realization.Nonlinear
