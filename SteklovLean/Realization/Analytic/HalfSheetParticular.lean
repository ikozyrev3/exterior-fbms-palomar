module

public import SteklovLean.Realization.Analytic.SheetSourceFar

@[expose] public section

/-! **lem:sheet, particular solutions, for a sheet all of whose holes are half holes**: every source on the sheet has a
particular solution with small traces. -/

noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter
local instance localInstance_903494d2_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩


section
variable {a c r0 : ℝ} (hr0 : 0 < r0)
include hr0


end

/-- `(λ(a)/λ(t))²`. -/
def scaleRatio (d t : ℝ) : ℝ := (filledDoublingScale d (filledDoublingA d) / filledDoublingScale d t) ^ 2

section
variable {d : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1 / 2)
include hd0 hd

theorem scaleRatio_eq (t : ℝ) : scaleRatio d t = (Real.cosh (filledDoublingA d) / Real.cosh t) ^ 2 := by
  have hw : filledDoublingWaist d ≠ 0 := (filledDoublingWaist_pos hd0 hd).ne'
  change (filledDoublingWaist d * Real.cosh (filledDoublingA d) / (filledDoublingWaist d * Real.cosh t)) ^ 2 = _
  rw [mul_div_mul_left _ _ hw]

theorem scaleRatio_mem {t : ℝ} (ht : filledDoublingA d ≤ t) : 0 ≤ scaleRatio d t ∧ scaleRatio d t ≤ 1 := by
  refine ⟨sq_nonneg _, ?_⟩
  rw [scaleRatio_eq hd0 hd]
  have ha := filledDoublingA_nonneg hd
  refine pow_le_one₀ (by positivity) ((div_le_one (Real.cosh_pos t)).mpr ?_)
  rw [Real.cosh_le_cosh, abs_of_nonneg ha, abs_of_nonneg (ha.trans ht)]
  exact ht

theorem scaleRatio_lipschitz {s t : ℝ} (hs : filledDoublingA d ≤ s) (ht : filledDoublingA d ≤ t) :
    |scaleRatio d s - scaleRatio d t| ≤ 2 * |s - t| := by
  have ha := filledDoublingA_nonneg hd
  have hder (x : ℝ) : HasDerivAt (scaleRatio d) (-2 * scaleRatio d x * (Real.sinh x / Real.cosh x)) x := by
    have hc := (Real.cosh_pos x).ne'
    have h := (((hasDerivAt_const x (Real.cosh (filledDoublingA d))).div (Real.hasDerivAt_cosh x) hc).pow 2)
    rw [show scaleRatio d = fun t => (Real.cosh (filledDoublingA d) / Real.cosh t) ^ 2 from funext (scaleRatio_eq hd0 hd)]
    refine h.congr_deriv ?_
    simp only [Pi.div_apply, show (2 - 1 : ℕ) = 1 from rfl, pow_one]
    push_cast
    field_simp
    ring
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := scaleRatio d) (s := Ici (filledDoublingA d)) (C := 2)
    (fun x _ => (hder x).hasDerivWithinAt) (fun x hx => ?_) (convex_Ici _) ht hs
  · simpa only [Real.norm_eq_abs] using h
  · have hx0 : 0 ≤ x := ha.trans hx
    have h1 := scaleRatio_mem hd0 hd hx
    have h2 : 0 ≤ Real.sinh x / Real.cosh x := div_nonneg (Real.sinh_nonneg_iff.mpr hx0) (Real.cosh_pos x).le
    have h3 : Real.sinh x / Real.cosh x ≤ 1 := (div_le_one (Real.cosh_pos x)).mpr (Real.sinh_lt_cosh x).le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h1.1, abs_of_nonneg h2]
    have h4 := mul_le_mul h1.2 h3 h2 zero_le_one
    norm_num
    linarith

end


/-- The source of the part away from the holes. -/
theorem far_source_scalar {d δ t x : ℝ} (hl : 0 < filledDoublingScale d t) :
    (filledDoublingScale d t) ^ 2 * (Real.exp (-δ * t) * (farFactor d δ t * x) / filledNativeToCylinderFactor d t) = x := by
  have e : Real.exp (-δ * t) * farFactor d δ t = Real.exp (filledDoublingGlobalLogWeight d t) := by
    unfold farFactor
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← mul_assoc, e]
  unfold filledNativeToCylinderFactor
  have he := (Real.exp_pos (filledDoublingGlobalLogWeight d t)).ne'
  field_simp


end Steklov.Realization.Analytic
