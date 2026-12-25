module

public import Mathlib
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Topology.Order.Filter
public import SteklovLean.Realization.Analytic.FilledDoublingGlobalDriftBound
public import SteklovLean.Realization.Analytic.QuotientPeriodizedNativeMass

@[expose] public section

/-! For lem:sheet: a source on the sheet vanishing at distance at most `r₀` from the centres is a source on the filled sheet
for lem:filled, with norm at most a constant times `M/r₀²`. -/

noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter
local instance localInstance_48e37822_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The factor `e^{δt} e^{w(t)}` between the source of the flat equation and the source of lem:filled. -/
def farFactor (d δ t : ℝ) : ℝ := Real.exp (δ * t + filledDoublingGlobalLogWeight d t)

section
variable {d δ : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1 / 2)
include hd0 hd

theorem exp_logWeight_le {t : ℝ} (ht : filledDoublingA d ≤ t) : Real.exp (filledDoublingGlobalLogWeight d t) ≤ 3 := by
  have h := (filledNativeToCylinderFactor_bounds hd0 hd ht).2
  unfold filledNativeToCylinderFactor at h
  rw [mul_comm 3] at h
  exact le_of_mul_le_mul_left h (pow_pos (filledDoublingScale_pos_all hd0 hd t) 2)

theorem articleOmegaLogProfileBound_one_nonneg : 0 ≤ articleOmegaLogProfileBound 1 :=
  (abs_nonneg _).trans (abs_deriv_filledDoublingGlobalLogWeight_le hd0 hd (le_refl (filledDoublingA d)))

theorem logWeight_lipschitz {s t : ℝ} (hs : filledDoublingA d ≤ s) (ht : filledDoublingA d ≤ t) :
    |filledDoublingGlobalLogWeight d s - filledDoublingGlobalLogWeight d t| ≤ articleOmegaLogProfileBound 1 * |s - t| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := filledDoublingGlobalLogWeight d)
    (s := Ici (filledDoublingA d)) (C := articleOmegaLogProfileBound 1)
    (fun x _ => ((contDiff_filledDoublingGlobalLogWeight hd0 hd).differentiable (by simp)).differentiableAt)
    (fun x hx => by rw [Real.norm_eq_abs]; exact abs_deriv_filledDoublingGlobalLogWeight_le hd0 hd hx) (convex_Ici _) ht hs
  simpa only [Real.norm_eq_abs] using h

/-- `|E(s) - E(t)| ≤ K |s - t| E(t)` for `|s - t| ≤ 1`. -/
theorem farFactor_sub_le (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) {s t : ℝ} (hs : filledDoublingA d ≤ s) (ht : filledDoublingA d ≤ t)
    (hst : |s - t| ≤ 1) : |farFactor d δ s - farFactor d δ t| ≤
      ((1 + articleOmegaLogProfileBound 1) * Real.exp (1 + articleOmegaLogProfileBound 1)) * |s - t| * farFactor d δ t := by
  have hW := articleOmegaLogProfileBound_one_nonneg hd0 hd
  set W := 1 + articleOmegaLogProfileBound 1 with hWd
  set x := (δ * s + filledDoublingGlobalLogWeight d s) - (δ * t + filledDoublingGlobalLogWeight d t) with hx
  have h1 : |x| ≤ W * |s - t| := by
    have e : x = δ * (s - t) + (filledDoublingGlobalLogWeight d s - filledDoublingGlobalLogWeight d t) := by rw [hx]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hδ, hWd, add_mul, one_mul]
    exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) hδ1) (logWeight_lipschitz hd0 hd hs ht)
  have hW0 : 0 ≤ W := by positivity
  have h2 : |x| ≤ W := h1.trans (mul_le_of_le_one_right hW0 hst)
  have h3 : |Real.exp x - 1| ≤ |x| * Real.exp |x| := by
    rcases le_or_gt 0 x with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (by linarith [Real.add_one_le_exp x])]
      have h5 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h5
      linarith
    · have h5 : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr h.le
      rw [abs_of_neg h, abs_of_nonpos (by linarith)]
      have h6 := Real.add_one_le_exp x
      have h7 : 1 ≤ Real.exp (-x) := Real.one_le_exp (by linarith)
      nlinarith
  have e : farFactor d δ s - farFactor d δ t = farFactor d δ t * (Real.exp x - 1) := by
    unfold farFactor
    rw [mul_sub, ← Real.exp_add, mul_one, hx]
    congr 2
    ring
  have hE : 0 < farFactor d δ t := Real.exp_pos _
  rw [e, abs_mul, abs_of_pos hE]
  have h4 : |x| * Real.exp |x| ≤ W * |s - t| * Real.exp W :=
    mul_le_mul h1 (Real.exp_le_exp.mpr h2) (Real.exp_pos _).le (by positivity)
  calc _ ≤ farFactor d δ t * (W * |s - t| * Real.exp W) := mul_le_mul_of_nonneg_left (h3.trans h4) hE.le
    _ = _ := by ring

end


end Steklov.Realization.Analytic
