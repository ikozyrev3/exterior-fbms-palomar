module

public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic

@[expose] public section

/-! # An explicit scalar derivative interpolation bound
A mean-value point controls the derivative by the height difference. A bound
on the second derivative transports that control to every point of the interval.
-/

noncomputable section
namespace Steklov.Realization.Analytic.Neck

theorem interval_deriv_interpolation {a b U V : ℝ} {u : ℝ → ℝ}
    (hab : a < b) (hV : 0 ≤ V) (hu : ContDiff ℝ 2 u)
    (h0 : ∀ t ∈ Set.Icc a b, |u t| ≤ U)
    (h2 : ∀ t ∈ Set.Icc a b, |deriv (deriv u) t| ≤ V)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    |deriv u x| ≤ 2 * U / (b - a) + V * (b - a) := by
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope u hab hu.continuous.continuousOn
    (hu.differentiable (by norm_num)).differentiableOn
  have hc' : c ∈ Set.Icc a b := ⟨hc.1.le, hc.2.le⟩
  have hdiff : |u b - u a| ≤ 2 * U := by
    have htri := abs_sub (u b) (u a)
    linarith [h0 a ⟨le_rfl, hab.le⟩, h0 b ⟨hab.le, le_rfl⟩]
  have hmid : |deriv u c| ≤ 2 * U / (b - a) := by
    rw [hslope, abs_div, abs_of_pos (sub_pos.mpr hab)]
    exact div_le_div_of_nonneg_right hdiff (sub_pos.mpr hab).le
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t (_ : t ∈ Set.Icc a b) => hu.differentiable_deriv_two t) h2
    (convex_Icc a b) hc' hx
  have hd : |x - c| ≤ b - a := abs_le.mpr ⟨by linarith [hx.1, hc.2], by linarith [hx.2, hc.1]⟩
  have hdist := mul_le_mul_of_nonneg_left hd hV
  have htri : |deriv u x| ≤ |deriv u x - deriv u c| + |deriv u c| := by
    simpa using abs_add_le (deriv u x - deriv u c) (deriv u c)
  simp only [Real.norm_eq_abs] at hmv
  linarith

/-- Every point of [-S,S] lies in a length-h subinterval of the neck. -/
theorem exists_neck_subinterval {S h t : ℝ} (hh : 0 < h) (hlen : h ≤ 2 * S)
    (ht : t ∈ Set.Icc (-S) S) :
    ∃ a : ℝ, -S ≤ a ∧ a + h ≤ S ∧ t ∈ Set.Icc a (a + h) := by
  refine ⟨max (-S) (t - h), le_max_left _ _, ?_, ?_⟩
  · have ha : max (-S) (t - h) ≤ S - h := max_le (by linarith) (by linarith [ht.2])
    linarith
  · refine ⟨max_le ht.1 (by linarith), ?_⟩
    have ha := le_max_right (-S) (t - h)
    linarith

end Steklov.Realization.Analytic.Neck
