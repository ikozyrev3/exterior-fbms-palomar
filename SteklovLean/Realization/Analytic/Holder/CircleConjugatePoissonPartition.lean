module

public import SteklovLean.Realization.Analytic.Holder.CircleConjugatePoissonFarIntegral
public import SteklovLean.Realization.Analytic.Holder.CircleConjugatePoissonShiftedNear

@[expose] public section

/-! # Exact partitions and shifted representations of the original operator
The center-change correction is retained explicitly; kernel-difference
estimates alone do not bound the whole operator difference.
-/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
open Set MeasureTheory
local instance localInstance_68fd2278_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem intervalIntegrable_conjugate_centered_all {α : ℝ≥0} (hα : 0 < (α : ℝ))
    (q : Source (AddCircle (2 * Real.pi)) α) (p : Ioi (0 : ℝ) × AddCircle (2 * Real.pi)) (a b : ℝ) :
    IntervalIntegrable (conjugateCenteredIntegrand q p) volume a b := by
  have hp : Function.Periodic (conjugateCenteredIntegrand q p) (2 * Real.pi) := by
    intro x
    unfold conjugateCenteredIntegrand
    rw [AddCircle.coe_add_period]
  have hi : IntervalIntegrable (conjugateCenteredIntegrand q p) volume (-Real.pi) (-Real.pi + 2 * Real.pi) := by
    simpa only [show -Real.pi + 2 * Real.pi = Real.pi by ring] using
      intervalIntegrable_conjugateCenteredIntegrand hα q p
  exact hp.intervalIntegrable (by positivity) hi a b

theorem intervalIntegrable_shifted_conjugate_centered_all {α : ℝ≥0} (hα : 0 < (α : ℝ))
    (q : Source (AddCircle (2 * Real.pi)) α) (p : Ioi (0 : ℝ) × AddCircle (2 * Real.pi)) (h a b : ℝ) :
    IntervalIntegrable (shiftedConjugateCenteredIntegrand q p h) volume a b := by
  have he : shiftedConjugateCenteredIntegrand q p h =
      (fun x : ℝ => conjugateCenteredIntegrand q (p.1, p.2-(h : AddCircle (2 * Real.pi))) (x-h)) := by
    funext x
    exact shiftedConjugateCenteredIntegrand_eq_translate q p h x
  rw [he]
  simpa only [sub_add_cancel] using!
    (intervalIntegrable_conjugate_centered_all hα q (p.1, p.2-(h : AddCircle (2 * Real.pi))) (a-h) (b-h)).comp_sub_right h

theorem circleConjugatePoissonClosed_shifted_representation {α : ℝ≥0} (hα : 0 < (α : ℝ))
    (q : Source (AddCircle (2 * Real.pi)) α) (p : Ioi (0 : ℝ) × AddCircle (2 * Real.pi)) (h : ℝ) :
    circleConjugatePoissonClosed hα q (p.1, p.2-(h : AddCircle (2 * Real.pi))) =
      (2 * Real.pi)⁻¹ * ∫ x in (-Real.pi)..Real.pi, shiftedConjugateCenteredIntegrand q p h x := by
  let A : AddCircle (2 * Real.pi) → ℝ := fun y => circleConjugatePoissonKernel p.1.val y *
    (values q ((p.2-(h : AddCircle (2 * Real.pi)))-y) - values q (p.2-(h : AddCircle (2 * Real.pi))))
  let B : AddCircle (2 * Real.pi) → ℝ := fun y => circleConjugatePoissonKernel p.1.val (y-(h : AddCircle (2 * Real.pi))) *
    (values q (p.2-y) - values q (p.2-(h : AddCircle (2 * Real.pi))))
  have he (y : AddCircle (2 * Real.pi)) : A (y-(h : AddCircle (2 * Real.pi))) = B y := by
    dsimp only [A, B]
    have hg : (p.2-(h : AddCircle (2 * Real.pi)))-(y-(h : AddCircle (2 * Real.pi))) = p.2-y := by abel
    rw [hg]
  have htrans := integral_sub_right_eq_self (μ := AddCircle.haarAddCircle) A (h : AddCircle (2 * Real.pi))
  simp_rw [he] at htrans
  calc
    _ = ∫ y, A y ∂AddCircle.haarAddCircle := (normalized_circle_integral_eq_centered_interval A).symm
    _ = ∫ y, B y ∂AddCircle.haarAddCircle := htrans.symm
    _ = _ := by
      rw [normalized_circle_integral_eq_centered_interval B]
      congr 1

/-- The correction from changing the subtraction center is explicit. -/
theorem shifted_conjugate_difference_split {α : ℝ≥0}
    (q : Source (AddCircle (2 * Real.pi)) α) (p : Ioi (0 : ℝ) × AddCircle (2 * Real.pi)) (h x : ℝ) :
    shiftedConjugateCenteredIntegrand q p h x - conjugateCenteredIntegrand q p x =
      conjugateFarIntegrand q p.1.val (-h) p.2 x +
        circleConjugatePoissonKernel p.1.val ((x-h : ℝ) : AddCircle (2 * Real.pi)) *
          (values q p.2 - values q (p.2-(h : AddCircle (2 * Real.pi)))) := by
  unfold shiftedConjugateCenteredIntegrand conjugateCenteredIntegrand conjugateFarIntegrand
  simp only [sub_eq_add_neg]
  ring

theorem integral_three_parts {F : ℝ → ℝ} (hi : IntervalIntegrable F volume (-Real.pi) Real.pi)
    {δ : ℝ} (hδ : 0 < δ) (hδπ : δ ≤ Real.pi) :
    (∫ x in (-Real.pi)..Real.pi, F x) =
      (∫ x in (-Real.pi)..(-δ), F x) + (∫ x in (-δ)..δ, F x) + (∫ x in δ..Real.pi, F x) := by
  have hl : IntervalIntegrable F volume (-Real.pi) (-δ) := hi.mono_set (by
    intro x hx; rw [uIcc_of_le (by linarith)] at hx; rw [uIcc_of_le (by linarith [Real.pi_pos])]; exact ⟨hx.1, by linarith [hx.2]⟩)
  have hm : IntervalIntegrable F volume (-δ) δ := hi.mono_set (by
    intro x hx; rw [uIcc_of_le (by linarith)] at hx; rw [uIcc_of_le (by linarith [Real.pi_pos])]; exact ⟨by linarith [hx.1], hx.2.trans hδπ⟩)
  have hr : IntervalIntegrable F volume δ Real.pi := hi.mono_set (by
    intro x hx; rw [uIcc_of_le hδπ] at hx; rw [uIcc_of_le (by linarith [Real.pi_pos])]; exact ⟨by linarith [hx.1], hx.2⟩)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hl.trans hm) hr,
    ← intervalIntegral.integral_add_adjacent_intervals hl hm]

theorem circleConjugatePoissonClosed_difference_partition {α : ℝ≥0} (hα : 0 < (α : ℝ))
    (q : Source (AddCircle (2 * Real.pi)) α) (p : Ioi (0 : ℝ) × AddCircle (2 * Real.pi))
    (h : ℝ) {δ : ℝ} (hδ : 0 < δ) (hδπ : δ ≤ Real.pi) :
    circleConjugatePoissonClosed hα q (p.1, p.2-(h : AddCircle (2 * Real.pi))) -
      circleConjugatePoissonClosed hα q p = (2 * Real.pi)⁻¹ *
      ((∫ x in (-Real.pi)..(-δ), shiftedConjugateCenteredIntegrand q p h x - conjugateCenteredIntegrand q p x) +
       (∫ x in (-δ)..δ, shiftedConjugateCenteredIntegrand q p h x - conjugateCenteredIntegrand q p x) +
       (∫ x in δ..Real.pi, shiftedConjugateCenteredIntegrand q p h x - conjugateCenteredIntegrand q p x)) := by
  rw [circleConjugatePoissonClosed_shifted_representation]
  change (2 * Real.pi)⁻¹ * (∫ x in (-Real.pi)..Real.pi, shiftedConjugateCenteredIntegrand q p h x) -
    (2 * Real.pi)⁻¹ * (∫ x in (-Real.pi)..Real.pi, conjugateCenteredIntegrand q p x) = _
  rw [← mul_sub, ← intervalIntegral.integral_sub
    (intervalIntegrable_shifted_conjugate_centered_all hα q p h _ _)
    (intervalIntegrable_conjugateCenteredIntegrand hα q p)]
  rw [integral_three_parts ((intervalIntegrable_shifted_conjugate_centered_all hα q p h _ _).sub
    (intervalIntegrable_conjugateCenteredIntegrand hα q p)) hδ hδπ]

end Steklov.Realization.Analytic.Holder
