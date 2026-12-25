module

public import SteklovLean.Realization.Analytic.Holder.CircleConjugatePoissonCenterCorrection
public import SteklovLean.Realization.Analytic.Holder.CircleConjugatePoissonCommonNear
public import SteklovLean.Realization.Analytic.Holder.CircleConjugatePoissonNegativeFar

@[expose] public section

/-! # The complete actual operator-difference estimate with a geometric cutoff
Every term of the true near/far partition is controlled, including the
subtraction-center correction. Choosing the cutoff remains a separate step.
-/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
open Set MeasureTheory
local instance localInstance_403c5e60_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem conjugatePoisson_difference_cutoff_bound {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (q : Source (AddCircle (2 * Real.pi)) α)
    (p : Ioi (0 : ℝ) × AddCircle (2 * Real.pi)) (hr1 : p.1.val < 1)
    {δ h : ℝ} (hsep : |h| < δ) (hπ : δ+|h| ≤ Real.pi) (hsmall : |h| ≤ δ / Real.pi) :
    |circleConjugatePoissonClosed hα0 q (p.1, p.2-(h : AddCircle (2 * Real.pi))) -
      circleConjugatePoissonClosed hα0 q p| ≤
      ‖q‖ * (((δ+|h|) ^ (α : ℝ) / (α : ℝ)) + (δ ^ (α : ℝ) / (α : ℝ))) +
      (24 * Real.pi * ‖q‖ * |h|) * (δ ^ ((α : ℝ)-1) / (1-(α : ℝ))) +
      (|h| / (δ-|h|)) * (‖q‖ * |h| ^ (α : ℝ)) := by
  have hδ : 0 < δ := lt_of_le_of_lt (abs_nonneg h) hsep
  have hδπ : δ ≤ Real.pi := by linarith [abs_nonneg h]
  have hsmall' : |-h| ≤ δ / Real.pi := by simpa only [abs_neg] using hsmall
  have hpoint (x : ℝ) : shiftedConjugateCenteredIntegrand q p h x - conjugateCenteredIntegrand q p x =
      conjugateFarIntegrand q p.1.val (-h) p.2 x + conjugateCenterCorrectionIntegrand q p.1.val h p.2 x :=
    shifted_conjugate_difference_split q p h x
  have hneg : (∫ x in (-Real.pi)..(-δ), shiftedConjugateCenteredIntegrand q p h x - conjugateCenteredIntegrand q p x) =
      (∫ x in (-Real.pi)..(-δ), conjugateFarIntegrand q p.1.val (-h) p.2 x) +
      (∫ x in (-Real.pi)..(-δ), conjugateCenterCorrectionIntegrand q p.1.val h p.2 x) := by
    simp_rw [hpoint]
    exact intervalIntegral.integral_add
      (intervalIntegrable_conjugate_negative_far q p.1.property hδ hδπ hsmall' p.2)
      (intervalIntegrable_conjugateCenterCorrection q p.1.property.le hr1 h p.2 _ _)
  have hpos : (∫ x in δ..Real.pi, shiftedConjugateCenteredIntegrand q p h x - conjugateCenteredIntegrand q p x) =
      (∫ x in δ..Real.pi, conjugateFarIntegrand q p.1.val (-h) p.2 x) +
      (∫ x in δ..Real.pi, conjugateCenterCorrectionIntegrand q p.1.val h p.2 x) := by
    simp_rw [hpoint]
    exact intervalIntegral.integral_add
      (intervalIntegrable_conjugateFarIntegrand q p.1.property hδ hδπ hsmall' p.2)
      (intervalIntegrable_conjugateCenterCorrection q p.1.property.le hr1 h p.2 _ _)
  have hdecomp := circleConjugatePoissonClosed_difference_partition hα0 q p h hδ hδπ
  rw [hneg, hpos] at hdecomp
  have he : circleConjugatePoissonClosed hα0 q (p.1, p.2-(h : AddCircle (2 * Real.pi))) -
      circleConjugatePoissonClosed hα0 q p =
      (2*Real.pi)⁻¹ * (∫ x in (-δ)..δ, shiftedConjugateCenteredIntegrand q p h x - conjugateCenteredIntegrand q p x) +
      (2*Real.pi)⁻¹ * ((∫ x in (-Real.pi)..(-δ), conjugateFarIntegrand q p.1.val (-h) p.2 x) +
        (∫ x in δ..Real.pi, conjugateFarIntegrand q p.1.val (-h) p.2 x)) +
      (2*Real.pi)⁻¹ * ((∫ x in (-Real.pi)..(-δ), conjugateCenterCorrectionIntegrand q p.1.val h p.2 x) +
        (∫ x in δ..Real.pi, conjugateCenterCorrectionIntegrand q p.1.val h p.2 x)) := by
    rw [hdecomp]
    ring
  have hfar0 := abs_integral_conjugate_two_sided_far_le hα1 q p.1.property hδ hδπ hsmall' p.2
  simp only [abs_neg] at hfar0
  have hfar : |(2*Real.pi)⁻¹ * ((∫ x in (-Real.pi)..(-δ), conjugateFarIntegrand q p.1.val (-h) p.2 x) +
        (∫ x in δ..Real.pi, conjugateFarIntegrand q p.1.val (-h) p.2 x))| ≤
      (24 * Real.pi * ‖q‖ * |h|) * (δ ^ ((α : ℝ)-1) / (1-(α : ℝ))) := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr (show 0 < 2*Real.pi by positivity))]
    have hco (N t : ℝ) : (2*Real.pi)⁻¹ * (48 * Real.pi^2 * N * t) = 24 * Real.pi * N * t := by
      field_simp
      ring
    exact (mul_le_mul_of_nonneg_left hfar0 (by positivity)).trans_eq (by rw [← mul_assoc, hco])
  rw [he]
  let A : ℝ := (2*Real.pi)⁻¹ * (∫ x in (-δ)..δ, shiftedConjugateCenteredIntegrand q p h x - conjugateCenteredIntegrand q p x)
  let B : ℝ := (2*Real.pi)⁻¹ * ((∫ x in (-Real.pi)..(-δ), conjugateFarIntegrand q p.1.val (-h) p.2 x) +
    (∫ x in δ..Real.pi, conjugateFarIntegrand q p.1.val (-h) p.2 x))
  let C : ℝ := (2*Real.pi)⁻¹ * ((∫ x in (-Real.pi)..(-δ), conjugateCenterCorrectionIntegrand q p.1.val h p.2 x) +
    (∫ x in δ..Real.pi, conjugateCenterCorrectionIntegrand q p.1.val h p.2 x))
  change |A+B+C| ≤ _
  have htri : |A+B+C| ≤ |A|+|B|+|C| :=
    (abs_add_le (A+B) C).trans (add_le_add (abs_add_le A B) (le_refl |C|))
  exact htri.trans
    (add_le_add (add_le_add (abs_normalized_common_near_difference_le hα0 q p hδ hπ) hfar)
      (abs_normalized_conjugateCenterCorrection_far_le q p.1.property hr1 hsep hπ p.2))

end Steklov.Realization.Analytic.Holder
