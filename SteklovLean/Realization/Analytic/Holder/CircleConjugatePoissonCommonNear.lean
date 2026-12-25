module

public import SteklovLean.Realization.Analytic.Holder.CircleConjugatePoissonNearIntegral
public import SteklovLean.Realization.Analytic.Holder.CircleConjugatePoissonPartition

@[expose] public section

/-! # Genuine near estimates on the common partition interval -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
open Set MeasureTheory
local instance localInstance_b0e36a01_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem abs_normalized_conjugate_subinterval_le {α : ℝ≥0} (hα : 0 < (α : ℝ))
    (q : Source (AddCircle (2 * Real.pi)) α) (p : Ioi (0 : ℝ) × AddCircle (2 * Real.pi))
    {D a b : ℝ} (hD : 0 < D) (hDπ : D ≤ Real.pi) (ha : -D ≤ a) (hab : a ≤ b) (hb : b ≤ D) :
    |(2*Real.pi)⁻¹ * ∫ x in a..b, conjugateCenteredIntegrand q p x| ≤
      ‖q‖ * (D ^ (α : ℝ) / (α : ℝ)) := by
  have hg := (intervalIntegrable_holder_power_symmetric hα hD).const_mul (Real.pi * ‖q‖)
  have hsub : uIcc a b ⊆ uIcc (-D) D := by
    rw [uIcc_of_le hab, uIcc_of_le (by linarith)]
    exact fun x hx => ⟨ha.trans hx.1, hx.2.trans hb⟩
  have hx0 : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
  have hbound : ∀ᵐ x : ℝ, x ∈ Ioc a b → ‖conjugateCenteredIntegrand q p x‖ ≤
      Real.pi * ‖q‖ * |x| ^ ((α : ℝ)-1) := by
    filter_upwards [hx0] with x hx0
    intro hx
    have hxp : |x| ≤ Real.pi := (abs_le.mpr ⟨ha.trans hx.1.le, hx.2.trans hb⟩).trans hDπ
    simpa only [conjugateCenteredIntegrand, Real.norm_eq_abs] using
      centered_conjugate_source_bound_of_pos q p.1.property hxp hx0 p.2
  have hi := intervalIntegral.norm_integral_le_of_norm_le hab hbound (hg.mono_set hsub)
  have hmono := intervalIntegral.integral_mono_interval ha hab hb
    (Filter.Eventually.of_forall (fun x => by positivity : ∀ x : ℝ, 0 ≤ Real.pi * ‖q‖ * |x| ^ ((α : ℝ)-1))) hg
  rw [abs_mul, abs_of_pos (inv_pos.mpr (show 0 < 2*Real.pi by positivity))]
  calc
    _ ≤ (2*Real.pi)⁻¹ * ∫ x in (-D)..D, Real.pi * ‖q‖ * |x| ^ ((α : ℝ)-1) :=
      mul_le_mul_of_nonneg_left (hi.trans hmono) (by positivity)
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, integral_holder_power_symmetric hα hD]
      field_simp

theorem abs_normalized_shifted_common_near_le {α : ℝ≥0} (hα : 0 < (α : ℝ))
    (q : Source (AddCircle (2 * Real.pi)) α) (p : Ioi (0 : ℝ) × AddCircle (2 * Real.pi))
    {δ h : ℝ} (hδ : 0 < δ) (hπ : δ+|h| ≤ Real.pi) :
    |(2*Real.pi)⁻¹ * ∫ x in (-δ)..δ, shiftedConjugateCenteredIntegrand q p h x| ≤
      ‖q‖ * ((δ+|h|) ^ (α : ℝ) / (α : ℝ)) := by
  simp_rw [shiftedConjugateCenteredIntegrand_eq_translate]
  rw [intervalIntegral.integral_comp_sub_right]
  exact abs_normalized_conjugate_subinterval_le hα q (p.1, p.2-(h : AddCircle (2 * Real.pi)))
    (by positivity) hπ (by linarith [le_abs_self h]) (by linarith) (by linarith [neg_abs_le h])

theorem abs_normalized_common_near_difference_le {α : ℝ≥0} (hα : 0 < (α : ℝ))
    (q : Source (AddCircle (2 * Real.pi)) α) (p : Ioi (0 : ℝ) × AddCircle (2 * Real.pi))
    {δ h : ℝ} (hδ : 0 < δ) (hπ : δ+|h| ≤ Real.pi) :
    |(2*Real.pi)⁻¹ * ∫ x in (-δ)..δ,
      shiftedConjugateCenteredIntegrand q p h x - conjugateCenteredIntegrand q p x| ≤
      ‖q‖ * (((δ+|h|) ^ (α : ℝ) / (α : ℝ)) + (δ ^ (α : ℝ) / (α : ℝ))) := by
  rw [intervalIntegral.integral_sub (intervalIntegrable_shifted_conjugate_centered_all hα q p h _ _)
    (intervalIntegrable_conjugate_near hα q p hδ (by linarith [abs_nonneg h])), mul_sub]
  exact (abs_sub _ _).trans ((add_le_add
    (abs_normalized_shifted_common_near_le hα q p hδ hπ)
    (abs_normalized_conjugate_near_le hα q p hδ (by linarith [abs_nonneg h]))).trans_eq (by ring))

end Steklov.Realization.Analytic.Holder
