module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import SteklovLean.Realization.Analytic.Holder.CircleConjugatePoissonBoundary

@[expose] public section

/-! # Genuine near-region estimates from the original Hölder majorant -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
open Set MeasureTheory
local instance localInstance_07e4ef90_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem intervalIntegrable_holder_power_symmetric {α : ℝ≥0} (hα : 0 < (α : ℝ))
    {δ : ℝ} (hδ : 0 < δ) :
    IntervalIntegrable (fun x : ℝ => |x| ^ ((α : ℝ)-1)) volume (-δ) δ := by
  have hp : IntervalIntegrable (fun x : ℝ => |x| ^ ((α : ℝ)-1)) volume 0 δ := by
    apply (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := δ) (by linarith : -1 < (α : ℝ)-1)).congr_uIoo
    intro x hx
    rw [uIoo_of_lt hδ] at hx
    change x ^ ((α : ℝ)-1) = |x| ^ ((α : ℝ)-1)
    rw [abs_of_pos hx.1]
  have hn : IntervalIntegrable (fun x : ℝ => |x| ^ ((α : ℝ)-1)) volume (-δ) 0 := by
    rw [IntervalIntegrable.iff_comp_neg]
    simpa only [abs_neg, neg_zero, neg_neg] using hp.symm
  exact hn.trans hp

theorem integral_holder_power_symmetric {α : ℝ≥0} (hα : 0 < (α : ℝ))
    {δ : ℝ} (hδ : 0 < δ) :
    (∫ x in (-δ)..δ, |x| ^ ((α : ℝ)-1)) = 2 * (δ ^ (α : ℝ) / (α : ℝ)) := by
  have hi := intervalIntegrable_holder_power_symmetric hα hδ
  have hp : (∫ x in (0 : ℝ)..δ, |x| ^ ((α : ℝ)-1)) = δ ^ (α : ℝ) / (α : ℝ) := by
    calc
      _ = ∫ x in (0 : ℝ)..δ, x ^ ((α : ℝ)-1) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hδ.le] at hx
        change |x| ^ ((α : ℝ)-1) = x ^ ((α : ℝ)-1)
        rw [abs_of_nonneg hx.1]
      _ = _ := by
        rw [integral_rpow (Or.inl (show -1 < (α : ℝ)-1 by linarith)),
          show (α : ℝ)-1+1 = (α : ℝ) by ring, Real.zero_rpow (ne_of_gt hα), sub_zero]
  have hn : (∫ x in (-δ)..(0 : ℝ), |x| ^ ((α : ℝ)-1)) =
      ∫ x in (0 : ℝ)..δ, |x| ^ ((α : ℝ)-1) := by
    simpa only [abs_neg, neg_zero, neg_neg] using!
      (intervalIntegral.integral_comp_neg (a := -δ) (b := 0) (fun x : ℝ => |x| ^ ((α : ℝ)-1)))
  have hl : IntervalIntegrable (fun x : ℝ => |x| ^ ((α : ℝ)-1)) volume (-δ) 0 :=
    hi.mono_set (by intro x hx; rw [uIcc_of_le (by linarith)] at hx ⊢; exact ⟨hx.1, by linarith [hx.2]⟩)
  have hr : IntervalIntegrable (fun x : ℝ => |x| ^ ((α : ℝ)-1)) volume 0 δ :=
    hi.mono_set (by intro x hx; rw [uIcc_of_le hδ.le] at hx; rw [uIcc_of_le (by linarith)]; exact ⟨by linarith [hx.1], hx.2⟩)
  rw [← intervalIntegral.integral_add_adjacent_intervals hl hr, hn, hp]
  ring

theorem intervalIntegrable_conjugate_near {α : ℝ≥0} (hα : 0 < (α : ℝ))
    (q : Source (AddCircle (2 * Real.pi)) α) (p : Ioi (0 : ℝ) × AddCircle (2 * Real.pi))
    {δ : ℝ} (hδ : 0 < δ) (hδπ : δ ≤ Real.pi) :
    IntervalIntegrable (conjugateCenteredIntegrand q p) volume (-δ) δ :=
  (intervalIntegrable_conjugateCenteredIntegrand hα q p).mono_set (by
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    rw [uIcc_of_le (by linarith [Real.pi_pos])]
    exact ⟨by linarith [hx.1], hx.2.trans hδπ⟩)

/-- The original centered near integral is uniformly O(delta^alpha/alpha),
with actual radius, angle, normalized measure and original norm explicit. -/
theorem abs_normalized_conjugate_near_le {α : ℝ≥0} (hα : 0 < (α : ℝ))
    (q : Source (AddCircle (2 * Real.pi)) α) (p : Ioi (0 : ℝ) × AddCircle (2 * Real.pi))
    {δ : ℝ} (hδ : 0 < δ) (hδπ : δ ≤ Real.pi) :
    |(2 * Real.pi)⁻¹ * ∫ x in (-δ)..δ, conjugateCenteredIntegrand q p x| ≤
      ‖q‖ * (δ ^ (α : ℝ) / (α : ℝ)) := by
  have hx0 : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
  have hb : ∀ᵐ x : ℝ, x ∈ Ioc (-δ) δ → ‖conjugateCenteredIntegrand q p x‖ ≤
      Real.pi * ‖q‖ * |x| ^ ((α : ℝ)-1) := by
    filter_upwards [hx0] with x hx0
    intro hx
    have hxabs : |x| ≤ Real.pi := (abs_le.mpr ⟨hx.1.le, hx.2⟩).trans hδπ
    simpa only [conjugateCenteredIntegrand, Real.norm_eq_abs] using
      centered_conjugate_source_bound_of_pos q p.1.property hxabs hx0 p.2
  have hi := intervalIntegral.norm_integral_le_of_norm_le (show -δ ≤ δ by linarith) hb
    ((intervalIntegrable_holder_power_symmetric hα hδ).const_mul (Real.pi * ‖q‖))
  rw [abs_mul, abs_of_pos (inv_pos.mpr (show 0 < 2 * Real.pi by positivity))]
  calc
    _ ≤ (2 * Real.pi)⁻¹ * ∫ x in (-δ)..δ, Real.pi * ‖q‖ * |x| ^ ((α : ℝ)-1) :=
      mul_le_mul_of_nonneg_left hi (by positivity)
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, integral_holder_power_symmetric hα hδ]
      field_simp

end Steklov.Realization.Analytic.Holder
