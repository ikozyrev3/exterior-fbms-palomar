module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import SteklovLean.Realization.Analytic.Holder.CircleConjugatePoissonBoundary

@[expose] public section

/-! # Uniform sup bounds and genuine bounded conjugate Poisson operators
The domain is the original complete Hölder Source; the target here is the
continuous circle norm. A top Hölder target estimate is not assumed.
-/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic.Holder
open MeasureTheory Set
local instance localInstance_68bf360a_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def conjugateHolderSupConstant (α : ℝ≥0) : ℝ := Real.pi ^ (α : ℝ) / (α : ℝ)

theorem conjugateHolderSupConstant_nonneg {α : ℝ≥0} (hα : 0 < (α : ℝ)) :
    0 ≤ conjugateHolderSupConstant α := by unfold conjugateHolderSupConstant; positivity

theorem integral_conjugate_majorant {α : ℝ≥0} (hα : 0 < (α : ℝ)) :
    (∫ x in (-Real.pi)..Real.pi, |x| ^ ((α : ℝ)-1)) = 2 * (Real.pi ^ (α : ℝ) / (α : ℝ)) := by
  have hi := intervalIntegrable_conjugate_majorant hα
  have hp : (∫ x in (0 : ℝ)..Real.pi, |x| ^ ((α : ℝ)-1)) = Real.pi ^ (α : ℝ) / (α : ℝ) := by
    calc
      _ = ∫ x in (0 : ℝ)..Real.pi, x ^ ((α : ℝ)-1) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le Real.pi_pos.le] at hx
        change |x| ^ ((α : ℝ)-1) = x ^ ((α : ℝ)-1)
        rw [abs_of_nonneg hx.1]
      _ = _ := by
        rw [integral_rpow (Or.inl (show -1 < (α : ℝ)-1 by linarith))]
        rw [show (α : ℝ)-1+1 = (α : ℝ) by ring, Real.zero_rpow (ne_of_gt hα), sub_zero]
  have hn : (∫ x in (-Real.pi)..(0 : ℝ), |x| ^ ((α : ℝ)-1)) =
      ∫ x in (0 : ℝ)..Real.pi, |x| ^ ((α : ℝ)-1) := by
    simpa only [abs_neg, neg_zero, neg_neg] using!
      (intervalIntegral.integral_comp_neg (a := -Real.pi) (b := 0) (fun x : ℝ => |x| ^ ((α : ℝ)-1)))
  have hleft : IntervalIntegrable (fun x : ℝ => |x| ^ ((α : ℝ)-1)) volume (-Real.pi) 0 :=
    hi.mono_set (by intro x hx; rw [uIcc_of_le (by linarith [Real.pi_pos])] at hx ⊢; exact ⟨hx.1, by linarith [hx.2, Real.pi_pos]⟩)
  have hright : IntervalIntegrable (fun x : ℝ => |x| ^ ((α : ℝ)-1)) volume 0 Real.pi :=
    hi.mono_set (by intro x hx; rw [uIcc_of_le Real.pi_pos.le] at hx; rw [uIcc_of_le (by linarith [Real.pi_pos])]; exact ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩)
  rw [← intervalIntegral.integral_add_adjacent_intervals hleft hright, hn, hp]
  ring

theorem abs_circleConjugatePoissonClosed_le {α : ℝ≥0} (hα : 0 < (α : ℝ))
    (q : Source (AddCircle (2 * Real.pi)) α) (p : Ioi (0 : ℝ) × AddCircle (2 * Real.pi)) :
    |circleConjugatePoissonClosed hα q p| ≤ conjugateHolderSupConstant α * ‖q‖ := by
  have hx0 : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
  have hb : ∀ᵐ x : ℝ, x ∈ Ioc (-Real.pi) Real.pi →
      ‖conjugateCenteredIntegrand q p x‖ ≤ Real.pi * ‖q‖ * |x| ^ ((α : ℝ)-1) := by
    filter_upwards [hx0] with x hx0
    intro hx
    simpa only [conjugateCenteredIntegrand, Real.norm_eq_abs] using
      centered_conjugate_source_bound_of_pos q p.1.property (abs_le.mpr ⟨hx.1.le, hx.2⟩) hx0 p.2
  have hi := intervalIntegral.norm_integral_le_of_norm_le
    (show -Real.pi ≤ Real.pi by linarith [Real.pi_pos]) hb
    ((intervalIntegrable_conjugate_majorant hα).const_mul (Real.pi * ‖q‖))
  change |(2 * Real.pi)⁻¹ * ∫ x in (-Real.pi)..Real.pi, conjugateCenteredIntegrand q p x| ≤ _
  rw [abs_mul, abs_of_pos (inv_pos.mpr (show 0 < 2 * Real.pi by positivity))]
  calc
    _ ≤ (2 * Real.pi)⁻¹ * ∫ x in (-Real.pi)..Real.pi, Real.pi * ‖q‖ * |x| ^ ((α : ℝ)-1) :=
      mul_le_mul_of_nonneg_left hi (by positivity)
    _ = conjugateHolderSupConstant α * ‖q‖ := by
      rw [intervalIntegral.integral_const_mul, integral_conjugate_majorant hα]
      unfold conjugateHolderSupConstant
      field_simp

end Steklov.Realization.Analytic.Holder
