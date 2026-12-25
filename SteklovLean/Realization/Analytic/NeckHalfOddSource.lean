module

public import SteklovLean.Realization.Analytic.Holder.HolderBoundContinuity
public import SteklovLean.Realization.Analytic.NeckHalfOddSourceValues

@[expose] public section

/-! Genuine Holder odd extension of half data vanishing at the Neumann endpoints. -/
noncomputable section
open scoped NNReal BoundedContinuousFunction
namespace Steklov.Realization.Analytic.Neck
open Holder MeasureTheory
local instance localInstance_d8070176_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

def halfCircleOddSource {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (q : Source NeckHalfAngle α)
    (hq : ∀ right : Bool, values q (halfAngleEndpoint right) = 0) : Source (AddCircle (2*Real.pi)) α :=
  ofBounded (BoundedContinuousFunction.mkOfCompact
    ⟨halfCircleOddExtensionValue q,continuous_of_abs_sub_le_rpow hα0 (by positivity) (halfCircleOddExtensionValue_holder q hq)⟩)
    (2*‖q‖) (halfCircleOddExtensionValue_holder q hq)

theorem halfCircleOddSource_values {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (q : Source NeckHalfAngle α)
    (hq : ∀ right : Bool, values q (halfAngleEndpoint right) = 0) (θ : AddCircle (2*Real.pi)) :
    values (halfCircleOddSource hα0 q hq) θ = halfCircleOddExtensionValue q θ := rfl

theorem halfCircleOddSource_on_interval {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (q : Source NeckHalfAngle α)
    (hq : ∀ right : Bool, values q (halfAngleEndpoint right) = 0) (x : NeckHalfAngle) :
    values (halfCircleOddSource hα0 q hq) (x.val : AddCircle (2*Real.pi)) = values q x :=
  halfCircleOddExtensionValue_on_interval q x

theorem halfCircleOddSource_reflection {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (q : Source NeckHalfAngle α)
    (hq : ∀ right : Bool, values q (halfAngleEndpoint right) = 0) (θ : AddCircle (2*Real.pi)) :
    values (halfCircleOddSource hα0 q hq) ((Real.pi : AddCircle (2*Real.pi))-θ) =
      -(values (halfCircleOddSource hα0 q hq) θ) := by
  obtain ⟨x,hx|hx⟩ := exists_halfAngle_or_reflection θ
  · rw [← hx,halfCircleOddSource_values,halfCircleOddExtensionValue_on_reflection q hq,
      halfCircleOddSource_on_interval]
  · rw [← hx,show (Real.pi : AddCircle (2*Real.pi))-((Real.pi : AddCircle (2*Real.pi))-(x.val : AddCircle (2*Real.pi))) =
        (x.val : AddCircle (2*Real.pi)) by abel,
      halfCircleOddSource_on_interval,halfCircleOddSource_values,halfCircleOddExtensionValue_on_reflection q hq,neg_neg]

theorem norm_halfCircleOddSource_le {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (q : Source NeckHalfAngle α)
    (hq : ∀ right : Bool, values q (halfAngleEndpoint right) = 0) : ‖halfCircleOddSource hα0 q hq‖ ≤ 2*‖q‖ := by
  apply (norm_ofBounded_le _ (by positivity : 0 ≤ 2*‖q‖) _).trans
  apply max_le _ le_rfl
  have h : ‖BoundedContinuousFunction.mkOfCompact
      (⟨halfCircleOddExtensionValue q,continuous_of_abs_sub_le_rpow hα0 (by positivity) (halfCircleOddExtensionValue_holder q hq)⟩ :
        C(AddCircle (2*Real.pi),ℝ))‖ ≤ ‖q‖ :=
    (BoundedContinuousFunction.norm_le (norm_nonneg q)).mpr (abs_halfCircleOddExtensionValue_le q)
  linarith [norm_nonneg q]

theorem halfCircleSourceRestriction_odd_extension {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (q : Source NeckHalfAngle α)
    (hq : ∀ right : Bool, values q (halfAngleEndpoint right) = 0) :
    halfCircleSourceRestrictionCLM α (halfCircleOddSource hα0 q hq) = q := by
  apply source_ext
  intro x
  exact halfCircleOddSource_on_interval hα0 q hq x

theorem integral_halfCircleOddSource_eq_zero {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (q : Source NeckHalfAngle α)
    (hq : ∀ right : Bool, values q (halfAngleEndpoint right) = 0) :
    (∫ θ, values (halfCircleOddSource hα0 q hq) θ ∂AddCircle.haarAddCircle) = 0 := by
  have h := integral_sub_left_eq_self (values (halfCircleOddSource hα0 q hq)) AddCircle.haarAddCircle
    (Real.pi : AddCircle (2*Real.pi))
  simp only [halfCircleOddSource_reflection] at h
  rw [integral_neg] at h
  linarith

end Steklov.Realization.Analytic.Neck
