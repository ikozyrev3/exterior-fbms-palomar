module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import SteklovLean.Realization.Analytic.FilledCylinderWeightedUniqueness

@[expose] public section

/-! Readings of the asymptotic solution class and of the two paper parameter
ranges. Source: lines 350, 1323 and 1499-1506 of the pinned article. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter

theorem filledWeightedEndValue_weighted_residual_bound {a δ C : ℝ} {α : ℝ≥0}
    (U : FilledC2HolderJet a α) (p : FilledCylinder a) :
    |Real.exp (δ*p.1.val)*(filledWeightedEndValue δ C U p-C)|≤‖U.val 0‖ := by
  have h : Real.exp (δ*p.1.val)*(filledWeightedEndValue δ C U p-C)=values (U.val 0) p := by
    unfold filledWeightedEndValue
    rw [add_sub_cancel_left,← mul_assoc,← Real.exp_add,
      show δ*p.1.val+-δ*p.1.val=0 by ring,Real.exp_zero,one_mul]
  rw [h]
  exact abs_values_le_norm _ _


end Steklov.Realization.Analytic
