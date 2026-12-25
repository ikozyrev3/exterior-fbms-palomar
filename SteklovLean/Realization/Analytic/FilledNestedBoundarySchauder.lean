module

public import SteklovLean.Realization.Analytic.FilledCutoffLocalValueBound
public import SteklovLean.Realization.Analytic.FilledJacobiLocalization

@[expose] public section

/-! Radially local Robin Schauder estimate with an outer-cutoff remainder.
Only a scalar bound on the enlarged strip is used; iteration and angular
localization remain separate obligations. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Set

theorem filledIntervalCutoff_product_value_bound {a k l r A : ℝ} {α : ℝ≥0}
    (hα1 : (α : ℝ)≤1) (hk : 0≤k) (hlr : l≤r) (U : FilledC2HolderJet a α)
    (hv : ∀ p, |values (U.val 0) p|≤A) (p : FilledCylinder a) :
    |values ((filledC2JetProduct (filledIntervalCutoffJet hα1 hk hlr) U).val 0) p|≤A := by
  rw [filledC2JetProduct_value,abs_mul]
  have hrange := filledIntervalCutoffField_value_range k l r p.1.val
  have hχ : |values ((filledIntervalCutoffJet hα1 hk hlr).val 0) p|≤1 := by
    change |filledIntervalCutoffField k l r 0 p.1.val|≤1
    rw [abs_of_nonneg hrange.1]
    exact hrange.2
  exact (mul_le_mul hχ (hv p) (abs_nonneg _) (by norm_num : (0 : ℝ)≤1)).trans_eq (one_mul A)

def filledIntervalLocalizedJacobiSource {a k l r : ℝ} {α : ℝ≥0}
    (hα1 : (α : ℝ)≤1) (hk : 0≤k) (hlr : l≤r) (U : FilledC2HolderJet a α) :
    FilledCylinderSource a α :=
  sourceProduct ((filledIntervalCutoffJet hα1 hk hlr).val 0) (filledJetJacobiSource hα1 U)


end Steklov.Realization.Analytic
