module

public import SteklovLean.Realization.Analytic.NeckHighHolder
public import SteklovLean.Realization.Analytic.NeckHigherPotentialHolder

@[expose] public section

/-! Actual same-exponent Hölder RHS of the flat Poisson equation for the original higher height. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder

def higherAngularFlatSource {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (q : AngularSource S α) : AngularSource S α :=
  angularHighSourceCLM α hα1 q - higherAngularPotentialSource hS hα0 hα1 q

@[simp] theorem higherAngularFlatSource_values {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (q : AngularSource S α) (p : AngularCylinder S) :
    values (higherAngularFlatSource hS hα0 hα1 q) p = angularHighSource q p -
      2 * neckPotential p.1.val * higherAngularSum (show 0 ≤ S by linarith) q p := by
  change values (angularHighSourceCLM α hα1 q) p - values (higherAngularPotentialSource hS hα0 hα1 q) p = _
  rw [angularHighSourceCLM_apply,higherAngularPotentialSource_values]

theorem norm_higherAngularFlatSource_le {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (q : AngularSource S α) :
    ‖higherAngularFlatSource hS hα0 hα1 q‖ ≤
      (14 + 8 * max (2 * higherAngularC0Constant) (2 * higherAngularRadialC1Constant α)) * ‖q‖ := by
  have h0 := ((angularHighSourceCLM α hα1).le_opNorm q).trans
    (mul_le_mul_of_nonneg_right (norm_angularHighSourceCLM_le α hα1) (norm_nonneg q))
  have h1 := norm_higherAngularPotentialSource_le hS hα0 hα1 q
  apply (norm_sub_le _ _).trans
  change ‖angularHighSourceCLM α hα1 q‖ + ‖higherAngularPotentialSource hS hα0 hα1 q‖ ≤ _
  linarith only [h0,h1]


end Steklov.Realization.Analytic.Neck
