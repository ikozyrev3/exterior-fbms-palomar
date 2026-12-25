module

public import Mathlib.Analysis.Real.Pi.Bounds
public import SteklovLean.Realization.Analytic.NeckDirichletErrorC1Limit
public import SteklovLean.Realization.Analytic.NeckDirichletErrorExponential

@[expose] public section

/-! # A uniform exponential C¹,α bound for the reconstructed higher error
This boundary sum is genuine C¹,α; identification with the DtN map of an
infinite homogeneous interior solution is still a separate obligation.
-/
open scoped NNReal
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder

theorem higherDirichletErrorC1Sum_uniform_bound {S : ℝ} (hS : 1 ≤ S)
    {α : ℝ≥0} (hα : (α : ℝ) ≤ 1) (f₀ f₁ g₀ g₁ : C(AddCircle (2 * Real.pi), ℝ))
    (q r : Source (AddCircle (2 * Real.pi)) α)
    (hf₀ : ∀ t : ℝ, HasDerivAt (fun x : ℝ => f₀ (x : AddCircle (2 * Real.pi))) (f₁ (t : AddCircle (2 * Real.pi))) t)
    (hf₁ : ∀ t : ℝ, HasDerivAt (fun x : ℝ => f₁ (x : AddCircle (2 * Real.pi))) (values q (t : AddCircle (2 * Real.pi))) t)
    (hg₀ : ∀ t : ℝ, HasDerivAt (fun x : ℝ => g₀ (x : AddCircle (2 * Real.pi))) (g₁ (t : AddCircle (2 * Real.pi))) t)
    (hg₁ : ∀ t : ℝ, HasDerivAt (fun x : ℝ => g₁ (x : AddCircle (2 * Real.pi))) (values r (t : AddCircle (2 * Real.pi))) t)
    (sine right : Bool) :
    ‖higherDirichletErrorC1Sum S f₀ g₀ sine right α hα‖ ≤
      (dirichletHigherErrorConstant * Real.pi) * Real.exp (-2 * S) * (‖q‖ + ‖r‖) := by
  have hK : 0 ≤ dirichletHigherErrorConstant := dirichletHigherErrorConstant_pos.le
  have hp : Real.pi ^ (α : ℝ) ≤ Real.pi := by
    have hpi : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hpi hα
  calc
    _ ≤ ∑' k, dirichletErrorMajorant S (‖q‖ * Real.pi ^ (α : ℝ)) (‖r‖ * Real.pi ^ (α : ℝ)) k :=
      higherDirichletErrorC1Sum_norm_bound hS hα f₀ f₁ g₀ g₁ q r hf₀ hf₁ hg₀ hg₁ sine right
    _ ≤ dirichletHigherErrorConstant * Real.exp (-2 * S) *
        (‖q‖ * Real.pi ^ (α : ℝ) + ‖r‖ * Real.pi ^ (α : ℝ)) :=
      tsum_dirichletErrorMajorant_exponential hS (by positivity)
    _ = (dirichletHigherErrorConstant * Real.exp (-2 * S) * Real.pi ^ (α : ℝ)) * (‖q‖ + ‖r‖) := by ring
    _ ≤ (dirichletHigherErrorConstant * Real.exp (-2 * S) * Real.pi) * (‖q‖ + ‖r‖) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) (by positivity)
    _ = _ := by ring

def higherDirichletErrorC1All (S : ℝ) (f g : C(AddCircle (2 * Real.pi), ℝ))
    (right : Bool) (α : ℝ≥0) (hα : (α : ℝ) ≤ 1) :=
  higherDirichletErrorC1Sum S f g false right α hα + higherDirichletErrorC1Sum S f g true right α hα

def dirichletHigherUniformConstant : ℝ := 2 * dirichletHigherErrorConstant * Real.pi

theorem dirichletHigherUniformConstant_pos : 0 < dirichletHigherUniformConstant := by
  unfold dirichletHigherUniformConstant
  exact mul_pos (mul_pos (by norm_num) dirichletHigherErrorConstant_pos) Real.pi_pos

theorem higherDirichletErrorC1All_uniform_bound {S : ℝ} (hS : 1 ≤ S)
    {α : ℝ≥0} (hα : (α : ℝ) ≤ 1) (f₀ f₁ g₀ g₁ : C(AddCircle (2 * Real.pi), ℝ))
    (q r : Source (AddCircle (2 * Real.pi)) α)
    (hf₀ : ∀ t : ℝ, HasDerivAt (fun x : ℝ => f₀ (x : AddCircle (2 * Real.pi))) (f₁ (t : AddCircle (2 * Real.pi))) t)
    (hf₁ : ∀ t : ℝ, HasDerivAt (fun x : ℝ => f₁ (x : AddCircle (2 * Real.pi))) (values q (t : AddCircle (2 * Real.pi))) t)
    (hg₀ : ∀ t : ℝ, HasDerivAt (fun x : ℝ => g₀ (x : AddCircle (2 * Real.pi))) (g₁ (t : AddCircle (2 * Real.pi))) t)
    (hg₁ : ∀ t : ℝ, HasDerivAt (fun x : ℝ => g₁ (x : AddCircle (2 * Real.pi))) (values r (t : AddCircle (2 * Real.pi))) t)
    (right : Bool) :
    ‖higherDirichletErrorC1All S f₀ g₀ right α hα‖ ≤
      dirichletHigherUniformConstant * Real.exp (-2 * S) * (‖q‖ + ‖r‖) := by
  have hc := higherDirichletErrorC1Sum_uniform_bound hS hα f₀ f₁ g₀ g₁ q r hf₀ hf₁ hg₀ hg₁ false right
  have hs := higherDirichletErrorC1Sum_uniform_bound hS hα f₀ f₁ g₀ g₁ q r hf₀ hf₁ hg₀ hg₁ true right
  exact (norm_add_le _ _).trans ((add_le_add hc hs).trans_eq (by unfold dirichletHigherUniformConstant; ring))

theorem higherDirichletErrorC1All_hasDerivAt {S : ℝ} (hS : 1 ≤ S)
    {α : ℝ≥0} (hα : (α : ℝ) ≤ 1) (f₀ f₁ g₀ g₁ : C(AddCircle (2 * Real.pi), ℝ))
    (q r : Source (AddCircle (2 * Real.pi)) α)
    (hf₀ : ∀ t : ℝ, HasDerivAt (fun x : ℝ => f₀ (x : AddCircle (2 * Real.pi))) (f₁ (t : AddCircle (2 * Real.pi))) t)
    (hf₁ : ∀ t : ℝ, HasDerivAt (fun x : ℝ => f₁ (x : AddCircle (2 * Real.pi))) (values q (t : AddCircle (2 * Real.pi))) t)
    (hg₀ : ∀ t : ℝ, HasDerivAt (fun x : ℝ => g₀ (x : AddCircle (2 * Real.pi))) (g₁ (t : AddCircle (2 * Real.pi))) t)
    (hg₁ : ∀ t : ℝ, HasDerivAt (fun x : ℝ => g₁ (x : AddCircle (2 * Real.pi))) (values r (t : AddCircle (2 * Real.pi))) t)
    (right : Bool) (t : ℝ) :
    HasDerivAt (fun x : ℝ => values (higherDirichletErrorC1All S f₀ g₀ right α hα).1 (x : AddCircle (2 * Real.pi)))
      (values (higherDirichletErrorC1All S f₀ g₀ right α hα).2 (t : AddCircle (2 * Real.pi))) t :=
  (higherDirichletErrorC1Sum_hasDerivAt hS hα f₀ f₁ g₀ g₁ q r hf₀ hf₁ hg₀ hg₁ false right t).add
    (higherDirichletErrorC1Sum_hasDerivAt hS hα f₀ f₁ g₀ g₁ q r hf₀ hf₁ hg₀ hg₁ true right t)

end Steklov.Realization.Analytic.Neck
