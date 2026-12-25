module

public import SteklovLean.Realization.Analytic.Holder.SourceProduct
public import SteklovLean.Realization.Analytic.NeckH2JacobiOperator
public import SteklovLean.Realization.Analytic.NeckHigherHeightLipschitz

@[expose] public section

/-! Actual same-exponent Hölder potential term for reducing the higher Jacobi problem to Poisson. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set

theorem cylinderPotential_joint_lipschitz (S : ℝ) (p r : AngularCylinder S) :
    |cylinderPotential S p - cylinderPotential S r| ≤ 4 * dist p r := by
  have hd (t : ℝ) : HasDerivAt (fun x => 2 * neckPotential x)
      (-4 * zeroField t * neckPotential t) t := by
    convert! (hasDerivAt_neckPotential t).const_mul 2 using 1; ring
  have hb (t : ℝ) : ‖deriv (fun x => 2 * neckPotential x) t‖ ≤ (4 : ℝ) := by
    rw [(hd t).deriv,Real.norm_eq_abs,abs_mul,abs_mul]
    have h := mul_le_mul (abs_zeroField_le t) (abs_neckPotential_le t) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    norm_num only [abs_of_neg (by norm_num : (-4 : ℝ) < 0),neg_neg]
    nlinarith only [h]
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x (_ : x ∈ (univ : Set ℝ)) => (hd x).differentiableAt) (fun x _ => hb x)
    convex_univ (mem_univ r.1.val) (mem_univ p.1.val)
  change |2 * neckPotential p.1.val - 2 * neckPotential r.1.val| ≤ _
  exact (show |_ - _| ≤ 4 * |p.1.val-r.1.val| by simpa only [Real.norm_eq_abs] using h).trans
    (mul_le_mul_of_nonneg_left (show |p.1.val-r.1.val| ≤ dist p r from le_max_left _ _) (by norm_num))

def cylinderPotentialSource (S : ℝ) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) : Source (AngularCylinder S) α :=
  boundedLipschitzHolderSource hα1 (cylinderPotential S) 2 4
    (fun p => by
      change |2 * neckPotential p.1.val| ≤ 2
      rw [abs_mul]
      have h := abs_neckPotential_le p.1.val
      norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith) (by norm_num) (cylinderPotential_joint_lipschitz S)

@[simp] theorem cylinderPotentialSource_values (S : ℝ) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (p : AngularCylinder S) : values (cylinderPotentialSource S hα1) p = 2 * neckPotential p.1.val := rfl

theorem norm_cylinderPotentialSource_le (S : ℝ) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) :
    ‖cylinderPotentialSource S hα1‖ ≤ 4 := by
  exact (norm_boundedLipschitzHolderSource_le hα1 _ 2 4 (by norm_num) _ (by norm_num) _).trans_eq (by norm_num)

def higherAngularPotentialSource {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (q : AngularSource S α) : Source (AngularCylinder S) α :=
  sourceProduct (cylinderPotentialSource S hα1) (higherAngularHeightSource hS hα0 hα1 q)

@[simp] theorem higherAngularPotentialSource_values {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (q : AngularSource S α) (p : AngularCylinder S) :
    values (higherAngularPotentialSource hS hα0 hα1 q) p =
      2 * neckPotential p.1.val * higherAngularSum (show 0 ≤ S by linarith) q p := rfl

theorem norm_higherAngularPotentialSource_le {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (q : AngularSource S α) :
    ‖higherAngularPotentialSource hS hα0 hα1 q‖ ≤
      8 * (max (2 * higherAngularC0Constant) (2 * higherAngularRadialC1Constant α)) * ‖q‖ := by
  apply (norm_sourceProduct_le _ _).trans
  have h0 := norm_cylinderPotentialSource_le S hα1
  have h1 := norm_higherAngularHeightSource_le hS hα0 hα1 q
  have h := mul_le_mul (mul_le_mul_of_nonneg_left h0 (by norm_num : (0 : ℝ) ≤ 2)) h1
    (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2 * 4)
  exact h.trans_eq (by ring)

end Steklov.Realization.Analytic.Neck
