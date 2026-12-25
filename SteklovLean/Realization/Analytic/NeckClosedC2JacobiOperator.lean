module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Topology.Order.IsLocallyClosed
public import SteklovLean.Realization.Analytic.NeckC2HolderJet
public import SteklovLean.Realization.Analytic.NeckHigherPotentialHolder

@[expose] public section

/-! Actual Jacobi operator on compatible closed cylinder jets, with Holder source target. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder

def neckClosedC2JacobiLinear {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) :
    NeckC2HolderJet hS α →ₗ[ℝ] AngularSource S α where
  toFun U := U.val.2.2.2.1+U.val.2.2.2.2.2+sourceProduct (cylinderPotentialSource S hα1) U.val.1
  map_add' U V := by
    apply source_ext
    intro p
    change (values U.val.2.2.2.1 p+values V.val.2.2.2.1 p)+
      (values U.val.2.2.2.2.2 p+values V.val.2.2.2.2.2 p)+
      values (cylinderPotentialSource S hα1) p*(values U.val.1 p+values V.val.1 p) =
      (values U.val.2.2.2.1 p+values U.val.2.2.2.2.2 p+values (cylinderPotentialSource S hα1) p*values U.val.1 p)+
      (values V.val.2.2.2.1 p+values V.val.2.2.2.2.2 p+values (cylinderPotentialSource S hα1) p*values V.val.1 p)
    ring
  map_smul' c U := by
    apply source_ext
    intro p
    change (c*values U.val.2.2.2.1 p+c*values U.val.2.2.2.2.2 p+
      values (cylinderPotentialSource S hα1) p*(c*values U.val.1 p)) =
      c*(values U.val.2.2.2.1 p+values U.val.2.2.2.2.2 p+values (cylinderPotentialSource S hα1) p*values U.val.1 p)
    ring

theorem norm_neckClosedC2JacobiLinear_apply_le {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (hα1 : (α : ℝ) ≤ 1) (U : NeckC2HolderJet hS α) :
    ‖neckClosedC2JacobiLinear hS hα1 U‖ ≤ 10*‖U‖ := by
  have hP := norm_sourceProduct_le (cylinderPotentialSource S hα1) U.val.1
  have hP' : ‖sourceProduct (cylinderPotentialSource S hα1) U.val.1‖ ≤ 8*‖U‖ := by
    have h := norm_cylinderPotentialSource_le S hα1
    have h0 := norm_neckC2CoordinateLinear_le S α 0 U.val
    change ‖U.val.1‖ ≤ ‖U‖ at h0
    calc
      _ ≤ _ := hP
      _ ≤ 2*4*‖U.val.1‖ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num)) (norm_nonneg _)
      _ ≤ 8*‖U‖ := by nlinarith only [h0]
  have h3 := norm_neckC2CoordinateLinear_le S α 3 U.val
  have h5 := norm_neckC2CoordinateLinear_le S α 5 U.val
  change ‖U.val.2.2.2.1‖ ≤ ‖U‖ at h3
  change ‖U.val.2.2.2.2.2‖ ≤ ‖U‖ at h5
  calc
    _ ≤ ‖U.val.2.2.2.1‖+‖U.val.2.2.2.2.2‖+‖sourceProduct (cylinderPotentialSource S hα1) U.val.1‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := by linarith

def neckClosedC2JacobiCLM {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) :
    NeckC2HolderJet hS α →L[ℝ] AngularSource S α :=
  (neckClosedC2JacobiLinear hS hα1).mkContinuous 10 (norm_neckClosedC2JacobiLinear_apply_le hS hα1)

theorem neckClosedC2JacobiCLM_values {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (hα1 : (α : ℝ) ≤ 1) (U : NeckC2HolderJet hS α) (p : AngularCylinder S) :
    values (neckClosedC2JacobiCLM hS hα1 U) p =
      values U.val.2.2.2.1 p+values U.val.2.2.2.2.2 p+2*neckPotential p.1.val*values U.val.1 p := rfl

theorem norm_neckClosedC2JacobiCLM_le {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (hα1 : (α : ℝ) ≤ 1) : ‖neckClosedC2JacobiCLM hS hα1‖ ≤ 10 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (norm_neckClosedC2JacobiLinear_apply_le hS hα1)

end Steklov.Realization.Analytic.Neck
