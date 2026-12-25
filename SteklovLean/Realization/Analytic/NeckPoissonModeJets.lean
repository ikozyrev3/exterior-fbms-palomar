module

public import SteklovLean.Realization.Analytic.Holder.CirclePoissonModeResponse
public import SteklovLean.Realization.Analytic.NeckPoissonCompatibleTails

@[expose] public section

/-! # Genuine exponential modes in the complete compatible finite-neck carrier -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder
local instance localInstance_c20c3087_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def leftNeckPoissonMode {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (n : ℕ) (sine : Bool) : NeckC2HolderJet hS α :=
  leftNeckPoissonCLM hS hα0 hα1 (circleC2ModeJet hα1.le n sine)

def rightNeckPoissonMode {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (n : ℕ) (sine : Bool) : NeckC2HolderJet hS α :=
  rightNeckPoissonCLM hS hα0 hα1 (circleC2ModeJet hα1.le n sine)

theorem norm_leftNeckPoissonMode_le {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {n : ℕ} (hn : 1 ≤ n) (sine : Bool) :
    ‖leftNeckPoissonMode hS hα0 hα1 n sine‖ ≤ 2*poissonC2HolderConstant α*(n : ℝ)^2*(n : ℝ)^(α : ℝ) := by
  have hc : 0 ≤ poissonC2HolderConstant α :=
    (norm_nonneg (poissonC2HolderCLM hα0 hα1)).trans (norm_poissonC2HolderCLM_le hα0 hα1)
  have h := ((leftNeckPoissonCLM hS hα0 hα1).le_opNorm (circleC2ModeJet hα1.le n sine)).trans
    (mul_le_mul_of_nonneg_right (norm_leftNeckPoissonCLM_le hS hα0 hα1) (norm_nonneg _))
  exact h.trans ((mul_le_mul_of_nonneg_left (norm_circleC2ModeJet_le hα1.le hn sine) hc).trans_eq (by ring))

theorem norm_rightNeckPoissonMode_le {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {n : ℕ} (hn : 1 ≤ n) (sine : Bool) :
    ‖rightNeckPoissonMode hS hα0 hα1 n sine‖ ≤ 2*poissonC2HolderConstant α*(n : ℝ)^2*(n : ℝ)^(α : ℝ) := by
  have h : rightNeckPoissonMode hS hα0 hα1 n sine =
      neckC2CompatibleReflectionCLM hS α (leftNeckPoissonMode hS hα0 hα1 n sine) := rfl
  rw [h,norm_neckC2CompatibleReflectionCLM_apply]
  exact norm_leftNeckPoissonMode_le hS hα0 hα1 hn sine

theorem leftNeckPoissonMode_value {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (n : ℕ) (sine : Bool) (p : AngularCylinder S) :
    values (leftNeckPoissonMode hS hα0 hα1 n sine).val.1 p =
      Real.exp (-(n : ℝ)*(p.1.val+S))*realAngularMode (2 * Real.pi) sine (n : ℤ) p.2 := by
  rw [leftNeckPoissonMode,leftNeckPoissonCLM_value]
  change circlePoissonFamily (Real.exp (-(S+p.1.val))) (circleC2ModeValue n sine) p.2 = _
  rw [circlePoissonFamily_mode (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (by linarith [p.1.property.1] : -(S+p.1.val) ≤ 0)) n sine]
  change Real.exp (-(S+p.1.val))^n*realAngularMode (2 * Real.pi) sine (n : ℤ) p.2 = _
  rw [← Real.exp_nat_mul]
  congr 2
  ring

theorem rightNeckPoissonMode_value {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (n : ℕ) (sine : Bool) (p : AngularCylinder S) :
    values (rightNeckPoissonMode hS hα0 hα1 n sine).val.1 p =
      Real.exp ((n : ℝ)*(p.1.val-S))*realAngularMode (2 * Real.pi) sine (n : ℤ) p.2 := by
  change values (leftNeckPoissonMode hS hα0 hα1 n sine).val.1 (neckReflectionPoint S p) = _
  rw [leftNeckPoissonMode_value]
  change Real.exp (-(n : ℝ)*(-p.1.val+S))*realAngularMode (2 * Real.pi) sine (n : ℤ) p.2 = _
  congr 2
  ring

end Steklov.Realization.Analytic.Neck
