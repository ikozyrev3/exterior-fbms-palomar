module

public import SteklovLean.Realization.Analytic.NeckC2HolderJetReflection
public import SteklovLean.Realization.Analytic.NeckPoissonRestrictionCompatibility

@[expose] public section

/-! # True left and right Poisson tails in the complete compatible neck C²,α carrier -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set
local instance localInstance_5ae900c0_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def leftNeckPoissonCLM {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) : CircleC2Jet α →L[ℝ] NeckC2HolderJet hS α :=
  (leftNeckPoissonAmbientCLM S hα0 hα1).codRestrict (neckC2JetSubmodule hS α)
    (fun f => leftNeckPoissonAmbientCLM_mem hS hα0 hα1 f)

def rightNeckPoissonCLM {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) : CircleC2Jet α →L[ℝ] NeckC2HolderJet hS α :=
  (neckC2CompatibleReflectionCLM hS α).comp (leftNeckPoissonCLM hS hα0 hα1)

theorem norm_leftNeckPoissonCLM_le {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) : ‖leftNeckPoissonCLM hS hα0 hα1‖ ≤ poissonC2HolderConstant α := by
  apply ContinuousLinearMap.opNorm_le_bound _
    ((norm_nonneg (poissonC2HolderCLM hα0 hα1)).trans (norm_poissonC2HolderCLM_le hα0 hα1))
  intro f
  change ‖leftNeckPoissonAmbientCLM S hα0 hα1 f‖ ≤ _
  exact ((leftNeckPoissonAmbientCLM S hα0 hα1).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right (norm_leftNeckPoissonAmbientCLM_le S hα0 hα1) (norm_nonneg f))

theorem norm_rightNeckPoissonCLM_le {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) : ‖rightNeckPoissonCLM hS hα0 hα1‖ ≤ poissonC2HolderConstant α := by
  apply ContinuousLinearMap.opNorm_le_bound _
    ((norm_nonneg (poissonC2HolderCLM hα0 hα1)).trans (norm_poissonC2HolderCLM_le hα0 hα1))
  intro f
  change ‖neckC2CompatibleReflectionCLM hS α (leftNeckPoissonCLM hS hα0 hα1 f)‖ ≤ _
  rw [norm_neckC2CompatibleReflectionCLM_apply]
  exact ((leftNeckPoissonCLM hS hα0 hα1).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right (norm_leftNeckPoissonCLM_le hS hα0 hα1) (norm_nonneg f))

@[simp] theorem leftNeckPoissonCLM_value {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (f : CircleC2Jet α) (p : AngularCylinder S) :
    values (leftNeckPoissonCLM hS hα0 hα1 f).val.1 p = halfCylinderPoisson f.val.1 (neckLeftPoissonPoint S p) :=
  (leftNeckPoissonAmbientCLM_values S hα0 hα1 f p).1

@[simp] theorem rightNeckPoissonCLM_value {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (f : CircleC2Jet α) (p : AngularCylinder S) :
    values (rightNeckPoissonCLM hS hα0 hα1 f).val.1 p =
      halfCylinderPoisson f.val.1 (neckLeftPoissonPoint S (neckReflectionPoint S p)) :=
  leftNeckPoissonCLM_value hS hα0 hα1 f (neckReflectionPoint S p)


/-- The leading principal two-end Poisson continuation. Exact finite-neck
boundary matching still requires the separately constructed remainders. -/
def principalFinitePoissonCLM {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    (CircleC2Jet α × CircleC2Jet α) →L[ℝ] NeckC2HolderJet hS α :=
  (leftNeckPoissonCLM hS hα0 hα1).comp (ContinuousLinearMap.fst ℝ _ _) +
    (rightNeckPoissonCLM hS hα0 hα1).comp (ContinuousLinearMap.snd ℝ _ _)

theorem norm_principalFinitePoissonCLM_le {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    ‖principalFinitePoissonCLM hS hα0 hα1‖ ≤ 2*poissonC2HolderConstant α := by
  have hc : 0 ≤ poissonC2HolderConstant α :=
    (norm_nonneg (poissonC2HolderCLM hα0 hα1)).trans (norm_poissonC2HolderCLM_le hα0 hα1)
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by norm_num) hc)
  intro fg
  change ‖leftNeckPoissonCLM hS hα0 hα1 fg.1+rightNeckPoissonCLM hS hα0 hα1 fg.2‖ ≤ _
  have hL := ((leftNeckPoissonCLM hS hα0 hα1).le_opNorm fg.1).trans
    (mul_le_mul_of_nonneg_right (norm_leftNeckPoissonCLM_le hS hα0 hα1) (norm_nonneg fg.1))
  have hR := ((rightNeckPoissonCLM hS hα0 hα1).le_opNorm fg.2).trans
    (mul_le_mul_of_nonneg_right (norm_rightNeckPoissonCLM_le hS hα0 hα1) (norm_nonneg fg.2))
  exact ((norm_add_le _ _).trans (add_le_add hL hR)).trans
    ((add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le fg) hc)
      (mul_le_mul_of_nonneg_left (norm_snd_le fg) hc)).trans_eq (by ring))

theorem principalFinitePoissonCLM_value {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (f g : CircleC2Jet α) (p : AngularCylinder S) :
    values (principalFinitePoissonCLM hS hα0 hα1 (f,g)).val.1 p =
      halfCylinderPoisson f.val.1 (neckLeftPoissonPoint S p) +
      halfCylinderPoisson g.val.1 (neckLeftPoissonPoint S (neckReflectionPoint S p)) := by
  change values (leftNeckPoissonCLM hS hα0 hα1 f).val.1 p+
    values (rightNeckPoissonCLM hS hα0 hα1 g).val.1 p = _
  rw [leftNeckPoissonCLM_value,rightNeckPoissonCLM_value]

end Steklov.Realization.Analytic.Neck
