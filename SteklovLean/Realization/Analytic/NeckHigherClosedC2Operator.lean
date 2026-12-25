module

public import SteklovLean.Realization.Analytic.NeckC2HolderJetExt
public import SteklovLean.Realization.Analytic.NeckGlobalModeLinearity
public import SteklovLean.Realization.Analytic.NeckHigherClosedC2Jet

@[expose] public section

/-! The actual uniformly bounded higher solution operator into compatible closed C2,alpha jets. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder

theorem higherAngularSum_add {S : ℝ} (hS : 0 < S) {α : ℝ≥0}
    (q r : AngularSource S α) (p : AngularCylinder S) :
    higherAngularSum hS.le (q+r) p = higherAngularSum hS.le q p+higherAngularSum hS.le r p := by
  have ht (n : ℕ) : higherAngularTerm hS.le (q+r) n p =
      higherAngularTerm hS.le q n p+higherAngularTerm hS.le r n p := by
    unfold higherAngularTerm
    rw [angularParticularMode_add_global,angularParticularMode_add_global]
    ring
  simp only [higherAngularSum,ht]
  exact (summable_higherAngularTerm hS q p).tsum_add (summable_higherAngularTerm hS r p)

theorem higherAngularSum_smul {S : ℝ} (hS : 0 < S) {α : ℝ≥0}
    (q : AngularSource S α) (c : ℝ) (p : AngularCylinder S) :
    higherAngularSum hS.le (c • q) p = c*higherAngularSum hS.le q p := by
  have ht (n : ℕ) : higherAngularTerm hS.le (c • q) n p = c*higherAngularTerm hS.le q n p := by
    unfold higherAngularTerm
    rw [angularParticularMode_smul_global,angularParticularMode_smul_global]
    ring
  simp only [higherAngularSum,ht]
  exact tsum_mul_left

theorem higherClosedC2HolderJet_add {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q r : AngularSource S α) :
    higherClosedC2HolderJet hS hα0 hα1 (q+r) =
      higherClosedC2HolderJet hS hα0 hα1 q+higherClosedC2HolderJet hS hα0 hα1 r := by
  apply neckC2HolderJet_ext_value (show 0 < S by linarith)
  intro p
  exact higherAngularSum_add (show 0 < S by linarith) q r p

theorem higherClosedC2HolderJet_smul {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : AngularSource S α) (c : ℝ) :
    higherClosedC2HolderJet hS hα0 hα1 (c • q) = c • higherClosedC2HolderJet hS hα0 hα1 q := by
  apply neckC2HolderJet_ext_value (show 0 < S by linarith)
  intro p
  exact higherAngularSum_smul (show 0 < S by linarith) q c p

def higherClosedC2Linear {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    AngularSource S α →ₗ[ℝ] NeckC2HolderJet (show 0 ≤ S by linarith) α where
  toFun := higherClosedC2HolderJet hS hα0 hα1
  map_add' := higherClosedC2HolderJet_add hS hα0 hα1
  map_smul' := by intro c q; exact higherClosedC2HolderJet_smul hS hα0 hα1 q c

def higherClosedC2CLM {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    AngularSource S α →L[ℝ] NeckC2HolderJet (show 0 ≤ S by linarith) α :=
  (higherClosedC2Linear hS hα0 hα1).mkContinuous (higherClosedC2HolderConstant α)
    (norm_higherClosedC2HolderJet_le hS hα0 hα1)

theorem higherClosedC2HolderConstant_nonneg (α : ℝ≥0) : 0 ≤ higherClosedC2HolderConstant α := by
  unfold higherClosedC2HolderConstant
  exact ((mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) higherAngularC0Constant_nonneg).trans
    (le_max_left _ _)).trans (le_max_left _ _)


end Steklov.Realization.Analytic.Neck
