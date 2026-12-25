module

public import SteklovLean.Realization.Analytic.FilledCylinderPositiveHigherC2Bound
public import SteklovLean.Realization.Analytic.FilledFirstPositiveCompleteC2Jet

@[expose] public section

/-! The full actual Green candidate, after subtracting its end constant,
in the complete weighted closed-cylinder C2 Holder carrier. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck

def filledCylinderPositiveCompleteC2Constant (a c : ℝ) (α : ℝ≥0) (δ : ℝ) : ℝ :=
  6*(75+9152*(2/δ+1/δ^2))+12*(90+220*filledFirstPositiveSizeConstant c δ)+
    |filledCylinderPositiveHigherC2Constant a α δ|

theorem exists_filledCylinderCandidate_positive_complete_C2_bound {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 0<c)
    (hd0 : d≠0) (ha : 0≤a) (hδ : 0<δ) (hδ1 : δ<1)
    (hw : zeroField a=c) (hcritical : d=1-2*c^2) (f : FilledCylinderSource a α) :
    ∃ U : FilledC2HolderJet a α,
      (∀ p, values (U.val 0) p=Real.exp (δ*p.1.val)*
        (filledCylinderCandidate hα c d δ f p-filledCylinderEndConstant hα c d δ f)) ∧
      |filledCylinderEndConstant hα c d δ f|+‖U‖≤
        filledCylinderPositiveCompleteC2Constant a c α δ*(1+|d|⁻¹)*‖f‖ := by
  have hcabs : |c|≤1 := by
    rw [← hw]
    exact abs_zeroField_le a
  obtain ⟨Z,hZ,nZ⟩ := exists_filledCylinderZero_complete_C2_jet hd0 hcabs ha hδ
    (by linarith : δ≤2) hα hα1.le f
  obtain ⟨C,hC,nC⟩ := exists_filledCylinderFirst_positive_complete_C2_jet hα hα1.le hc ha hw hδ.le hδ1 f false
  obtain ⟨S,hS,nS⟩ := exists_filledCylinderFirst_positive_complete_C2_jet hα hα1.le hc ha hw hδ.le hδ1 f true
  let H := filledCylinderWeightedHigherFiniteC2Jet_positive hα hα1 hc hcritical ha hδ.le hδ1 hw f
  have nH := norm_filledCylinderWeightedHigherFiniteC2Jet_positive hα hα1 hc hcritical ha hδ.le hδ1 hw f
  let U : FilledC2HolderJet a α := Z+C+S+H
  refine ⟨U,?_,?_⟩
  · intro p
    change values (Z.val 0) p+values (C.val 0) p+values (S.val 0) p+values (H.val 0) p=_
    rw [hZ,hC,hS]
    rw [filledCylinderCandidate_weighted_residual hα f p]
    rfl
  · have nU : ‖U‖≤‖Z‖+‖C‖+‖S‖+‖H‖ := by
      change ‖Z+C+S+H‖≤_
      linarith only [norm_add_le Z C,norm_add_le (Z+C) S,norm_add_le (Z+C+S) H]
    have hF : 0≤90+220*filledFirstPositiveSizeConstant c δ := by
      positivity [filledFirstPositiveSizeConstant_nonneg hc hδ1]
    have hnorm : 0≤‖f‖ := norm_nonneg f
    have hi : 0≤|d|⁻¹ := by positivity
    have hHigher := mul_le_mul_of_nonneg_right
      (le_abs_self (filledCylinderPositiveHigherC2Constant a α δ)) hnorm
    have hExtra : 0≤(12*(90+220*filledFirstPositiveSizeConstant c δ)+
        |filledCylinderPositiveHigherC2Constant a α δ|)*|d|⁻¹*‖f‖ :=
      mul_nonneg (mul_nonneg (add_nonneg (mul_nonneg (by norm_num) hF) (abs_nonneg _)) hi) hnorm
    change ‖H‖≤filledCylinderPositiveHigherC2Constant a α δ*‖f‖ at nH
    change |filledCylinderEndConstant hα c d δ f|+‖Z‖≤_ at nZ
    unfold filledCylinderPositiveCompleteC2Constant
    nlinarith only [nU,nZ,nC,nS,nH,hHigher,hExtra]
end Steklov.Realization.Analytic
