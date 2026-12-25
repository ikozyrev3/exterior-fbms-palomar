module

public import SteklovLean.Realization.Analytic.NeckNonconstantDtNSpectrum

@[expose] public section

/-! # Genuine neck DtN on exact complete mean-zero Holder boundary carriers -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Interface
local instance localInstance_ba141ea8_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def meanZeroBoundaryPairInclusionCLM (α : ℝ≥0) :
    (CircleMeanZeroC2Jet α × CircleMeanZeroC2Jet α) →L[ℝ] (CircleC2Jet α × CircleC2Jet α) :=
  (circleMeanZeroC2Submodule α).subtypeL.prodMap (circleMeanZeroC2Submodule α).subtypeL

def meanZeroAbsDerivativeCLM {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    CircleMeanZeroC2Jet α →L[ℝ] CircleMeanZeroC1Jet α :=
  ((nonconstantAbsDerivativeCLM hα0 hα1).comp (circleMeanZeroC2Submodule α).subtypeL).codRestrict
    (circleMeanZeroC1Submodule α) (fun f => nonconstantAbsDerivativeCLM_mem_meanZero hα0 hα1 f.val)

def meanZeroNormalTraceCLM (χ : ForceProfileCutoff) {S : ℝ} (hS : firstDNThreshold ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (right : Bool) :
    (CircleMeanZeroC2Jet α × CircleMeanZeroC2Jet α) →L[ℝ] CircleMeanZeroC1Jet α :=
  ((nonconstantNormalTraceCLM χ hS hα0 hα1 right).comp (meanZeroBoundaryPairInclusionCLM α)).codRestrict
    (circleMeanZeroC1Submodule α) (fun p => nonconstantNormalTraceCLM_mem_meanZero χ hS hα0 hα1 right (p.1.val,p.2.val))

def meanZeroErrorCLM (χ : ForceProfileCutoff) {S : ℝ} (hS : firstDNThreshold ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (right : Bool) :
    (CircleMeanZeroC2Jet α × CircleMeanZeroC2Jet α) →L[ℝ] CircleMeanZeroC1Jet α :=
  ((nonconstantDirichletErrorCLM χ hS α hα1.le right).comp (meanZeroBoundaryPairInclusionCLM α)).codRestrict
    (circleMeanZeroC1Submodule α) (fun p => nonconstantDirichletErrorCLM_mem_meanZero χ hS hα0 hα1 right (p.1.val,p.2.val))

def meanZeroPrincipalEndCLM {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (right : Bool) :
    (CircleMeanZeroC2Jet α × CircleMeanZeroC2Jet α) →L[ℝ] CircleMeanZeroC1Jet α :=
  (meanZeroAbsDerivativeCLM hα0 hα1).comp
    (if right then ContinuousLinearMap.snd ℝ _ _ else ContinuousLinearMap.fst ℝ _ _)

set_option maxHeartbeats 800000 in
theorem meanZeroNormalTraceCLM_eq_principal_add_error (χ : ForceProfileCutoff) {S : ℝ}
    (hS : firstDNThreshold ≤ S) {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (right : Bool) :
    meanZeroNormalTraceCLM χ hS hα0 hα1 right =
      meanZeroPrincipalEndCLM hα0 hα1 right+meanZeroErrorCLM χ hS hα0 hα1 right := by
  apply ContinuousLinearMap.ext
  intro p
  apply Subtype.ext
  apply circleC1Jet_ext_value
  intro θ
  cases right
  · change values (nonconstantNormalTraceCLM χ hS hα0 hα1 false (p.1.val,p.2.val)).val.1 θ =
      values (nonconstantAbsDerivativeCLM hα0 hα1 p.1.val).val.1 θ+
        values (nonconstantDirichletErrorCLM χ hS α hα1.le false (p.1.val,p.2.val)).val.1 θ
    have he := nonconstantNormalTraceCLM_error_value χ hS hα0 hα1 p.1.val p.2.val false θ
    simp only [Bool.false_eq_true,ite_false] at he
    have hp := nonconstantAbsDerivativeCLM_value hα0 hα1 p.1.val θ
    linarith only [he,hp]
  · change values (nonconstantNormalTraceCLM χ hS hα0 hα1 true (p.1.val,p.2.val)).val.1 θ =
      values (nonconstantAbsDerivativeCLM hα0 hα1 p.2.val).val.1 θ+
        values (nonconstantDirichletErrorCLM χ hS α hα1.le true (p.1.val,p.2.val)).val.1 θ
    have he := nonconstantNormalTraceCLM_error_value χ hS hα0 hα1 p.1.val p.2.val true θ
    simp only [ite_true] at he
    have hp := nonconstantAbsDerivativeCLM_value hα0 hα1 p.2.val θ
    linarith only [he,hp]

theorem norm_meanZeroErrorCLM_le (χ : ForceProfileCutoff) {S : ℝ}
    (hS : firstDNThreshold ≤ S) {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (right : Bool) :
    ‖meanZeroErrorCLM χ hS hα0 hα1 right‖ ≤ nonconstantDirichletErrorConstant*(1+S)*Real.exp (-2*S) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by
    have hc := nonconstantDirichletErrorConstant_pos
    have hs := firstDNThreshold_one_le.trans hS
    positivity)
  intro p
  exact (nonconstantDirichletErrorCLM χ hS α hα1.le right).le_of_opNorm_le
    (norm_nonconstantDirichletErrorCLM_le χ hS α hα1.le right) (p.1.val,p.2.val)


set_option maxHeartbeats 800000 in
def meanZeroDtNCLM (χ : ForceProfileCutoff) {S : ℝ} (hS : firstDNThreshold ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    (CircleMeanZeroC2Jet α × CircleMeanZeroC2Jet α) →L[ℝ] (CircleMeanZeroC1Jet α × CircleMeanZeroC1Jet α) :=
  (meanZeroNormalTraceCLM χ hS hα0 hα1 false).prod (meanZeroNormalTraceCLM χ hS hα0 hα1 true)

def meanZeroAbsDerivativePairCLM {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    (CircleMeanZeroC2Jet α × CircleMeanZeroC2Jet α) →L[ℝ] (CircleMeanZeroC1Jet α × CircleMeanZeroC1Jet α) :=
  (meanZeroAbsDerivativeCLM hα0 hα1).prodMap (meanZeroAbsDerivativeCLM hα0 hα1)

def meanZeroDtNErrorCLM (χ : ForceProfileCutoff) {S : ℝ} (hS : firstDNThreshold ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    (CircleMeanZeroC2Jet α × CircleMeanZeroC2Jet α) →L[ℝ] (CircleMeanZeroC1Jet α × CircleMeanZeroC1Jet α) :=
  (meanZeroErrorCLM χ hS hα0 hα1 false).prod (meanZeroErrorCLM χ hS hα0 hα1 true)

set_option maxHeartbeats 800000 in
theorem meanZeroDtNCLM_eq_principal_add_error (χ : ForceProfileCutoff) {S : ℝ}
    (hS : firstDNThreshold ≤ S) {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    meanZeroDtNCLM χ hS hα0 hα1 = meanZeroAbsDerivativePairCLM hα0 hα1+meanZeroDtNErrorCLM χ hS hα0 hα1 := by
  apply ContinuousLinearMap.ext
  intro p
  apply Prod.ext
  · apply Subtype.ext
    apply circleC1Jet_ext_value
    intro θ
    exact congrArg (fun u : CircleMeanZeroC1Jet α => values u.val.val.1 θ)
      (DFunLike.congr_fun (meanZeroNormalTraceCLM_eq_principal_add_error χ hS hα0 hα1 false) p)
  · apply Subtype.ext
    apply circleC1Jet_ext_value
    intro θ
    exact congrArg (fun u : CircleMeanZeroC1Jet α => values u.val.val.1 θ)
      (DFunLike.congr_fun (meanZeroNormalTraceCLM_eq_principal_add_error χ hS hα0 hα1 true) p)

theorem norm_meanZeroDtNErrorCLM_le (χ : ForceProfileCutoff) {S : ℝ}
    (hS : firstDNThreshold ≤ S) {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    ‖meanZeroDtNErrorCLM χ hS hα0 hα1‖ ≤ nonconstantDirichletErrorConstant*(1+S)*Real.exp (-2*S) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by
    have hc := nonconstantDirichletErrorConstant_pos
    have hs := firstDNThreshold_one_le.trans hS
    positivity)
  intro p
  change max ‖meanZeroErrorCLM χ hS hα0 hα1 false p‖ ‖meanZeroErrorCLM χ hS hα0 hα1 true p‖ ≤ _
  exact max_le
    ((meanZeroErrorCLM χ hS hα0 hα1 false).le_of_opNorm_le (norm_meanZeroErrorCLM_le χ hS hα0 hα1 false) p)
    ((meanZeroErrorCLM χ hS hα0 hα1 true).le_of_opNorm_le (norm_meanZeroErrorCLM_le χ hS hα0 hα1 true) p)

end Steklov.Realization.Analytic.Neck
