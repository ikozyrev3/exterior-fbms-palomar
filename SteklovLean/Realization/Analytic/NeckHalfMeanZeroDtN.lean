module

public import SteklovLean.Realization.Analytic.NeckHalfMeanZeroC1
public import SteklovLean.Realization.Analytic.NeckHalfMeanZeroC2

@[expose] public section

/-! Actual half DtN on complete mean-zero C2/C1 Neumann carriers. The principal
map is transported from the full operator; direct half Fourier identification
and global geometric norm adapters are separate obligations. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Interface

theorem halfNonconstantNormalTraceCLM_mem_meanZero (χ : ForceProfileCutoff) {S : ℝ}
    (hS : firstDNThreshold≤S) {α : ℝ≥0} (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (right : Bool) (p : HalfNeumannC2Jet α × HalfNeumannC2Jet α) :
    halfNonconstantNormalTraceCLM χ hS hα0 hα1 right p∈halfMeanZeroC1Submodule α := by
  change halfNeumannC1MeanCLM α _=0
  rw [halfNonconstantNormalTraceCLM_eq_restriction,halfNeumannC1MeanCLM_neumannRestriction]
  exact nonconstantNormalTraceCLM_mem_meanZero χ hS hα0 hα1 right _

set_option maxHeartbeats 800000 in
theorem halfNonconstantPrincipalEndCLM_mem_meanZero {α : ℝ≥0}
    (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (right : Bool)
    (p : HalfNeumannC2Jet α × HalfNeumannC2Jet α) :
    halfNonconstantPrincipalEndCLM hα0 hα1 right p∈halfMeanZeroC1Submodule α := by
  change halfNeumannC1MeanCLM α
    (circleC1HalfNeumannRestrictionCLM α
      (nonconstantPrincipalEndCLM hα0 hα1 right (halfNeumannBoundaryExtensionCLM α p)))=0
  rw [halfNeumannC1MeanCLM_neumannRestriction,nonconstantPrincipalEndCLM_apply]
  exact nonconstantAbsDerivativeCLM_mem_meanZero hα0 hα1 _

theorem halfNonconstantErrorCLM_mem_meanZero (χ : ForceProfileCutoff) {S : ℝ}
    (hS : firstDNThreshold≤S) {α : ℝ≥0} (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (right : Bool) (p : HalfNeumannC2Jet α × HalfNeumannC2Jet α) :
    halfNonconstantErrorCLM χ hS hα0 hα1 right p∈halfMeanZeroC1Submodule α := by
  change halfNeumannC1MeanCLM α
    (circleC1HalfNeumannRestrictionCLM α
      (nonconstantDirichletErrorCLM χ hS α hα1.le right (halfNeumannBoundaryExtensionCLM α p)))=0
  rw [halfNeumannC1MeanCLM_neumannRestriction]
  exact nonconstantDirichletErrorCLM_mem_meanZero χ hS hα0 hα1 right _

set_option maxHeartbeats 800000 in
def halfMeanZeroNormalTraceCLM (χ : ForceProfileCutoff) {S : ℝ}
    (hS : firstDNThreshold≤S) {α : ℝ≥0} (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (right : Bool) :
    (HalfMeanZeroC2Jet α × HalfMeanZeroC2Jet α) →L[ℝ] HalfMeanZeroC1Jet α :=
  ((halfNonconstantNormalTraceCLM χ hS hα0 hα1 right).comp (halfMeanZeroBoundaryInclusionCLM α)).codRestrict
    (halfMeanZeroC1Submodule α) (fun p => halfNonconstantNormalTraceCLM_mem_meanZero χ hS hα0 hα1 right (p.1.val,p.2.val))

set_option maxHeartbeats 800000 in
def halfMeanZeroPrincipalEndCLM {α : ℝ≥0}
    (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (right : Bool) :
    (HalfMeanZeroC2Jet α × HalfMeanZeroC2Jet α) →L[ℝ] HalfMeanZeroC1Jet α :=
  ((halfNonconstantPrincipalEndCLM hα0 hα1 right).comp (halfMeanZeroBoundaryInclusionCLM α)).codRestrict
    (halfMeanZeroC1Submodule α) (fun p => halfNonconstantPrincipalEndCLM_mem_meanZero hα0 hα1 right (p.1.val,p.2.val))

def halfMeanZeroErrorCLM (χ : ForceProfileCutoff) {S : ℝ}
    (hS : firstDNThreshold≤S) {α : ℝ≥0} (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (right : Bool) :
    (HalfMeanZeroC2Jet α × HalfMeanZeroC2Jet α) →L[ℝ] HalfMeanZeroC1Jet α :=
  ((halfNonconstantErrorCLM χ hS hα0 hα1 right).comp (halfMeanZeroBoundaryInclusionCLM α)).codRestrict
    (halfMeanZeroC1Submodule α) (fun p => halfNonconstantErrorCLM_mem_meanZero χ hS hα0 hα1 right (p.1.val,p.2.val))

set_option maxHeartbeats 800000 in
theorem halfMeanZeroNormalTraceCLM_eq_principal_add_error (χ : ForceProfileCutoff) {S : ℝ}
    (hS : firstDNThreshold≤S) {α : ℝ≥0} (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (right : Bool) :
    halfMeanZeroNormalTraceCLM χ hS hα0 hα1 right =
      halfMeanZeroPrincipalEndCLM hα0 hα1 right+halfMeanZeroErrorCLM χ hS hα0 hα1 right := by
  apply ContinuousLinearMap.ext
  intro p
  apply Subtype.ext
  exact DFunLike.congr_fun (halfNonconstantNormalTraceCLM_eq_principal_add_error χ hS hα0 hα1 right)
    (p.1.val,p.2.val)

theorem norm_halfMeanZeroErrorCLM_le (χ : ForceProfileCutoff) {S : ℝ}
    (hS : firstDNThreshold≤S) {α : ℝ≥0} (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (right : Bool) :
    ‖halfMeanZeroErrorCLM χ hS hα0 hα1 right‖≤
      halfNeumannC2ExtensionConstant*(nonconstantDirichletErrorConstant*(1+S)*Real.exp (-2*S)) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by
    have hc := nonconstantDirichletErrorConstant_pos
    have hs := firstDNThreshold_one_le.trans hS
    have he : 0<halfNeumannC2ExtensionConstant := by unfold halfNeumannC2ExtensionConstant; positivity
    positivity)
  intro p
  exact norm_halfNonconstantErrorCLM_apply_le χ hS hα0 hα1 right (p.1.val,p.2.val)


def halfMeanZeroDtNErrorCLM (χ : ForceProfileCutoff) {S : ℝ}
    (hS : firstDNThreshold≤S) {α : ℝ≥0} (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) :
    (HalfMeanZeroC2Jet α × HalfMeanZeroC2Jet α) →L[ℝ] (HalfMeanZeroC1Jet α × HalfMeanZeroC1Jet α) :=
  (halfMeanZeroErrorCLM χ hS hα0 hα1 false).prod (halfMeanZeroErrorCLM χ hS hα0 hα1 true)


theorem norm_halfMeanZeroDtNErrorCLM_le (χ : ForceProfileCutoff) {S : ℝ}
    (hS : firstDNThreshold≤S) {α : ℝ≥0} (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) :
    ‖halfMeanZeroDtNErrorCLM χ hS hα0 hα1‖≤
      halfNeumannC2ExtensionConstant*(nonconstantDirichletErrorConstant*(1+S)*Real.exp (-2*S)) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by
    have hc := nonconstantDirichletErrorConstant_pos
    have hs := firstDNThreshold_one_le.trans hS
    have he : 0<halfNeumannC2ExtensionConstant := by unfold halfNeumannC2ExtensionConstant; positivity
    positivity)
  intro p
  change max ‖halfMeanZeroErrorCLM χ hS hα0 hα1 false p‖ ‖halfMeanZeroErrorCLM χ hS hα0 hα1 true p‖≤_
  exact max_le
    ((halfMeanZeroErrorCLM χ hS hα0 hα1 false).le_of_opNorm_le (norm_halfMeanZeroErrorCLM_le χ hS hα0 hα1 false) p)
    ((halfMeanZeroErrorCLM χ hS hα0 hα1 true).le_of_opNorm_le (norm_halfMeanZeroErrorCLM_le χ hS hα0 hα1 true) p)


end Steklov.Realization.Analytic.Neck
