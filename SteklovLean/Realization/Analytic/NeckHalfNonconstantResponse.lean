module

public import SteklovLean.Realization.Analytic.NeckHalfC2Equivalence
public import SteklovLean.Realization.Analytic.NeckHalfNormalSymmetrization
public import SteklovLean.Realization.Analytic.NeckNonconstantDtNOperator

@[expose] public section

/-! Actual symmetrized nonconstant neck response on half Neumann carriers.
For arbitrary data this is the projected nonconstant response; exact Dirichlet
endpoint data still require the separate mean-zero adapter. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Interface

def halfNeumannBoundaryExtensionCLM (α : ℝ≥0) :
    (HalfNeumannC2Jet α × HalfNeumannC2Jet α) →L[ℝ] (CircleC2Jet α × CircleC2Jet α) :=
  let E := (evenCircleC2Submodule α).subtypeL.comp (halfNeumannC2EvenExtensionCLM α)
  E.prodMap E

theorem norm_halfNeumannBoundaryExtensionCLM_apply_le (α : ℝ≥0)
    (p : HalfNeumannC2Jet α × HalfNeumannC2Jet α) :
    ‖halfNeumannBoundaryExtensionCLM α p‖≤halfNeumannC2ExtensionConstant*‖p‖ := by
  have hc : 0≤halfNeumannC2ExtensionConstant := by unfold halfNeumannC2ExtensionConstant; positivity
  change max ‖halfNeumannC2EvenExtensionCLM α p.1‖ ‖halfNeumannC2EvenExtensionCLM α p.2‖≤_
  exact max_le
    ((norm_halfNeumannC2CircleExtension_le p.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le p) hc))
    ((norm_halfNeumannC2CircleExtension_le p.2).trans (mul_le_mul_of_nonneg_left (norm_snd_le p) hc))

def halfNonconstantCompatibleCLM (χ : ForceProfileCutoff) {S : ℝ} (hS : firstDNThreshold≤S)
    {α : ℝ≥0} (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) :
    (HalfNeumannC2Jet α × HalfNeumannC2Jet α) →L[ℝ]
      neckAngularInvariantJetSubmodule (zero_le_one.trans (firstDNThreshold_one_le.trans hS)) α :=
  (neckAngularInvariantProjectionCLM _ α).comp
    ((nonconstantCompatibleCLM χ hS hα0 hα1).comp (halfNeumannBoundaryExtensionCLM α))

def halfNonconstantNormalTraceCLM (χ : ForceProfileCutoff) {S : ℝ} (hS : firstDNThreshold≤S)
    {α : ℝ≥0} (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (right : Bool) :
    (HalfNeumannC2Jet α × HalfNeumannC2Jet α) →L[ℝ] HalfNeumannC1Jet α :=
  (neckHalfC1NormalTraceCLM (lt_of_lt_of_le zero_lt_one (firstDNThreshold_one_le.trans hS)) α right).comp
    (halfNonconstantCompatibleCLM χ hS hα0 hα1)

def halfNonconstantPrincipalEndCLM {α : ℝ≥0} (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (right : Bool) :
    (HalfNeumannC2Jet α × HalfNeumannC2Jet α) →L[ℝ] HalfNeumannC1Jet α :=
  (circleC1HalfNeumannRestrictionCLM α).comp
    ((nonconstantPrincipalEndCLM hα0 hα1 right).comp (halfNeumannBoundaryExtensionCLM α))

def halfNonconstantErrorCLM (χ : ForceProfileCutoff) {S : ℝ} (hS : firstDNThreshold≤S)
    {α : ℝ≥0} (_hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (right : Bool) :
    (HalfNeumannC2Jet α × HalfNeumannC2Jet α) →L[ℝ] HalfNeumannC1Jet α :=
  (circleC1HalfNeumannRestrictionCLM α).comp
    ((nonconstantDirichletErrorCLM χ hS α hα1.le right).comp (halfNeumannBoundaryExtensionCLM α))

theorem halfNonconstantNormalTraceCLM_eq_restriction (χ : ForceProfileCutoff) {S : ℝ}
    (hS : firstDNThreshold≤S) {α : ℝ≥0} (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (right : Bool)
    (p : HalfNeumannC2Jet α × HalfNeumannC2Jet α) :
    halfNonconstantNormalTraceCLM χ hS hα0 hα1 right p = circleC1HalfNeumannRestrictionCLM α
      (nonconstantNormalTraceCLM χ hS hα0 hα1 right (halfNeumannBoundaryExtensionCLM α p)) := by
  exact DFunLike.congr_fun (neckHalfC1NormalTraceCLM_neumannProjection
    (lt_of_lt_of_le zero_lt_one (firstDNThreshold_one_le.trans hS)) α right)
    (nonconstantCompatibleCLM χ hS hα0 hα1 (halfNeumannBoundaryExtensionCLM α p))

set_option maxHeartbeats 800000 in
theorem halfNonconstantNormalTraceCLM_eq_principal_add_error (χ : ForceProfileCutoff) {S : ℝ}
    (hS : firstDNThreshold≤S) {α : ℝ≥0} (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (right : Bool) :
    halfNonconstantNormalTraceCLM χ hS hα0 hα1 right =
      halfNonconstantPrincipalEndCLM hα0 hα1 right+halfNonconstantErrorCLM χ hS hα0 hα1 right := by
  apply ContinuousLinearMap.ext
  intro p
  let q := halfNeumannBoundaryExtensionCLM α p
  let R := circleC1HalfNeumannRestrictionCLM α
  have h := DFunLike.congr_fun
    (nonconstantNormalTraceCLM_eq_principal_add_error χ hS hα0 hα1 right) q
  calc
    _ = R (nonconstantNormalTraceCLM χ hS hα0 hα1 right q) :=
      halfNonconstantNormalTraceCLM_eq_restriction χ hS hα0 hα1 right p
    _ = R (nonconstantPrincipalEndCLM hα0 hα1 right q+
        nonconstantDirichletErrorCLM χ hS α hα1.le right q) := congrArg R h
    _ = R (nonconstantPrincipalEndCLM hα0 hα1 right q)+
        R (nonconstantDirichletErrorCLM χ hS α hα1.le right q) := R.map_add _ _
    _ = _ := rfl

theorem norm_halfNonconstantErrorCLM_apply_le (χ : ForceProfileCutoff) {S : ℝ}
    (hS : firstDNThreshold≤S) {α : ℝ≥0} (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (right : Bool)
    (p : HalfNeumannC2Jet α × HalfNeumannC2Jet α) :
    ‖halfNonconstantErrorCLM χ hS hα0 hα1 right p‖≤
      (halfNeumannC2ExtensionConstant*(nonconstantDirichletErrorConstant*(1+S)*Real.exp (-2*S)))*‖p‖ := by
  let D := nonconstantDirichletErrorConstant*(1+S)*Real.exp (-2*S)
  have hD : 0≤D := by
    have hs := firstDNThreshold_one_le.trans hS
    have hc := nonconstantDirichletErrorConstant_pos
    dsimp [D]
    positivity
  apply (norm_circleC1HalfNeumannRestrictionCLM_apply_le α _).trans
  calc
    _ ≤ D*‖halfNeumannBoundaryExtensionCLM α p‖ :=
      (nonconstantDirichletErrorCLM χ hS α hα1.le right).le_of_opNorm_le
        (norm_nonconstantDirichletErrorCLM_le χ hS α hα1.le right) _
    _ ≤ D*(halfNeumannC2ExtensionConstant*‖p‖) :=
      mul_le_mul_of_nonneg_left (norm_halfNeumannBoundaryExtensionCLM_apply_le α p) hD
    _ = _ := by dsimp [D]; ring

end Steklov.Realization.Analytic.Neck
