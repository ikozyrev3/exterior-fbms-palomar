module

public import SteklovLean.Realization.Analytic.NeckH2JetSpace
public import SteklovLean.Realization.Analytic.NeckHigherNormalTrace
public import SteklovLean.Realization.Analytic.NeckNonconstantErrorOperator

@[expose] public section

/-! # Actual normal trace of the combined first/higher continuous height
The combined height and radial field are genuine continuous cylinder maps.
Endpoint derivatives are proved relative to the closed radial interval.
-/
open scoped NNReal
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder Interface

theorem hasDerivWithinAt_continued_classical_restriction {S : ℝ} (hS : 0 ≤ S)
    (F : ClassicalCylinderField) (t : Set.Icc (-S) S) (θ : AddCircle (2 * Real.pi)) :
    HasDerivWithinAt (fun x => continuedCylinderMap hS (restrictRealCylinder F.value) x θ)
      (F.radial (t, θ)) (Set.Icc (-S) S) t := by
  apply (F.radial_deriv θ t).hasDerivWithinAt.congr_of_mem _ t.property
  intro x hx
  change F.value ((Set.projIcc (-S) S (by linarith) x : ℝ), θ) = F.value (x, θ)
  rw [Set.projIcc_of_mem _ hx]

def nonconstantDirichletHeight (χ : ForceProfileCutoff) (S : ℝ) {α : ℝ≥0} (f g : CircleC2Jet α) :
    C(AngularCylinder S, ℝ) :=
  restrictRealCylinder (firstDirichletClassicalField χ S f g).value + homogeneousHigherSumAll S f g

def nonconstantDirichletRadial (χ : ForceProfileCutoff) (S : ℝ) {α : ℝ≥0} (f g : CircleC2Jet α) :
    C(AngularCylinder S, ℝ) :=
  restrictRealCylinder (firstDirichletClassicalField χ S f g).radial + homogeneousHigherRadialSumAll S f g

theorem hasDerivWithinAt_nonconstantDirichletHeight_endpoint (χ : ForceProfileCutoff) {S : ℝ}
    (hS : 1 ≤ S) {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα : (α : ℝ) ≤ 1)
    (f g : CircleC2Jet α) (right : Bool) (θ : AddCircle (2 * Real.pi)) :
    HasDerivWithinAt
      (fun x => continuedCylinderMap (show 0 ≤ S by linarith) (nonconstantDirichletHeight χ S f g) x θ)
      (nonconstantDirichletRadial χ S f g (cylinderEndpoint (show 0 < S by linarith) right, θ))
      (Set.Icc (-S) S) (if right then S else -S) := by
  have hfirst := hasDerivWithinAt_continued_classical_restriction (show 0 ≤ S by linarith)
    (firstDirichletClassicalField χ S f g) (cylinderEndpoint (show 0 < S by linarith) right) θ
  have hhigher := hasDerivWithinAt_homogeneousHigherSumAll_endpoint hS hα0 hα f g right θ
  cases right <;> exact hfirst.add hhigher

def nonconstantOutgoingNormalTrace (χ : ForceProfileCutoff) {S : ℝ} (hS : 0 < S)
    {α : ℝ≥0} (f g : CircleC2Jet α) (right : Bool) : C(AddCircle (2 * Real.pi), ℝ) :=
  (if right then (1 : ℝ) else -1) •
    continuousCylinderBoundaryCLM hS right (nonconstantDirichletRadial χ S f g)

theorem nonconstantOutgoingNormalTrace_eq_derivWithin (χ : ForceProfileCutoff) {S : ℝ}
    (hS : 1 ≤ S) {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα : (α : ℝ) ≤ 1)
    (f g : CircleC2Jet α) (right : Bool) (θ : AddCircle (2 * Real.pi)) :
    nonconstantOutgoingNormalTrace χ (show 0 < S by linarith) f g right θ =
      (if right then (1 : ℝ) else -1) * derivWithin
        (fun x => continuedCylinderMap (show 0 ≤ S by linarith) (nonconstantDirichletHeight χ S f g) x θ)
        (Set.Icc (-S) S) (if right then S else -S) := by
  have hm : (if right then S else -S) ∈ Set.Icc (-S) S := by
    cases right <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> constructor <;> linarith
  rw [(hasDerivWithinAt_nonconstantDirichletHeight_endpoint χ hS hα0 hα f g right θ).derivWithin
    (uniqueDiffOn_Icc (show -S < S by linarith) _ hm)]
  rfl

def nonconstantPrincipalBoundaryValue {α : ℝ≥0} (f : CircleC2Jet α) (θ : AddCircle (2 * Real.pi)) : ℝ :=
  realCirclePair (2 * Real.pi) 1 (circleC2RealCoefficient f false 1) (circleC2RealCoefficient f true 1) θ +
    (higherPrincipalBoundaryFamily f false θ + higherPrincipalBoundaryFamily f true θ)

theorem nonconstantOutgoingNormalTrace_error_eq_operator (χ : ForceProfileCutoff) {S : ℝ}
    (hS : firstDNThreshold ≤ S) {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα : (α : ℝ) ≤ 1)
    (f g : CircleC2Jet α) (right : Bool) (θ : AddCircle (2 * Real.pi)) :
    nonconstantOutgoingNormalTrace χ (show 0 < S by have h := firstDNThreshold_one_lt.trans_le hS; linarith) f g right θ -
      nonconstantPrincipalBoundaryValue (if right then g else f) θ =
      values (nonconstantDirichletErrorCLM χ hS α hα right (f, g)).val.1 θ := by
  have hS0 : 0 < S := by have h := firstDNThreshold_one_lt.trans_le hS; linarith
  have hf := firstDirichletErrorJetMap_actual_error χ S hα f g right θ
  have hh := higherOutgoingNormalTrace_error_eq_operator (firstDNThreshold_one_le.trans hS) hα0 hα f g right θ
  have ht : nonconstantOutgoingNormalTrace χ (show 0 < S by have h := firstDNThreshold_one_lt.trans_le hS; linarith) f g right θ =
      (if right then (1 : ℝ) else -1) * (firstDirichletClassicalField χ S f g).radial (if right then S else -S, θ) +
        higherOutgoingNormalTrace (show 0 < S by have h := firstDNThreshold_one_lt.trans_le hS; linarith) f g right θ := by
    cases right
    · change (-1 : ℝ) * ((firstDirichletClassicalField χ S f g).radial (-S, θ) +
        homogeneousHigherRadialSumAll S f g (cylinderEndpoint (by linarith) false, θ)) =
        (-1 : ℝ) * (firstDirichletClassicalField χ S f g).radial (-S, θ) +
        (-1 : ℝ) * homogeneousHigherRadialSumAll S f g (cylinderEndpoint (by linarith) false, θ)
      ring
    · change (1 : ℝ) * ((firstDirichletClassicalField χ S f g).radial (S, θ) +
        homogeneousHigherRadialSumAll S f g (cylinderEndpoint (by linarith) true, θ)) =
        (1 : ℝ) * (firstDirichletClassicalField χ S f g).radial (S, θ) +
        (1 : ℝ) * homogeneousHigherRadialSumAll S f g (cylinderEndpoint (by linarith) true, θ)
      ring
  rw [ht]
  change _ - (realCirclePair (2 * Real.pi) 1 (circleC2RealCoefficient (if right then g else f) false 1)
      (circleC2RealCoefficient (if right then g else f) true 1) θ +
      (higherPrincipalBoundaryFamily (if right then g else f) false θ + higherPrincipalBoundaryFamily (if right then g else f) true θ)) =
    values (firstDirichletErrorJetMap χ S hα f g right).val.1 θ +
      values (higherDirichletErrorCLM (firstDNThreshold_one_le.trans hS) α hα right (f, g)).val.1 θ
  linarith

end Steklov.Realization.Analytic.Neck
