module

public import SteklovLean.Realization.Analytic.NeckCompatibleJacobiLift
public import SteklovLean.Realization.Analytic.NeckNonconstantDirichletExistence
public import SteklovLean.Realization.Analytic.NeckNonconstantDtNSpectrum
public import SteklovLean.Realization.Analytic.NeckNonconstantEquation
public import SteklovLean.Realization.Analytic.NeckNonconstantGauge
public import SteklovLean.Realization.Analytic.NeckPoissonCompatibleCorrectionOperator

@[expose] public section

/-! # The constructed compatible solution has the actual equation and all nonconstant gauges -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Interface Set
local instance localInstance_e0128487_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem homogeneousHigherSumAll_mean_zero {S : ℝ} (hS : 0 < S) {α : ℝ≥0}
    (hα1 : (α : ℝ) ≤ 1) (f g : CircleC2Jet α) (t : Icc (-S) S) :
    cylinderMomentCLM t false 0 (homogeneousHigherSumAll S f g) = 0 := by
  have hs (sine : Bool) : cylinderMomentCLM t false 0 (homogeneousHigherSum S f g sine) = 0 := by
    have h := (cylinderMomentCLM t false 0).hasSum (hasSum_homogeneousHigherTerm hS hα1 f g sine)
    have hz (k : ℕ) : cylinderMomentCLM t false 0 (homogeneousHigherTerm f g sine k) = 0 := by
      change angularMoment (2 * Real.pi) (fun θ => modeDirichlet ((k+2 : ℕ) : ℝ) S
        (circleC2RealCoefficient f sine (k+2)) (circleC2RealCoefficient g sine (k+2)) t.val *
        realAngularMode (2 * Real.pi) sine ((k+2 : ℕ) : ℤ) θ) false 0 = 0
      exact angularMoment_higher_mode_low _ sine false (by omega) (0 : Fin 2)
    have h0 : HasSum (fun _ : ℕ => (0 : ℝ)) (cylinderMomentCLM t false 0 (homogeneousHigherSum S f g sine)) := by
      simpa only [hz] using! h
    exact h0.unique hasSum_zero
  change cylinderMomentCLM t false 0 (homogeneousHigherSum S f g false+homogeneousHigherSum S f g true) = 0
  rw [map_add,hs false,hs true,add_zero]

theorem nonconstantCompatibleCLM_mean_zero (χ : ForceProfileCutoff) {S : ℝ}
    (hS : firstDNThreshold ≤ S) {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (f g : CircleC2Jet α) (t : Icc (-S) S) :
    angularMoment (2 * Real.pi) (fun θ => values (nonconstantCompatibleCLM χ hS hα0 hα1 (f,g)).val.1 (t,θ)) false 0 = 0 := by
  let ac := firstEndSolution χ S (circleC2RealCoefficient f false 1) (circleC2RealCoefficient g false 1) t.val
  let as' := firstEndSolution χ S (circleC2RealCoefficient f true 1) (circleC2RealCoefficient g true 1) t.val
  let P : C(AddCircle (2 * Real.pi),ℝ) := ⟨realCirclePair (2 * Real.pi) 1 ac as',continuous_realCirclePair _ _ _ _⟩
  have he : neckSourceAngularSliceCLM α t (nonconstantCompatibleCLM χ hS hα0 hα1 (f,g)).val.1 =
      P+cylinderSliceCLM t (homogeneousHigherSumAll S f g) := by
    ext θ
    change values (nonconstantCompatibleCLM χ hS hα0 hα1 (f,g)).val.1 (t,θ) = _
    rw [nonconstantCompatibleCLM_value χ hS hα0 hα1 f g (t,θ)]
    rfl
  change continuousAngularMomentCLM false 0 (neckSourceAngularSliceCLM α t (nonconstantCompatibleCLM χ hS hα0 hα1 (f,g)).val.1) = 0
  rw [he,map_add]
  change angularMoment (2 * Real.pi) (realCirclePair (2 * Real.pi) 1 ac as') false 0+
    cylinderMomentCLM t false 0 (homogeneousHigherSumAll S f g) = 0
  rw [angularMoment_firstPair_zero,homogeneousHigherSumAll_mean_zero (lt_of_lt_of_le zero_lt_one (firstDNThreshold_one_le.trans hS)) hα1.le,add_zero]

theorem nonconstantCompatibleCLM_moment_waist_gauge (χ : ForceProfileCutoff) {S : ℝ}
    (hS : firstDNThreshold ≤ S) {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (f g : CircleC2Jet α) (sine : Bool) :
    neckMomentContinuation (zero_le_one.trans (firstDNThreshold_one_le.trans hS))
      (nonconstantCompatibleCLM χ hS hα0 hα1 (f,g)).val.1 sine 1 0 = 0 := by
  let z : Icc (-S) S := ⟨0,neg_nonpos.mpr (zero_le_one.trans (firstDNThreshold_one_le.trans hS)),
    zero_le_one.trans (firstDNThreshold_one_le.trans hS)⟩
  rw [neckMomentContinuation_on_interval _ _ sine 1 z]
  have he : (fun θ => values (nonconstantCompatibleCLM χ hS hα0 hα1 (f,g)).val.1 (z,θ)) =
      (fun θ => nonconstantDirichletHeight χ S f g (z,θ)) :=
    funext fun θ => nonconstantCompatibleCLM_value χ hS hα0 hα1 f g (z,θ)
  rw [he]
  exact nonconstantDirichletHeight_waist_gauge χ (lt_of_lt_of_le zero_lt_one (firstDNThreshold_one_le.trans hS)) hα1.le f g sine

theorem nonconstantCompatibleCLM_coordinate_equation (χ : ForceProfileCutoff) {S : ℝ}
    (hS : firstDNThreshold ≤ S) {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (f g : CircleC2Jet α) (t : Icc (-S) S) (ht : t.val ∈ Ioo (-S) S) (θ : AddCircle (2 * Real.pi)) :
    neckCompatibleJacobiSlice (nonconstantCompatibleCLM χ hS hα0 hα1 (f,g)) t θ =
      fullCoreSource χ t.val*realCirclePair (2 * Real.pi) 1
        (nonconstantFirstSourceCoefficient χ S f g false) (nonconstantFirstSourceCoefficient χ S f g true) θ := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective θ
  rw [neckCompatibleJacobiSlice_lift _ ht x]
  have he : (fun p : ℝ × ℝ => neckRadialExtension (zero_le_one.trans (firstDNThreshold_one_le.trans hS))
      (nonconstantCompatibleCLM χ hS hα0 hα1 (f,g)).val.1 (p.2 : AddCircle (2 * Real.pi)) p.1) =
    (fun p : ℝ × ℝ => continuedCylinderMap (zero_le_one.trans (firstDNThreshold_one_le.trans hS))
      (nonconstantDirichletHeight χ S f g) p.1 (p.2 : AddCircle (2 * Real.pi))) := by
    funext p
    exact nonconstantCompatibleCLM_value χ hS hα0 hα1 f g
      (Set.projIcc (-S) S (by have hh := firstDNThreshold_one_le.trans hS; linarith) p.1,(p.2 : AddCircle (2 * Real.pi)))
  rw [he]
  exact nonconstantDirichletHeight_jacobi χ (lt_of_lt_of_le zero_lt_one (firstDNThreshold_one_le.trans hS)) ht hα1.le f g x

end Steklov.Realization.Analytic.Neck
