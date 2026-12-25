module

public import SteklovLean.Realization.Analytic.Holder.CircleMeanZeroCarriers
public import SteklovLean.Realization.Analytic.NeckHigherDtNSpectrum
public import SteklovLean.Realization.Analytic.NeckNonconstantDtNOperator

@[expose] public section

/-! # The full genuine normal, principal and error operators have zero mean -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Interface
local instance localInstance_69951567_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem angularMoment_firstPair_zero (a b : ℝ) :
    angularMoment (2 * Real.pi) (realCirclePair (2 * Real.pi) 1 a b) false 0 = 0 := by
  rw [angularMoment_fourierCoeff (2 * Real.pi) (continuous_realCirclePair _ _ _ _)]
  change (fourierCoeff (fun θ => ((a*circleCosine (2 * Real.pi) 1 θ+b*circleSine (2 * Real.pi) 1 θ : ℝ) : ℂ)) 0).re = 0
  rw [fourierCoeff_real_mode_pair]
  norm_num

theorem firstCircleC1Jet_mean_zero {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (a b : ℝ) :
    circleC1MeanCLM α (firstCircleC1Jet a b α hα1) = 0 := by
  change angularMoment (2 * Real.pi) (fun θ => values (firstCircleC1Jet a b α hα1).val.1 θ) false 0 = 0
  have he := funext (firstCircleC1Jet_values a b α hα1)
  rw [he]
  exact angularMoment_firstPair_zero a b


theorem nonconstantAbsDerivativeCLM_mem_meanZero {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (f : CircleC2Jet α) : nonconstantAbsDerivativeCLM hα0 hα1 f ∈ circleMeanZeroC1Submodule α := by
  change circleC1MeanCLM α
    (firstCircleC1Jet (circleC2FirstAmplitudeCLM α false f) (circleC2FirstAmplitudeCLM α true f) α hα1.le +
      higherCircleAbsDerivativeCLM hα0 hα1 (circleC2HighProjectionCLM hα1.le f)) = 0
  rw [map_add,firstCircleC1Jet_mean_zero hα1.le]
  have hh := higherCircleAbsDerivativeCLM_mem_higher hα0 hα1 (circleC2HighProjectionCLM hα1.le f)
  have hz := (mem_circleHigherC1Submodule_iff _).mp hh false 0
  simpa only [zero_add] using! hz

set_option maxHeartbeats 800000 in
theorem nonconstantNormalTraceCLM_mem_meanZero (χ : ForceProfileCutoff) {S : ℝ}
    (hS : firstDNThreshold ≤ S) {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (right : Bool) (p : CircleC2Jet α × CircleC2Jet α) :
    nonconstantNormalTraceCLM χ hS hα0 hα1 right p ∈ circleMeanZeroC1Submodule α := by
  let hpos : 0 < S := lt_of_lt_of_le zero_lt_one (firstDNThreshold_one_le.trans hS)
  let t := cylinderEndpoint hpos right
  let ac := firstEndSolutionDerivative χ S (circleC2RealCoefficient p.1 false 1) (circleC2RealCoefficient p.2 false 1) t.val
  let as' := firstEndSolutionDerivative χ S (circleC2RealCoefficient p.1 true 1) (circleC2RealCoefficient p.2 true 1) t.val
  let P : C(AddCircle (2 * Real.pi),ℝ) := ⟨realCirclePair (2 * Real.pi) 1 ac as',continuous_realCirclePair _ _ _ _⟩
  have he : sourceToContinuousCLM α (nonconstantNormalTraceCLM χ hS hα0 hα1 right p).val.1 =
      (if right then (1 : ℝ) else -1) • (P +
        (cylinderSliceCLM t (homogeneousHigherRadialSum S p.1 p.2 false) +
          cylinderSliceCLM t (homogeneousHigherRadialSum S p.1 p.2 true))) := by
    ext θ
    change values (nonconstantNormalTraceCLM χ hS hα0 hα1 right (p.1,p.2)).val.1 θ = _
    rw [nonconstantNormalTraceCLM_eq_outgoing χ hS hα0 hα1 p.1 p.2 right θ]
    rfl
  change continuousAngularMomentCLM false 0
    (sourceToContinuousCLM α (nonconstantNormalTraceCLM χ hS hα0 hα1 right p).val.1) = 0
  rw [he,map_smul,map_add,map_add]
  change (if right then (1 : ℝ) else -1) * (angularMoment (2 * Real.pi) (realCirclePair (2 * Real.pi) 1 ac as') false 0 +
    (cylinderMomentCLM t false 0 (homogeneousHigherRadialSum S p.1 p.2 false) +
      cylinderMomentCLM t false 0 (homogeneousHigherRadialSum S p.1 p.2 true))) = 0
  have hf := homogeneousHigherRadialSum_low_moment (firstDNThreshold_one_le.trans hS) hα0 hα1 p.1 p.2 false false t 0
  have hg := homogeneousHigherRadialSum_low_moment (firstDNThreshold_one_le.trans hS) hα0 hα1 p.1 p.2 true false t 0
  change cylinderMomentCLM t false 0 (homogeneousHigherRadialSum S p.1 p.2 false) = 0 at hf
  change cylinderMomentCLM t false 0 (homogeneousHigherRadialSum S p.1 p.2 true) = 0 at hg
  rw [angularMoment_firstPair_zero,hf,hg,add_zero,zero_add,mul_zero]

theorem nonconstantDirichletErrorCLM_mem_meanZero (χ : ForceProfileCutoff) {S : ℝ}
    (hS : firstDNThreshold ≤ S) {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (right : Bool) (p : CircleC2Jet α × CircleC2Jet α) :
    nonconstantDirichletErrorCLM χ hS α hα1.le right p ∈ circleMeanZeroC1Submodule α := by
  have hN := nonconstantNormalTraceCLM_mem_meanZero χ hS hα0 hα1 right p
  have hP : nonconstantPrincipalEndCLM hα0 hα1 right p ∈ circleMeanZeroC1Submodule α := by
    rw [nonconstantPrincipalEndCLM_apply]
    exact nonconstantAbsDerivativeCLM_mem_meanZero hα0 hα1 _
  have hd := (circleMeanZeroC1Submodule α).sub_mem hN hP
  have he := DFunLike.congr_fun (nonconstantNormalTraceCLM_eq_principal_add_error χ hS hα0 hα1 right) p
  change nonconstantNormalTraceCLM χ hS hα0 hα1 right p =
    nonconstantPrincipalEndCLM hα0 hα1 right p+nonconstantDirichletErrorCLM χ hS α hα1.le right p at he
  rw [he] at hd
  simpa only [add_sub_cancel_left] using! hd

end Steklov.Realization.Analytic.Neck
