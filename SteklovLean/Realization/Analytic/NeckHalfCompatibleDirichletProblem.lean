module

public import SteklovLean.Realization.Analytic.NeckHalfDirichletEndpoints
public import SteklovLean.Realization.Analytic.NeckHalfNonconstantEquation
public import SteklovLean.Realization.Analytic.NeckHalfNonconstantGauges

@[expose] public section

/-! The actual half projected Dirichlet problem: ordinary interior equation,
explicit waist readings and exact ends on an arbitrary invariant compatible jet.
No canonical representation, estimate or uniqueness is a stored hypothesis. -/
noncomputable section
open Set
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Interface

@[irreducible] def HalfCompatibleProjectedDirichletProblem (χ : ForceProfileCutoff) {S : ℝ}
    {hS0 : 0≤S} (hS : 0<S) {α : ℝ≥0} (f g : HalfNeumannC2Jet α)
    (U : neckAngularInvariantJetSubmodule hS0 α) (z : ℝ) : Prop :=
  (∀ t∈Ioo (-S) S, ∀ θ : NeckHalfAngle,
    cylinderJacobi (fun p : ℝ × ℝ => neckRadialExtension hS0 U.val.val.1
      (p.2 : AddCircle (2*Real.pi)) p.1) (t,θ.val)=halfCoreSource χ t*z*Real.sin θ.val) ∧
  neckMomentContinuation hS0 U.val.val.1 false 0 0=0 ∧
  neckMomentContinuation hS0 U.val.val.2.1 false 0 0=0 ∧
  ((2/Real.pi)*∫ θ in (-(Real.pi/2))..(Real.pi/2), Real.sin θ*
    values U.val.val.1 (⟨0,by linarith,hS.le⟩,(θ : AddCircle (2*Real.pi)))=0) ∧
  (∀ θ : NeckHalfAngle, values U.val.val.1 (cylinderEndpoint hS false,(θ.val : AddCircle (2*Real.pi)))=f.val.val.1 θ) ∧
  (∀ θ : NeckHalfAngle, values U.val.val.1 (cylinderEndpoint hS true,(θ.val : AddCircle (2*Real.pi)))=g.val.val.1 θ)

theorem halfCompatibleProjectedDirichletProblem_coordinate {χ : ForceProfileCutoff} {S : ℝ}
    {hS0 : 0≤S} {hS : 0<S} {α : ℝ≥0} {f g : HalfNeumannC2Jet α}
    {U : neckAngularInvariantJetSubmodule hS0 α} {z : ℝ}
    (h : HalfCompatibleProjectedDirichletProblem χ hS f g U z)
    (t : Icc (-S) S) (ht : t.val∈Ioo (-S) S) (θ : NeckHalfAngle) :
    neckCompatibleJacobiSlice U.val t (θ.val : AddCircle (2*Real.pi))=
      halfCoreSource χ t.val*z*circleSine (2*Real.pi) 1 (θ.val : AddCircle (2*Real.pi)) := by
  unfold HalfCompatibleProjectedDirichletProblem at h
  rw [neckCompatibleJacobiSlice_lift _ ht θ.val,circleFirstSine_real]
  exact h.1 t.val ht θ

set_option maxHeartbeats 800000 in
theorem halfMeanZeroCompatibleCLM_solves_aux (χ : ForceProfileCutoff) {S : ℝ}
    (hS : firstDNThreshold≤S) {α : ℝ≥0} (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (p : HalfMeanZeroC2Jet α × HalfMeanZeroC2Jet α)
    (U : neckAngularInvariantJetSubmodule (zero_le_one.trans (firstDNThreshold_one_le.trans hS)) α)
    (hU : halfNonconstantCompatibleCLM χ hS hα0 hα1 (p.1.val,p.2.val) = U) :
    HalfCompatibleProjectedDirichletProblem χ
      (lt_of_lt_of_le zero_lt_one (firstDNThreshold_one_le.trans hS)) p.1.val p.2.val
      U
      (halfNonconstantFirstSourceCoefficient χ S p.1.val p.2.val) := by
  unfold HalfCompatibleProjectedDirichletProblem
  let hS0 := zero_le_one.trans (firstDNThreshold_one_le.trans hS)
  let hSp := lt_of_lt_of_le zero_lt_one (firstDNThreshold_one_le.trans hS)
  let t0 : Icc (-S) S := ⟨0,by linarith [hS0],hS0⟩
  have hg := halfNonconstantCompatibleCLM_zero_waist_gauges χ hS hα0 hα1 p.1.val p.2.val
  have hv := congrArg (fun V : neckAngularInvariantJetSubmodule hS0 α =>
    neckMomentContinuation hS0 V.val.val.1 false 0 0) hU
  have hr := congrArg (fun V : neckAngularInvariantJetSubmodule hS0 α =>
    neckMomentContinuation hS0 V.val.val.2.1 false 0 0) hU
  have hs := congrArg (fun V : neckAngularInvariantJetSubmodule hS0 α =>
    (2/Real.pi)*∫ θ in (-(Real.pi/2))..(Real.pi/2), Real.sin θ*
      values V.val.val.1 (t0,(θ : AddCircle (2*Real.pi)))) hU
  refine ⟨?_,hv.symm.trans hg.1,hr.symm.trans hg.2,
    hs.symm.trans (halfNonconstantCompatibleCLM_sine_half_integral_gauge χ hS hα0 hα1 p.1.val p.2.val),?_,?_⟩
  · intro t ht θ
    have hb := neckCompatibleJacobiSlice_lift U.val ht θ.val
    have he := congrArg (fun V : neckAngularInvariantJetSubmodule hS0 α =>
      neckCompatibleJacobiSlice V.val ⟨t,ht.1.le,ht.2.le⟩ (θ.val : AddCircle (2*Real.pi))) hU
    have h := halfNonconstantCompatibleCLM_coordinate_equation χ hS hα0 hα1 p.1.val p.2.val
      (⟨t,ht.1.le,ht.2.le⟩,θ) ht
    simpa only [circleFirstSine_real] using! hb.symm.trans (he.symm.trans h)
  · intro θ
    have he := congrArg (fun V : neckAngularInvariantJetSubmodule hS0 α =>
      values V.val.val.1 (cylinderEndpoint hSp false,(θ.val : AddCircle (2*Real.pi)))) hU
    exact he.symm.trans (halfNonconstantCompatibleCLM_endpoint_of_zero_mean χ hS hα0 hα1 p.1.val p.2.val p.1.property p.2.property false θ)
  · intro θ
    have he := congrArg (fun V : neckAngularInvariantJetSubmodule hS0 α =>
      values V.val.val.1 (cylinderEndpoint hSp true,(θ.val : AddCircle (2*Real.pi)))) hU
    exact he.symm.trans (halfNonconstantCompatibleCLM_endpoint_of_zero_mean χ hS hα0 hα1 p.1.val p.2.val p.1.property p.2.property true θ)

set_option maxHeartbeats 800000 in
theorem halfMeanZeroCompatibleCLM_solves_dirichlet_problem (χ : ForceProfileCutoff) {S : ℝ}
    (hS : firstDNThreshold≤S) {α : ℝ≥0} (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (p : HalfMeanZeroC2Jet α × HalfMeanZeroC2Jet α) :
    HalfCompatibleProjectedDirichletProblem χ
      (lt_of_lt_of_le zero_lt_one (firstDNThreshold_one_le.trans hS)) p.1.val p.2.val
      (halfMeanZeroCompatibleCLM χ hS hα0 hα1 p)
      (halfNonconstantFirstSourceCoefficient χ S p.1.val p.2.val) := by
  exact halfMeanZeroCompatibleCLM_solves_aux χ hS hα0 hα1 p _ rfl


end Steklov.Realization.Analytic.Neck
