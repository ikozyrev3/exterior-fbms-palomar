module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import SteklovLean.Realization.Analytic.NeckAngularReflectionMoments
public import SteklovLean.Realization.Analytic.NeckCompatibleWaistExistence
public import SteklovLean.Realization.Analytic.NeckHalfNonconstantResponse

@[expose] public section

/-! Actual mean and waist gauges of the constructed half nonconstant solution. -/
noncomputable section
open Set MeasureTheory
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Interface
local instance localInstance_ba0a0b4e_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem zero_moment_halfReflection (F : C(AddCircle (2*Real.pi),ℝ)) :
    continuousAngularMomentCLM false 0 (halfReflectedCircleMap F)=continuousAngularMomentCLM false 0 F := by
  change angularMoment (2*Real.pi) (halfReflectedCircleMap F) false 0=angularMoment (2*Real.pi) F false 0
  simp only [angularMoment,realAngularMode,Bool.false_eq_true,ite_false,circleCosine,fourier_zero,
    Complex.one_re,one_mul]
  exact integral_sub_left_eq_self (fun θ : AddCircle (2*Real.pi) => F θ)
    AddCircle.haarAddCircle (Real.pi : AddCircle (2*Real.pi))

theorem neckAngularNeumannProjectionCLM_zero_moment {S : ℝ} (hS : 0≤S) {α : ℝ≥0}
    (U : NeckC2HolderJet hS α) (t : Icc (-S) S) :
    continuousAngularMomentCLM false 0 (neckSourceAngularSliceCLM α t (neckAngularNeumannProjectionCLM hS α U).val.1)=
      continuousAngularMomentCLM false 0 (neckSourceAngularSliceCLM α t U.val.1) := by
  let F := neckSourceAngularSliceCLM α t U.val.1
  have he : neckSourceAngularSliceCLM α t (neckAngularNeumannProjectionCLM hS α U).val.1=
      (1/2 : ℝ) • (F+halfReflectedCircleMap F) := by ext θ; rfl
  rw [he,map_smul,map_add,zero_moment_halfReflection]
  change (1/2 : ℝ)*(continuousAngularMomentCLM false 0 F+continuousAngularMomentCLM false 0 F)=_
  ring

theorem halfNonconstantCompatibleCLM_mean_zero (χ : ForceProfileCutoff) {S : ℝ}
    (hS : firstDNThreshold≤S) {α : ℝ≥0} (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (f g : HalfNeumannC2Jet α) (t : Icc (-S) S) :
    angularMoment (2*Real.pi) (fun θ => values (halfNonconstantCompatibleCLM χ hS hα0 hα1 (f,g)).val.val.1 (t,θ)) false 0=0 := by
  have h := neckAngularNeumannProjectionCLM_zero_moment
    (zero_le_one.trans (firstDNThreshold_one_le.trans hS))
    (nonconstantCompatibleCLM χ hS hα0 hα1 (halfNeumannBoundaryExtensionCLM α (f,g))) t
  exact h.trans (nonconstantCompatibleCLM_mean_zero χ hS hα0 hα1
    (halfNeumannC2EvenExtensionCLM α f).val (halfNeumannC2EvenExtensionCLM α g).val t)

theorem halfNonconstantCompatibleCLM_first_waist_gauges (χ : ForceProfileCutoff) {S : ℝ}
    (hS : firstDNThreshold≤S) {α : ℝ≥0} (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (f g : HalfNeumannC2Jet α) (sine : Bool) :
    neckMomentContinuation (zero_le_one.trans (firstDNThreshold_one_le.trans hS))
      (halfNonconstantCompatibleCLM χ hS hα0 hα1 (f,g)).val.val.1 sine 1 0=0 := by
  let hS0 : 0≤S := zero_le_one.trans (firstDNThreshold_one_le.trans hS)
  let z : Icc (-S) S := ⟨0,by linarith [hS0],hS0⟩
  let U := nonconstantCompatibleCLM χ hS hα0 hα1 (halfNeumannBoundaryExtensionCLM α (f,g))
  rw [neckMomentContinuation_on_interval _ _ sine 1 z]
  change continuousAngularMomentCLM sine 1 (neckSourceAngularSliceCLM α z
    (neckAngularNeumannProjectionCLM hS0 α U).val.1)=0
  cases sine
  · exact neckAngularNeumannProjectionCLM_first_cosine_moment hS0 U z
  · rw [neckAngularNeumannProjectionCLM_first_sine_moment]
    have h := nonconstantCompatibleCLM_moment_waist_gauge χ hS hα0 hα1
      (halfNeumannC2EvenExtensionCLM α f).val (halfNeumannC2EvenExtensionCLM α g).val true
    rw [neckMomentContinuation_on_interval _ _ true 1 z] at h
    exact h

theorem halfNonconstantCompatibleCLM_zero_waist_gauges (χ : ForceProfileCutoff) {S : ℝ}
    (hS : firstDNThreshold≤S) {α : ℝ≥0} (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (f g : HalfNeumannC2Jet α) :
    let hS0 := zero_le_one.trans (firstDNThreshold_one_le.trans hS)
    let U := (halfNonconstantCompatibleCLM χ hS hα0 hα1 (f,g)).val
    neckMomentContinuation hS0 U.val.1 false 0 0=0 ∧ neckMomentContinuation hS0 U.val.2.1 false 0 0=0 := by
  dsimp only
  constructor
  · let z : Icc (-S) S := ⟨0,by linarith [firstDNThreshold_one_le.trans hS],
      zero_le_one.trans (firstDNThreshold_one_le.trans hS)⟩
    rw [neckMomentContinuation_on_interval _ _ false 0 z]
    exact halfNonconstantCompatibleCLM_mean_zero χ hS hα0 hα1 f g z
  · exact neckC2HolderJet_zero_radial_moment_waist_of_mean_zero
      (lt_of_lt_of_le zero_lt_one (firstDNThreshold_one_le.trans hS)) _
      (halfNonconstantCompatibleCLM_mean_zero χ hS hα0 hα1 f g)

theorem halfNonconstantCompatibleCLM_sine_half_integral_gauge (χ : ForceProfileCutoff) {S : ℝ}
    (hS : firstDNThreshold≤S) {α : ℝ≥0} (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (f g : HalfNeumannC2Jet α) :
    let U := (halfNonconstantCompatibleCLM χ hS hα0 hα1 (f,g)).val
    (2/Real.pi)*∫ θ in (-(Real.pi/2))..(Real.pi/2), Real.sin θ*
      values U.val.1 (⟨0,by linarith [firstDNThreshold_one_le.trans hS],
        zero_le_one.trans (firstDNThreshold_one_le.trans hS)⟩,(θ : AddCircle (2*Real.pi)))=0 := by
  dsimp only
  let U := halfNonconstantCompatibleCLM χ hS hα0 hα1 (f,g)
  let z : Icc (-S) S := ⟨0,by linarith [firstDNThreshold_one_le.trans hS],
    zero_le_one.trans (firstDNThreshold_one_le.trans hS)⟩
  let F := neckSourceAngularSliceCLM α z U.val.val.1
  have hF : ∀ θ, F ((Real.pi : AddCircle (2*Real.pi))-θ)=F θ := by
    intro θ
    exact congrArg (fun V : NeckC2HolderJet _ α => values V.val.1 (z,θ))
      ((mem_neckAngularInvariantJetSubmodule_iff _ _ _).mp U.property)
  have hi := first_sine_coefficient_eq_half_integral F hF
  have h0 := halfNonconstantCompatibleCLM_first_waist_gauges χ hS hα0 hα1 f g true
  rw [neckMomentContinuation_on_interval _ _ true 1 z] at h0
  change continuousAngularMomentCLM true 1 F=0 at h0
  simpa only [h0,mul_zero] using! hi.symm


end Steklov.Realization.Analytic.Neck
