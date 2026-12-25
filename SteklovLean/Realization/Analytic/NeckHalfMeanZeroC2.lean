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
public import SteklovLean.Realization.Analytic.NeckHalfC2Equivalence

@[expose] public section

/-! Actual half-interval mean and its exact even-extension Haar adapter. -/
noncomputable section
open Set MeasureTheory
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder
local instance localInstance_05896327_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def halfNeumannC2MeanCLM (α : ℝ≥0) : HalfNeumannC2Jet α →L[ℝ] ℝ :=
  Real.pi⁻¹ • (intervalIntegralCLM (show -(Real.pi/2)≤Real.pi/2 by linarith [Real.pi_pos])
    (-(Real.pi/2)) (Real.pi/2)).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp
        ((jetSubmodule (show -(Real.pi/2)≤Real.pi/2 by linarith [Real.pi_pos]) α).subtypeL.comp
          (halfNeumannC2Submodule α).subtypeL))

theorem circleMean_halfNeumannC2_extension (α : ℝ≥0) (F : HalfNeumannC2Jet α) :
    circleMean (2*Real.pi) (halfNeumannC2EvenExtensionCLM α F).val.val.1=halfNeumannC2MeanCLM α F := by
  let E := halfNeumannC2EquivEvenCircle α F
  let G : C(AddCircle (2*Real.pi),ℝ) := E.val.val.1
  have h := haar_eq_half_interval_of_reflection G ((mem_evenCircleC2Submodule_iff α E.val).mp E.property)
  change (∫ θ, G θ ∂AddCircle.haarAddCircle)=Real.pi⁻¹*
    intervalIntegralCLM (show -(Real.pi/2)≤Real.pi/2 by linarith [Real.pi_pos])
      (-(Real.pi/2)) (Real.pi/2) F.val.val.1
  rw [h]
  congr 1
  change (∫ θ in (-(Real.pi/2))..(Real.pi/2), G (θ : AddCircle (2*Real.pi)))=
    ∫ θ in (-(Real.pi/2))..(Real.pi/2), intervalExtension _ F.val.val.1 θ
  apply intervalIntegral.integral_congr
  intro θ hθ
  have hm : θ∈Icc (-(Real.pi/2)) (Real.pi/2) := by
    simpa only [uIcc_of_le (show -(Real.pi/2)≤Real.pi/2 by linarith [Real.pi_pos])] using hθ
  rw [show intervalExtension _ F.val.val.1 θ=F.val.val.1 ⟨θ,hm⟩ from intervalExtension_on_interval _ _ ⟨θ,hm⟩]
  exact halfNeumannC2EquivEvenCircle_restrict_value F ⟨θ,hm⟩

def halfMeanZeroC2Submodule (α : ℝ≥0) : Submodule ℝ (HalfNeumannC2Jet α) :=
  (halfNeumannC2MeanCLM α).ker


theorem isClosed_halfMeanZeroC2Submodule (α : ℝ≥0) :
    IsClosed (halfMeanZeroC2Submodule α : Set (HalfNeumannC2Jet α)) :=
  (halfNeumannC2MeanCLM α).isClosed_ker

abbrev HalfMeanZeroC2Jet (α : ℝ≥0) := halfMeanZeroC2Submodule α

instance halfMeanZeroC2NormedAddCommGroup (α : ℝ≥0) : NormedAddCommGroup (HalfMeanZeroC2Jet α) :=
  Submodule.normedAddCommGroup _
instance halfMeanZeroC2NormedSpace (α : ℝ≥0) : NormedSpace ℝ (HalfMeanZeroC2Jet α) :=
  Submodule.normedSpace _
instance halfMeanZeroC2CompleteSpace (α : ℝ≥0) : CompleteSpace (HalfMeanZeroC2Jet α) :=
  (isClosed_halfMeanZeroC2Submodule α).completeSpace_coe

theorem halfMeanZeroC2_extension_mean_zero (α : ℝ≥0) (F : HalfMeanZeroC2Jet α) :
    circleMean (2*Real.pi) (halfNeumannC2EvenExtensionCLM α F.val).val.val.1=0 := by
  rw [circleMean_halfNeumannC2_extension]
  exact F.property

def halfMeanZeroBoundaryInclusionCLM (α : ℝ≥0) :
    (HalfMeanZeroC2Jet α × HalfMeanZeroC2Jet α) →L[ℝ] (HalfNeumannC2Jet α × HalfNeumannC2Jet α) :=
  (halfMeanZeroC2Submodule α).subtypeL.prodMap (halfMeanZeroC2Submodule α).subtypeL

end Steklov.Realization.Analytic.Neck
