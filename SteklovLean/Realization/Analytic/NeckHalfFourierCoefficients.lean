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
public import SteklovLean.Realization.Analytic.Holder.CircleC2Coefficients
public import SteklovLean.Realization.Analytic.NeckHalfC2Equivalence
public import SteklovLean.Realization.Analytic.NeckHalfFourierCharacterization

@[expose] public section

/-! Intrinsic half Neumann Fourier readings from the actual interval data.
Forbidden reflection modes have coefficient zero; allowed modes use 2/pi. -/
noncomputable section
open Set MeasureTheory
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder
local instance localInstance_7f05e926_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def halfNeumannFourierCoefficient {α : ℝ≥0} (f : HalfNeumannC2Jet α) (sine : Bool) (n : ℕ) : ℝ :=
  if halfReflectionModeSign sine n=1 then
    (2/Real.pi)*∫ x in (-(Real.pi/2))..(Real.pi/2),
      realAngularMode (2*Real.pi) sine (n : ℤ) (x : AddCircle (2*Real.pi))*
        intervalExtension (show -(Real.pi/2)≤Real.pi/2 by linarith [Real.pi_pos]) f.val.val.1 x
  else 0

theorem evenCircleC2_coefficient_sign {α : ℝ≥0} (F : EvenCircleC2Jet α) (sine : Bool) (n : ℕ) :
    circleC2RealCoefficient F.val sine n*halfReflectionModeSign sine n=circleC2RealCoefficient F.val sine n := by
  have hR : halfReflectedCircleMap F.val.val.1=F.val.val.1 :=
    ContinuousMap.ext ((mem_evenCircleC2Submodule_iff α F.val).mp F.property)
  have hm := angularMoment_halfReflection F.val.val.1 sine n
  rw [hR] at hm
  change angularMoment (2*Real.pi) F.val.val.1 sine (n : ℤ)=
    halfReflectionModeSign sine n*angularMoment (2*Real.pi) F.val.val.1 sine (n : ℤ) at hm
  unfold circleC2RealCoefficient
  nlinarith only [hm]

set_option maxHeartbeats 800000 in
theorem halfNeumannC2_coefficient_allowed {α : ℝ≥0} (f : HalfNeumannC2Jet α) (sine : Bool) (n : ℕ)
    (hs : halfReflectionModeSign sine n=1) :
    circleC2RealCoefficient (halfNeumannC2EvenExtensionCLM α f).val sine n=
      (2/Real.pi)*∫ x in (-(Real.pi/2))..(Real.pi/2),
        realAngularMode (2*Real.pi) sine (n : ℤ) (x : AddCircle (2*Real.pi))*
          intervalExtension (show -(Real.pi/2)≤Real.pi/2 by linarith [Real.pi_pos]) f.val.val.1 x := by
  let F := halfNeumannC2EquivEvenCircle α f
  let G : C(AddCircle (2*Real.pi),ℝ) :=
    ⟨fun θ => realAngularMode (2*Real.pi) sine (n : ℤ) θ*F.val.val.1 θ,
      (continuous_realAngularMode sine (n : ℤ)).mul F.val.val.1.continuous⟩
  have hG : ∀ θ, G ((Real.pi : AddCircle (2*Real.pi))-θ)=G θ := by
    intro θ
    change realAngularMode (2*Real.pi) sine (n : ℤ) ((Real.pi : AddCircle (2*Real.pi))-θ)*
      F.val.val.1 ((Real.pi : AddCircle (2*Real.pi))-θ)=_
    rw [realAngularMode_halfReflection,hs,one_mul,
      (mem_evenCircleC2Submodule_iff α F.val).mp F.property θ]
    rfl
  have hh := haar_eq_half_interval_of_reflection G hG
  change 2*(∫ θ, G θ ∂AddCircle.haarAddCircle)=_
  rw [hh]
  have hi : (∫ x in (-(Real.pi/2))..(Real.pi/2), G (x : AddCircle (2*Real.pi)))=
      ∫ x in (-(Real.pi/2))..(Real.pi/2),
        realAngularMode (2*Real.pi) sine (n : ℤ) (x : AddCircle (2*Real.pi))*
          intervalExtension (show -(Real.pi/2)≤Real.pi/2 by linarith [Real.pi_pos]) f.val.val.1 x := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hm : x∈Icc (-(Real.pi/2)) (Real.pi/2) := by
      simpa only [uIcc_of_le (show -(Real.pi/2)≤Real.pi/2 by linarith [Real.pi_pos])] using hx
    change _=realAngularMode (2*Real.pi) sine (n : ℤ) (x : AddCircle (2*Real.pi))*_
    rw [show intervalExtension _ f.val.val.1 x=f.val.val.1 ⟨x,hm⟩ from intervalExtension_on_interval _ _ ⟨x,hm⟩]
    exact congrArg (fun a : ℝ => realAngularMode (2*Real.pi) sine (n : ℤ) (x : AddCircle (2*Real.pi))*a)
      (halfNeumannC2EquivEvenCircle_restrict_value f ⟨x,hm⟩)
  rw [hi]
  ring

set_option maxHeartbeats 800000 in
theorem halfNeumannC2_coefficient_eq_half {α : ℝ≥0} (f : HalfNeumannC2Jet α) (sine : Bool) (n : ℕ) :
    circleC2RealCoefficient (halfNeumannC2EvenExtensionCLM α f).val sine n=
      halfNeumannFourierCoefficient f sine n := by
  unfold halfNeumannFourierCoefficient
  split_ifs with hs
  · exact halfNeumannC2_coefficient_allowed f sine n hs
  · have hc := evenCircleC2_coefficient_sign (halfNeumannC2EvenExtensionCLM α f) sine n
    have hz : circleC2RealCoefficient (halfNeumannC2EvenExtensionCLM α f).val sine n*
        (halfReflectionModeSign sine n-1)=0 := by nlinarith only [hc]
    rcases mul_eq_zero.mp hz with hz|hz
    · exact hz
    · exact (hs (sub_eq_zero.mp hz)).elim

end Steklov.Realization.Analytic.Neck
