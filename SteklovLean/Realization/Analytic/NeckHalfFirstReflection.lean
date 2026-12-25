module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Module.TransferInstance
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Tactic
public import Mathlib.Topology.Order.IsLocallyClosed
public import SteklovLean.RealFourierLowModes
public import SteklovLean.Realization.Analytic.Holder.CircleOrthogonality

@[expose] public section

/-! Exact reflection parity of the surviving first sine and excluded first cosine. -/
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder

theorem circleFirstCosine_real (x : ℝ) : circleCosine (2*Real.pi) 1 (x : AddCircle (2*Real.pi)) = Real.cos x := by
  unfold circleCosine
  rw [SteklovLean.RealFourierLowModes.first_basis]
  simp [Complex.cos_ofReal_re]

theorem circleFirstSine_real (x : ℝ) : circleSine (2*Real.pi) 1 (x : AddCircle (2*Real.pi)) = Real.sin x := by
  unfold circleSine
  rw [SteklovLean.RealFourierLowModes.first_basis]
  simp [Complex.sin_ofReal_re]

theorem circleFirstCosine_reflection (θ : AddCircle (2*Real.pi)) :
    circleCosine (2*Real.pi) 1 ((Real.pi : AddCircle (2*Real.pi))-θ) = -(circleCosine (2*Real.pi) 1 θ) := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective θ
  rw [← AddCircle.coe_sub,circleFirstCosine_real,circleFirstCosine_real,Real.cos_pi_sub]

theorem circleFirstSine_reflection (θ : AddCircle (2*Real.pi)) :
    circleSine (2*Real.pi) 1 ((Real.pi : AddCircle (2*Real.pi))-θ) = circleSine (2*Real.pi) 1 θ := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective θ
  rw [← AddCircle.coe_sub,circleFirstSine_real,circleFirstSine_real,Real.sin_pi_sub]

theorem realCircleFirstPair_reflection (a b : ℝ) (θ : AddCircle (2*Real.pi)) :
    realCirclePair (2*Real.pi) 1 a b ((Real.pi : AddCircle (2*Real.pi))-θ) =
      -a*circleCosine (2*Real.pi) 1 θ+b*circleSine (2*Real.pi) 1 θ := by
  unfold realCirclePair
  simp only [Nat.cast_one]
  rw [circleFirstCosine_reflection,circleFirstSine_reflection]
  ring

end Steklov.Realization.Analytic.Neck
