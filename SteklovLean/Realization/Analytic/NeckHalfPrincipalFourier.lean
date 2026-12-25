module

public import SteklovLean.Realization.Analytic.NeckHalfFourierCoefficients
public import SteklovLean.Realization.Analytic.NeckHalfMeanZeroDtN

@[expose] public section

/-! Direct half Neumann |frequency| series of the actual principal operator.
Coefficients read only the original interval data, not its full extension. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder

def halfNeumannHigherPrincipalFamily {α : ℝ≥0} (f : HalfNeumannC2Jet α) (sine : Bool)
    (θ : AddCircle (2*Real.pi)) : ℝ :=
  ∑' k : ℕ, ((k+2 : ℕ) : ℝ)*halfNeumannFourierCoefficient f sine (k+2)*
    realAngularMode (2*Real.pi) sine ((k+2 : ℕ) : ℤ) θ

def halfNeumannPrincipalValue {α : ℝ≥0} (f : HalfNeumannC2Jet α) (x : NeckHalfAngle) : ℝ :=
  realCirclePair (2*Real.pi) 1 (halfNeumannFourierCoefficient f false 1)
    (halfNeumannFourierCoefficient f true 1) (x.val : AddCircle (2*Real.pi)) +
  (halfNeumannHigherPrincipalFamily f false (x.val : AddCircle (2*Real.pi))+
    halfNeumannHigherPrincipalFamily f true (x.val : AddCircle (2*Real.pi)))

theorem halfNeumannHigherPrincipalFamily_eq_full {α : ℝ≥0} (f : HalfNeumannC2Jet α)
    (sine : Bool) (θ : AddCircle (2*Real.pi)) :
    halfNeumannHigherPrincipalFamily f sine θ=
      higherPrincipalBoundaryFamily (halfNeumannC2EvenExtensionCLM α f).val sine θ := by
  unfold halfNeumannHigherPrincipalFamily higherPrincipalBoundaryFamily
  apply tsum_congr
  intro k
  rw [halfNeumannC2_coefficient_eq_half]


theorem halfNeumannPrincipalValue_eq_full {α : ℝ≥0} (f : HalfNeumannC2Jet α) (x : NeckHalfAngle) :
    halfNeumannPrincipalValue f x=nonconstantPrincipalBoundaryValue
      (halfNeumannC2EvenExtensionCLM α f).val (x.val : AddCircle (2*Real.pi)) := by
  exact congrArg₂ (fun a b : ℝ => a+b)
    (congrArg₂ (fun a b : ℝ => realCirclePair (2*Real.pi) 1 a b (x.val : AddCircle (2*Real.pi)))
      (halfNeumannC2_coefficient_eq_half f false 1).symm
      (halfNeumannC2_coefficient_eq_half f true 1).symm)
    (congrArg₂ (fun a b : ℝ => a+b)
      (halfNeumannHigherPrincipalFamily_eq_full f false (x.val : AddCircle (2*Real.pi)))
      (halfNeumannHigherPrincipalFamily_eq_full f true (x.val : AddCircle (2*Real.pi))))

theorem higherPrincipalBoundaryFamily_even_reflection {α : ℝ≥0} (F : EvenCircleC2Jet α)
    (sine : Bool) (θ : AddCircle (2*Real.pi)) :
    higherPrincipalBoundaryFamily F.val sine ((Real.pi : AddCircle (2*Real.pi))-θ)=
      higherPrincipalBoundaryFamily F.val sine θ := by
  unfold higherPrincipalBoundaryFamily
  apply tsum_congr
  intro k
  rw [realAngularMode_halfReflection]
  calc
    _ = ((k+2 : ℕ) : ℝ)*(circleC2RealCoefficient F.val sine (k+2)*halfReflectionModeSign sine (k+2))*
        realAngularMode (2*Real.pi) sine ((k+2 : ℕ) : ℤ) θ := by ring
    _ = _ := by rw [evenCircleC2_coefficient_sign]

theorem nonconstantPrincipalBoundaryValue_even_reflection {α : ℝ≥0} (F : EvenCircleC2Jet α)
    (θ : AddCircle (2*Real.pi)) :
    nonconstantPrincipalBoundaryValue F.val ((Real.pi : AddCircle (2*Real.pi))-θ)=
      nonconstantPrincipalBoundaryValue F.val θ := by
  have hc := evenCircleC2_coefficient_sign F false 1
  norm_num [halfReflectionModeSign] at hc
  have hz : circleC2RealCoefficient F.val false 1=0 := by linarith only [hc]
  unfold nonconstantPrincipalBoundaryValue
  rw [realCircleFirstPair_reflection,higherPrincipalBoundaryFamily_even_reflection,
    higherPrincipalBoundaryFamily_even_reflection]
  simp only [realCirclePair,Nat.cast_one,hz,zero_mul,neg_zero,zero_add]

set_option maxHeartbeats 800000 in
theorem halfNeumannAbsDerivative_restriction_value {α : ℝ≥0}
    (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : HalfNeumannC2Jet α) (x : NeckHalfAngle) :
    (circleC1HalfNeumannRestrictionCLM α
      (nonconstantAbsDerivativeCLM hα0 hα1 (halfNeumannC2EvenExtensionCLM α f).val)).val.val.1 x=
      halfNeumannPrincipalValue f x := by
  rw [circleC1HalfNeumannRestrictionCLM_value,nonconstantAbsDerivativeCLM_value,
    nonconstantAbsDerivativeCLM_value]
  have hr := nonconstantPrincipalBoundaryValue_even_reflection (halfNeumannC2EvenExtensionCLM α f)
    (x.val : AddCircle (2*Real.pi))
  let v := nonconstantPrincipalBoundaryValue (halfNeumannC2EvenExtensionCLM α f).val
    (x.val : AddCircle (2*Real.pi))
  calc
    _ = (1/2 : ℝ)*(v+v) := congrArg (fun a : ℝ => (1/2 : ℝ)*(v+a)) hr
    _ = v := by ring
    _ = _ := (halfNeumannPrincipalValue_eq_full f x).symm

set_option maxHeartbeats 800000 in
theorem halfNonconstantPrincipalEndCLM_fourier_value {α : ℝ≥0}
    (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (right : Bool)
    (p : HalfNeumannC2Jet α × HalfNeumannC2Jet α) (x : NeckHalfAngle) :
    (halfNonconstantPrincipalEndCLM hα0 hα1 right p).val.val.1 x=
      halfNeumannPrincipalValue (if right then p.2 else p.1) x := by
  cases right <;> exact halfNeumannAbsDerivative_restriction_value hα0 hα1 _ x

set_option maxHeartbeats 800000 in
theorem halfMeanZeroPrincipalEndCLM_fourier_value {α : ℝ≥0}
    (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (right : Bool)
    (p : HalfMeanZeroC2Jet α × HalfMeanZeroC2Jet α) (x : NeckHalfAngle) :
    (halfMeanZeroPrincipalEndCLM hα0 hα1 right p).val.val.val.1 x=
      halfNeumannPrincipalValue (if right then p.2.val else p.1.val) x :=
  halfNonconstantPrincipalEndCLM_fourier_value hα0 hα1 right (p.1.val,p.2.val) x


end Steklov.Realization.Analytic.Neck
