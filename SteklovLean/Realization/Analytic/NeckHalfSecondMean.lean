module

public import SteklovLean.Realization.Analytic.NeckHalfCircleSourceExtension
public import SteklovLean.Realization.Analytic.NeckHalfHaarIntegral
public import SteklovLean.Realization.Analytic.NeckHalfNeumannC2

@[expose] public section

/-! The actual second derivative of any half Neumann C2 jet has a zero-mean reflected extension. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set MeasureTheory
local instance localInstance_a2c5a513_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

def halfNeumannSecondCircleSource {α : ℝ≥0} (F : HalfNeumannC2Jet α) : Source (AddCircle (2*Real.pi)) α :=
  halfCircleSourceExtensionCLM α F.val.val.2.2

def halfNeumannSecondCircleMap {α : ℝ≥0} (F : HalfNeumannC2Jet α) : C(AddCircle (2*Real.pi),ℝ) :=
  sourceToContinuousCLM α (halfNeumannSecondCircleSource F)

theorem halfNeumannSecondCircleMap_on_interval {α : ℝ≥0} (F : HalfNeumannC2Jet α) (x : NeckHalfAngle) :
    halfNeumannSecondCircleMap F (x.val : AddCircle (2*Real.pi)) = values F.val.val.2.2 x :=
  halfCircleSourceExtensionCLM_on_interval α _ x

theorem halfNeumannSecondCircleMap_reflection {α : ℝ≥0} (F : HalfNeumannC2Jet α) (θ : AddCircle (2*Real.pi)) :
    halfNeumannSecondCircleMap F ((Real.pi : AddCircle (2*Real.pi))-θ) = halfNeumannSecondCircleMap F θ :=
  halfCircleSourceExtension_reflection α _ θ

theorem integral_halfNeumannSecondCircleMap_half_eq_zero {α : ℝ≥0} (F : HalfNeumannC2Jet α) :
    (∫ x in (-(Real.pi/2))..(Real.pi/2), halfNeumannSecondCircleMap F (x : AddCircle (2*Real.pi))) = 0 := by
  let a := halfAngleEndpoint false
  let b := halfAngleEndpoint true
  have hi : intervalIntegralCLM (show -(Real.pi/2) ≤ Real.pi/2 by linarith [Real.pi_pos]) a.val b.val (values F.val.val.2.2) =
      ∫ x in (-(Real.pi/2))..(Real.pi/2), halfNeumannSecondCircleMap F (x : AddCircle (2*Real.pi)) := by
    change (∫ x in (-(Real.pi/2))..(Real.pi/2), intervalExtension _ (values F.val.val.2.2) x) = _
    apply intervalIntegral.integral_congr
    intro x hx
    have hm : x ∈ Icc (-(Real.pi/2)) (Real.pi/2) := by
      simpa only [uIcc_of_le (show -(Real.pi/2) ≤ Real.pi/2 by linarith [Real.pi_pos])] using hx
    rw [intervalExtension_on_interval _ _ ⟨x,hm⟩]
    exact (halfNeumannSecondCircleMap_on_interval F ⟨x,hm⟩).symm
  have h := (F.val.property a b).2
  have h0 := (mem_halfNeumannC2Submodule_iff α F.val).mp F.property
  rw [h0 false,h0 true,sub_self,hi] at h
  exact h.symm

theorem integral_halfNeumannSecondCircleMap_eq_zero {α : ℝ≥0} (F : HalfNeumannC2Jet α) :
    (∫ θ, halfNeumannSecondCircleMap F θ ∂AddCircle.haarAddCircle) = 0 := by
  rw [haar_eq_half_interval_of_reflection _ (halfNeumannSecondCircleMap_reflection F),
    integral_halfNeumannSecondCircleMap_half_eq_zero,mul_zero]

end Steklov.Realization.Analytic.Neck
