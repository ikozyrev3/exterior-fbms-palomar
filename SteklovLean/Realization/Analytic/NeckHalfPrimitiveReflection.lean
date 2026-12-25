module

public import SteklovLean.Realization.Analytic.Holder.CircleContinuousPrimitive

@[expose] public section

/-! Odd genuine circle derivatives force the actual primitive to be even at the half-neck reflection. -/
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder
local instance localInstance_46cc0ab0_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

theorem circle_even_of_odd_derivative (F G : C(AddCircle (2*Real.pi),ℝ))
    (hdF : ∀ x : ℝ, HasDerivAt (fun t : ℝ => F (t : AddCircle (2*Real.pi))) (G (x : AddCircle (2*Real.pi))) x)
    (hG : ∀ θ, G ((Real.pi : AddCircle (2*Real.pi))-θ) = -(G θ))
    (θ : AddCircle (2*Real.pi)) : F ((Real.pi : AddCircle (2*Real.pi))-θ) = F θ := by
  let H : C(AddCircle (2*Real.pi),ℝ) := ⟨fun θ => F ((Real.pi : AddCircle (2*Real.pi))-θ)-F θ,by fun_prop⟩
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => H (t : AddCircle (2*Real.pi))) 0 x := by
    have h := ((hdF (Real.pi-x)).comp x ((hasDerivAt_const x Real.pi).sub (hasDerivAt_id x))).sub (hdF x)
    simpa only [Function.comp_def,zero_sub,mul_neg_one,AddCircle.coe_sub,hG,neg_neg,sub_self] using! h
  have hl : (Real.pi : AddCircle (2*Real.pi))-((-(Real.pi/2) : ℝ) : AddCircle (2*Real.pi)) = ((-(Real.pi/2) : ℝ) : AddCircle (2*Real.pi)) := by
    rw [← AddCircle.coe_sub,show Real.pi-(-(Real.pi/2)) = -(Real.pi/2)+2*Real.pi by ring,AddCircle.coe_add_period]
  have ha : H ((-(Real.pi/2) : ℝ) : AddCircle (2*Real.pi)) = 0 := by
    change F ((Real.pi : AddCircle (2*Real.pi))-((-(Real.pi/2) : ℝ) : AddCircle (2*Real.pi)))-F ((-(Real.pi/2) : ℝ) : AddCircle (2*Real.pi)) = 0
    rw [hl,sub_self]
  have hz := circle_eq_zero_of_hasDerivAt_zero H hd (-(Real.pi/2)) ha
  have h := congrArg (fun K : C(AddCircle (2*Real.pi),ℝ) => K θ) hz
  change F ((Real.pi : AddCircle (2*Real.pi))-θ)-F θ = 0 at h
  exact sub_eq_zero.mp h

end Steklov.Realization.Analytic.Neck
