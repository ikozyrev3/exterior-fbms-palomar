module

public import SteklovLean.Realization.Analytic.NeckContinuousMoments
public import SteklovLean.Realization.Analytic.NeckHalfFirstReflection

@[expose] public section

/-! Exact normalized half-interval integrals of reflection-invariant circle functions. -/
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder MeasureTheory
local instance localInstance_12c9b576_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

theorem haar_eq_half_interval_of_reflection (F : C(AddCircle (2*Real.pi),ℝ))
    (hF : ∀ θ, F ((Real.pi : AddCircle (2*Real.pi))-θ) = F θ) :
    (∫ θ, F θ ∂AddCircle.haarAddCircle) = Real.pi⁻¹ *
      ∫ x in (-(Real.pi/2))..(Real.pi/2), F (x : AddCircle (2*Real.pi)) := by
  let f : ℝ → ℝ := fun x => F (x : AddCircle (2*Real.pi))
  have hf : Continuous f := by fun_prop
  have hfr (x : ℝ) : f (Real.pi-x) = f x := by
    change F ((Real.pi-x : ℝ) : AddCircle (2*Real.pi)) = _
    rw [AddCircle.coe_sub]
    exact hF _
  have hright : (∫ x in (Real.pi/2)..(-(Real.pi/2)+2*Real.pi), f x) =
      ∫ x in (-(Real.pi/2))..(Real.pi/2), f x := by
    calc
      _ = ∫ x in (Real.pi/2)..(-(Real.pi/2)+2*Real.pi), f (Real.pi-x) := by
        apply intervalIntegral.integral_congr
        intro x _
        exact (hfr x).symm
      _ = ∫ x in (Real.pi-(-(Real.pi/2)+2*Real.pi))..(Real.pi-Real.pi/2), f x :=
        intervalIntegral.integral_comp_sub_left f Real.pi
      _ = _ := by congr 1 <;> ring
  rw [AddCircle.integral_haarAddCircle,← AddCircle.intervalIntegral_preimage (2*Real.pi) (-(Real.pi/2))]
  change (2*Real.pi)⁻¹*(∫ x in (-(Real.pi/2))..(-(Real.pi/2)+2*Real.pi), f x) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (-(Real.pi/2)) (Real.pi/2))
    (hf.intervalIntegrable (Real.pi/2) (-(Real.pi/2)+2*Real.pi)),hright]
  field_simp
  ring

theorem first_sine_coefficient_eq_half_integral (F : C(AddCircle (2*Real.pi),ℝ))
    (hF : ∀ θ, F ((Real.pi : AddCircle (2*Real.pi))-θ) = F θ) :
    2*continuousAngularMomentCLM true 1 F = (2/Real.pi)*
      ∫ x in (-(Real.pi/2))..(Real.pi/2), Real.sin x*F (x : AddCircle (2*Real.pi)) := by
  let G : C(AddCircle (2*Real.pi),ℝ) :=
    ⟨fun θ => circleSine (2*Real.pi) 1 θ*F θ,(continuous_circleSine _ _).mul F.continuous⟩
  have hG : ∀ θ, G ((Real.pi : AddCircle (2*Real.pi))-θ) = G θ := by
    intro θ
    change circleSine (2*Real.pi) 1 ((Real.pi : AddCircle (2*Real.pi))-θ)*F ((Real.pi : AddCircle (2*Real.pi))-θ) = _
    rw [circleFirstSine_reflection,hF]
    rfl
  have h := haar_eq_half_interval_of_reflection G hG
  change 2*(∫ θ, G θ ∂AddCircle.haarAddCircle) = _
  rw [h]
  have he : (fun x : ℝ => G (x : AddCircle (2*Real.pi))) = fun x : ℝ => Real.sin x*F (x : AddCircle (2*Real.pi)) := by
    funext x
    exact congrArg (fun a : ℝ => a*F (x : AddCircle (2*Real.pi))) (circleFirstSine_real x)
  rw [he]
  ring

end Steklov.Realization.Analytic.Neck
