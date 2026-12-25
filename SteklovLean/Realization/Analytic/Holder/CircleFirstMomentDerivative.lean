module

public import SteklovLean.Realization.Analytic.Holder.CircleIntegrationByParts
public import SteklovLean.Realization.Analytic.Holder.CircleMoments

@[expose] public section

/-! Genuine first angular moment differentiation from ordinary derivatives and periodic integration by parts. -/
noncomputable section
namespace Steklov.Realization.Analytic.Holder
local instance localInstance_c9b99dac_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem angularMoment_coordinate_derivative (F G : C(AddCircle (2*Real.pi),ℝ))
    (hd : ∀ x : ℝ, HasDerivAt (fun y : ℝ => F (y : AddCircle (2*Real.pi)))
      (G (x : AddCircle (2*Real.pi))) x) (sine : Bool) (n : ℤ) :
    angularMoment (2*Real.pi) G sine n =
      (if sine then -(n : ℝ) else (n : ℝ))*angularMoment (2*Real.pi) F (!sine) n := by
  have h := fourierCoeff_coordinate_derivative (2*Real.pi)
    (Complex.continuous_ofReal.comp F.continuous) (Complex.continuous_ofReal.comp G.continuous)
    (fun x => Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hd x)) n
  have hc : 2*(Real.pi : ℂ)*Complex.I*(n : ℂ)/(2*(Real.pi : ℂ)) = Complex.I*(n : ℂ) := by
    field_simp
  push_cast at h
  rw [hc] at h
  simp only [Function.comp_def] at h
  rw [angularMoment_fourierCoeff _ G.continuous,angularMoment_fourierCoeff _ F.continuous,h]
  cases sine <;> simp [Complex.mul_re,Complex.mul_im]

end Steklov.Realization.Analytic.Holder
