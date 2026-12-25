module

public import SteklovLean.Realization.Analytic.FilledCylinderSource
public import SteklovLean.Realization.Analytic.Holder.CircleFourierDecay

@[expose] public section

/-! Frequency decay of actual full-half-cylinder source coefficients, with
exact agreement with the normalized Haar Fourier convention. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Set MeasureTheory Holder
local instance localInstance_9a60a14d_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem integrable_filledCylinder_complex_slice {a : ℝ} {α : ℝ≥0}
    (f : FilledCylinderSource a α) (t : Ici a) :
    Integrable (fun θ : AddCircle (2*Real.pi) => (values f (t,θ) : ℂ)) AddCircle.haarAddCircle := by
  have hc : Continuous (fun θ : AddCircle (2*Real.pi) => (values f (t,θ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((values f).continuous.comp (continuous_const.prodMk continuous_id))
  exact Integrable.of_bound hc.aestronglyMeasurable ‖f‖
    (Filter.Eventually.of_forall (fun θ => by
      simpa only [Complex.norm_real,Real.norm_eq_abs] using abs_values_le_norm f (t,θ)))

theorem filledCylinderCoefficientSource_fourierCoeff {a : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (f : FilledCylinderSource a α) (sine : Bool) (n : ℕ) (t : Ici a) :
    values (filledCylinderCoefficientSource hα f sine n) t=
      if sine then -2*(fourierCoeff (fun θ : AddCircle (2*Real.pi) => (values f (t,θ) : ℂ)) (n : ℤ)).im
      else 2*(fourierCoeff (fun θ : AddCircle (2*Real.pi) => (values f (t,θ) : ℂ)) (n : ℤ)).re := by
  have hi := (integrable_filledCylinder_complex_slice f t).fourier_smul (-(n : ℤ))
  rw [filledCylinderCoefficientSource_values]
  cases sine
  · simp only [filledCircleWeight,Bool.false_eq_true,ite_false]
    have h : (∫ θ, (fourier (-(n : ℤ)) θ*(values f (t,θ) : ℂ)).re ∂AddCircle.haarAddCircle)=
        (fourierCoeff (fun θ : AddCircle (2*Real.pi) => (values f (t,θ) : ℂ)) (n : ℤ)).re := integral_re hi
    simp only [fourier_neg,Complex.mul_re,Complex.conj_re,Complex.conj_im,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at h
    change 2*(∫ θ, (fourier (n : ℤ) θ).re*values f (t,θ) ∂AddCircle.haarAddCircle)=_
    rw [h]
  · simp only [filledCircleWeight,ite_true]
    have h : (∫ θ, (fourier (-(n : ℤ)) θ*(values f (t,θ) : ℂ)).im ∂AddCircle.haarAddCircle)=
        (fourierCoeff (fun θ : AddCircle (2*Real.pi) => (values f (t,θ) : ℂ)) (n : ℤ)).im := integral_im hi
    simp only [fourier_neg,Complex.mul_im,Complex.conj_re,Complex.conj_im,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add,neg_mul,integral_neg] at h
    change 2*(∫ θ, (fourier (n : ℤ) θ).im*values f (t,θ) ∂AddCircle.haarAddCircle)=_
    change -(∫ θ, (fourier (n : ℤ) θ).im*values f (t,θ) ∂AddCircle.haarAddCircle)=
      (fourierCoeff (fun θ : AddCircle (2*Real.pi) => (values f (t,θ) : ℂ)) (n : ℤ)).im at h
    linarith only [h]

theorem filledCylinderCoefficientSource_value_decay {a : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (f : FilledCylinderSource a α) (sine : Bool) (n : ℕ) (hn : n≠0) (t : Ici a) :
    |values (filledCylinderCoefficientSource hα f sine n) t|≤‖f‖*(Real.pi/(n : ℝ))^(α : ℝ) := by
  have hd := source_complex_fourier_decay (2*Real.pi) f t n hn
  have heq : (2*Real.pi)/(2*(n : ℝ))=Real.pi/(n : ℝ) := by field_simp
  rw [heq] at hd
  rw [filledCylinderCoefficientSource_fourierCoeff]
  cases sine
  · simp only [Bool.false_eq_true,ite_false,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)).trans hd
  · simp only [ite_true,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (by norm_num)).trans hd

theorem filledCylinderCoefficientSource_values_norm_decay {a : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (f : FilledCylinderSource a α) (sine : Bool) (n : ℕ) (hn : n≠0) :
    ‖values (filledCylinderCoefficientSource hα f sine n)‖≤‖f‖*(Real.pi/(n : ℝ))^(α : ℝ) := by
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro t
  simpa only [Real.norm_eq_abs] using filledCylinderCoefficientSource_value_decay hα f sine n hn t

theorem filledCylinderModeSource_frequency_decay {a : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (δ : ℝ) (f : FilledCylinderSource a α) (sine : Bool) (n : ℕ) (hn : n≠0) (t : ℝ) :
    |filledCylinderModeSource hα δ f sine n t|≤
      (‖f‖*(Real.pi/(n : ℝ))^(α : ℝ))*Real.exp (-δ*t) := by
  have h := filledZeroSourceExtension_decay δ (filledCylinderCoefficientSource hα f sine n) t
  exact h.trans (mul_le_mul_of_nonneg_right
    (filledCylinderCoefficientSource_values_norm_decay hα f sine n hn) (Real.exp_pos _).le)

end Steklov.Realization.Analytic
