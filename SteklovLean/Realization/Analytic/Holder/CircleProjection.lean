module

public import Mathlib.Analysis.Fourier.AddCircle
public import SteklovLean.Realization.Analytic.Holder.AngularAverage

@[expose] public section

/-! # Real Fourier projection of complete cylinder Hölder sources
The angular domain is the actual circle of length T with its normalized Haar
probability measure. The constant coefficient has norm at most one and each
real nonconstant coefficient has norm at most two, uniformly in frequency.
These projections impose no extra coefficient summability on the source.
-/

open scoped NNReal
noncomputable section
namespace Steklov.Realization.Analytic.Holder
open MeasureTheory

variable {X : Type*} [MetricSpace X] [CompactSpace X]
variable (T : ℝ) [Fact (0 < T)]

def circleCosine (n : ℤ) (θ : AddCircle T) : ℝ := (fourier n θ).re
def circleSine (n : ℤ) (θ : AddCircle T) : ℝ := (fourier n θ).im

omit [Fact (0 < T)] in
theorem continuous_circleCosine (n : ℤ) : Continuous (circleCosine T n) :=
  Complex.continuous_re.comp (fourier n).continuous

omit [Fact (0 < T)] in
theorem continuous_circleSine (n : ℤ) : Continuous (circleSine T n) :=
  Complex.continuous_im.comp (fourier n).continuous

omit [Fact (0 < T)] in
theorem abs_circleCosine_le_one (n : ℤ) (θ : AddCircle T) : |circleCosine T n θ| ≤ 1 := by
  calc
    _ ≤ ‖fourier n θ‖ := Complex.abs_re_le_norm _
    _ = 1 := by simp only [fourier_apply, Circle.norm_coe]

omit [Fact (0 < T)] in
theorem abs_circleSine_le_one (n : ℤ) (θ : AddCircle T) : |circleSine T n θ| ≤ 1 := by
  calc
    _ ≤ ‖fourier n θ‖ := Complex.abs_im_le_norm _
    _ = 1 := by simp only [fourier_apply, Circle.norm_coe]

def constantSourceCLM (α : ℝ≥0) : Source (X × AddCircle T) α →L[ℝ] Source X α :=
  angularAverageCLM (X := X) AddCircle.haarAddCircle (fun _ => 1) continuous_const (fun _ => by norm_num) α

def cosineSourceCLM (α : ℝ≥0) (n : ℤ) : Source (X × AddCircle T) α →L[ℝ] Source X α :=
  (2 : ℝ) • angularAverageCLM (X := X) AddCircle.haarAddCircle (circleCosine T n)
    (continuous_circleCosine T n) (abs_circleCosine_le_one T n) α

def sineSourceCLM (α : ℝ≥0) (n : ℤ) : Source (X × AddCircle T) α →L[ℝ] Source X α :=
  (2 : ℝ) • angularAverageCLM (X := X) AddCircle.haarAddCircle (circleSine T n)
    (continuous_circleSine T n) (abs_circleSine_le_one T n) α

@[simp] theorem constantSourceCLM_apply (α : ℝ≥0) (q : Source (X × AddCircle T) α) (x : X) :
    values (constantSourceCLM T α q) x = ∫ θ, values q (x, θ) ∂AddCircle.haarAddCircle := by
  change (∫ θ, (1 : ℝ) * values q (x, θ) ∂AddCircle.haarAddCircle) = _
  simp only [one_mul]

@[simp] theorem cosineSourceCLM_apply (α : ℝ≥0) (n : ℤ) (q : Source (X × AddCircle T) α) (x : X) :
    values (cosineSourceCLM T α n q) x =
      2 * ∫ θ, circleCosine T n θ * values q (x, θ) ∂AddCircle.haarAddCircle := rfl

@[simp] theorem sineSourceCLM_apply (α : ℝ≥0) (n : ℤ) (q : Source (X × AddCircle T) α) (x : X) :
    values (sineSourceCLM T α n q) x =
      2 * ∫ θ, circleSine T n θ * values q (x, θ) ∂AddCircle.haarAddCircle := rfl

theorem norm_constantSourceCLM_le (α : ℝ≥0) : ‖constantSourceCLM (X := X) T α‖ ≤ 1 :=
  norm_angularAverageCLM_le AddCircle.haarAddCircle (fun _ => 1) continuous_const (fun _ => by norm_num) α

theorem norm_cosineSourceCLM_le (α : ℝ≥0) (n : ℤ) : ‖cosineSourceCLM (X := X) T α n‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro q
  change ‖(2 : ℝ) • angularAverageSource AddCircle.haarAddCircle (circleCosine T n)
    (continuous_circleCosine T n) (abs_circleCosine_le_one T n) q‖ ≤ 2 * ‖q‖
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_left (norm_angularAverageSource_le _ _ _ _ q) (by norm_num)

theorem norm_sineSourceCLM_le (α : ℝ≥0) (n : ℤ) : ‖sineSourceCLM (X := X) T α n‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro q
  change ‖(2 : ℝ) • angularAverageSource AddCircle.haarAddCircle (circleSine T n)
    (continuous_circleSine T n) (abs_circleSine_le_one T n) q‖ ≤ 2 * ‖q‖
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_left (norm_angularAverageSource_le _ _ _ _ q) (by norm_num)


omit [CompactSpace X] in
theorem integrable_complex_source (α : ℝ≥0) (q : Source (X × AddCircle T) α) (x : X) :
    Integrable (fun θ : AddCircle T => (values q (x, θ) : ℂ)) AddCircle.haarAddCircle := by
  have hc : Continuous (fun θ : AddCircle T => (values q (x, θ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((values q).continuous.comp (continuous_const.prodMk continuous_id))
  exact Integrable.of_bound hc.aestronglyMeasurable ‖q‖
    (Filter.Eventually.of_forall (fun θ => by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using abs_values_le_norm q (x, θ)))

/-- Exact agreement with Mathlib's normalized complex Fourier coefficient. -/
theorem cosineSourceCLM_fourierCoeff (α : ℝ≥0) (n : ℤ) (q : Source (X × AddCircle T) α) (x : X) :
    values (cosineSourceCLM T α n q) x =
      2 * (fourierCoeff (fun θ : AddCircle T => (values q (x, θ) : ℂ)) n).re := by
  have hi := (integrable_complex_source T α q x).fourier_smul (-n)
  have h : (∫ θ, (fourier (-n) θ * (values q (x, θ) : ℂ)).re ∂AddCircle.haarAddCircle) =
      (fourierCoeff (fun θ : AddCircle T => (values q (x, θ) : ℂ)) n).re := integral_re hi
  simp only [fourier_neg, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at h
  rw [cosineSourceCLM_apply]
  change 2 * (∫ θ, (fourier n θ).re * values q (x, θ) ∂AddCircle.haarAddCircle) = _
  rw [h]

/-- The minus sign comes from the negative-frequency convention in fourierCoeff. -/
theorem sineSourceCLM_fourierCoeff (α : ℝ≥0) (n : ℤ) (q : Source (X × AddCircle T) α) (x : X) :
    values (sineSourceCLM T α n q) x =
      -2 * (fourierCoeff (fun θ : AddCircle T => (values q (x, θ) : ℂ)) n).im := by
  have hi := (integrable_complex_source T α q x).fourier_smul (-n)
  have h : (∫ θ, (fourier (-n) θ * (values q (x, θ) : ℂ)).im ∂AddCircle.haarAddCircle) =
      (fourierCoeff (fun θ : AddCircle T => (values q (x, θ) : ℂ)) n).im := integral_im hi
  simp only [fourier_neg, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, neg_mul, integral_neg] at h
  rw [sineSourceCLM_apply]
  change 2 * (∫ θ, (fourier n θ).im * values q (x, θ) ∂AddCircle.haarAddCircle) = _
  change -(∫ θ, (fourier n θ).im * values q (x, θ) ∂AddCircle.haarAddCircle) =
    (fourierCoeff (fun θ : AddCircle T => (values q (x, θ) : ℂ)) n).im at h
  linarith only [h]

end Steklov.Realization.Analytic.Holder
