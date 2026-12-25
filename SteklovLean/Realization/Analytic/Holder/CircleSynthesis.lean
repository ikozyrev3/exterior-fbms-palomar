module

public import SteklovLean.Realization.Analytic.Holder.CircleProjection

@[expose] public section

/-! # Exact Fourier readings of uniformly summable circle series
Integration/summation is justified by the supplied summable sup majorant;
applications derive that majorant from the original cylinder source. Real
mode-pair coefficients use the actual normalized Haar Fourier convention.
-/

open scoped ComplexConjugate
noncomputable section
namespace Steklov.Realization.Analytic.Holder
open MeasureTheory
variable (T : ℝ) [Fact (0 < T)]

theorem circle_fourierCoeff_tsum {f : ℕ → AddCircle T → ℂ} (hf : ∀ i, Continuous (f i))
    {u : ℕ → ℝ} (hu : Summable u) (hb : ∀ i θ, ‖f i θ‖ ≤ u i) (n : ℤ) :
    fourierCoeff (fun θ => ∑' i, f i θ) n = ∑' i, fourierCoeff (f i) n := by
  let F := fun i θ => fourier (-n) θ • f i θ
  have hF : ∀ i, Integrable (F i) AddCircle.haarAddCircle := by
    intro i
    exact ((hf i).integrable_of_hasCompactSupport (μ := AddCircle.haarAddCircle)
      (HasCompactSupport.of_compactSpace _)).fourier_smul (-n)
  have hFb : ∀ i θ, ‖F i θ‖ ≤ u i := by
    intro i θ
    simp only [F, norm_smul, fourier_apply, Circle.norm_coe, one_mul]
    exact hb i θ
  have hFnorm : Summable (fun i => ∫ θ, ‖F i θ‖ ∂AddCircle.haarAddCircle) := by
    apply Summable.of_nonneg_of_le (fun i => integral_nonneg (fun θ => norm_nonneg _)) _ hu
    intro i
    have h := integral_mono (hF i).norm (integrable_const (u i)) (hFb i)
    simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using h
  have hex := integral_tsum_of_summable_integral_norm hF hFnorm
  unfold fourierCoeff
  calc
    _ = ∫ θ, ∑' i, F i θ ∂AddCircle.haarAddCircle := by
      apply integral_congr_ae
      filter_upwards with θ
      exact (((hu.of_norm_bounded (fun i => hb i θ)).hasSum.const_smul (fourier (-n) θ)).tsum_eq).symm
    _ = _ := hex.symm

omit [Fact (0 < T)] in
theorem real_mode_pair_complex_identity (n : ℤ) (a b : ℝ) (θ : AddCircle T) :
    ((a * circleCosine T n θ + b * circleSine T n θ : ℝ) : ℂ) =
      (((a : ℂ) - Complex.I * b) / 2) * fourier n θ +
        (((a : ℂ) + Complex.I * b) / 2) * fourier (-n) θ := by
  apply Complex.ext <;>
    simp [circleCosine, circleSine, Complex.mul_re, Complex.mul_im] <;> ring

theorem fourierCoeff_real_mode_pair (n m : ℤ) (a b : ℝ) :
    fourierCoeff (fun θ : AddCircle T => ((a * circleCosine T n θ + b * circleSine T n θ : ℝ) : ℂ)) m =
      (((a : ℂ) - Complex.I * b) / 2) * (if m = n then (1 : ℂ) else 0) +
        (((a : ℂ) + Complex.I * b) / 2) * (if m = -n then (1 : ℂ) else 0) := by
  have heq : (fun θ : AddCircle T => ((a * circleCosine T n θ + b * circleSine T n θ : ℝ) : ℂ)) =
      (fun θ => (((a : ℂ) - Complex.I * b) / 2) * fourier n θ) +
        (fun θ => (((a : ℂ) + Complex.I * b) / 2) * fourier (-n) θ) :=
    funext (real_mode_pair_complex_identity T n a b)
  have hi (k : ℤ) : Integrable (fun θ : AddCircle T => fourier k θ) AddCircle.haarAddCircle :=
    (fourier k).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [heq, fourierCoeff.add ((hi n).const_mul _) ((hi (-n)).const_mul _)]
  change fourierCoeff (fun θ : AddCircle T => (((a : ℂ) - Complex.I * b) / 2) * fourier n θ) m +
    fourierCoeff (fun θ : AddCircle T => (((a : ℂ) + Complex.I * b) / 2) * fourier (-n) θ) m = _
  rw [fourierCoeff.const_mul, fourierCoeff.const_mul, fourierCoeff_fourier, fourierCoeff_fourier]
  simp only [Pi.single_apply]

theorem fourierCoeff_real_mode_pair_positive (n k : ℕ) (hn : 0 < n) (hk : 0 < k) (a b : ℝ) :
    fourierCoeff (fun θ : AddCircle T => ((a * circleCosine T (n : ℤ) θ + b * circleSine T (n : ℤ) θ : ℝ) : ℂ)) (k : ℤ) =
      if k = n then ((a : ℂ) - Complex.I * b) / 2 else 0 := by
  rw [fourierCoeff_real_mode_pair]
  have hneg : (k : ℤ) ≠ -(n : ℤ) := by omega
  by_cases hkn : k = n
  · subst k
    simp [hneg]
  · have hne : (k : ℤ) ≠ (n : ℤ) := by exact_mod_cast hkn
    simp [hkn, hne, hneg]


/-- Negative frequencies of a real function are the conjugate coefficients. -/
theorem circle_fourierCoeff_real_neg (f : AddCircle T → ℝ) (n : ℤ) :
    fourierCoeff (fun θ => (f θ : ℂ)) (-n) = conj (fourierCoeff (fun θ => (f θ : ℂ)) n) := by
  unfold fourierCoeff
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards with θ
  simp [smul_eq_mul]

end Steklov.Realization.Analytic.Holder
