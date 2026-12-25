module

public import SteklovLean.Realization.Analytic.Holder.CircleProjection

@[expose] public section

/-! # Hölder decay of actual circle Fourier coefficients
Translation is on the entire circle with Haar measure. The half-wave phase
and quotient-distance estimate are proved, not assumed. This supplies decay
for general Hölder functions without a Fourier summability hypothesis.
-/

open scoped NNReal
noncomputable section
namespace Steklov.Realization.Analytic.Holder
open MeasureTheory
variable (T : ℝ) [Fact (0 < T)]

omit [Fact (0 < T)] in
theorem fourier_argument_add (n : ℤ) (x y : AddCircle T) :
    fourier n (x + y) = fourier n x * fourier n y := by
  simp only [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]

theorem circle_fourierCoeff_translate (f : AddCircle T → ℂ) (a : AddCircle T) (n : ℤ) :
    fourierCoeff (fun θ => f (θ + a)) n = fourier n a * fourierCoeff f n := by
  have he (θ : AddCircle T) : fourier (-n) θ * f (θ + a) =
      fourier n a * (fourier (-n) (θ + a) * f (θ + a)) := by
    rw [fourier_argument_add]
    have hc : fourier n a * fourier (-n) a = 1 := by
      rw [← fourier_add, add_neg_cancel, fourier_zero]
    calc
      _ = (fourier n a * fourier (-n) a) * (fourier (-n) θ * f (θ + a)) := by rw [hc, one_mul]
      _ = _ := by ring
  unfold fourierCoeff
  simp_rw [smul_eq_mul, he]
  rw [integral_const_mul]
  exact congrArg (fun z : ℂ => fourier n a * z)
    (integral_add_right_eq_self (μ := AddCircle.haarAddCircle) (fun θ => fourier (-n) θ * f θ) a)

theorem circle_fourierCoeff_difference (f : AddCircle T → ℂ) (hf : Continuous f)
    (a : AddCircle T) (n : ℤ) :
    fourierCoeff (fun θ => f (θ + a) - f θ) n = (fourier n a - 1) * fourierCoeff f n := by
  have hi := hf.integrable_of_hasCompactSupport (μ := AddCircle.haarAddCircle) (HasCompactSupport.of_compactSpace f)
  have hshift : Continuous (fun θ => f (θ + a)) := hf.comp (continuous_id.add continuous_const)
  have his := hshift.integrable_of_hasCompactSupport (μ := AddCircle.haarAddCircle) (HasCompactSupport.of_compactSpace _)
  have heq : fourierCoeff (fun θ => f (θ + a) - f θ) n =
      fourierCoeff (fun θ => f (θ + a)) n - fourierCoeff f n := by
    unfold fourierCoeff
    simp_rw [smul_sub]
    exact integral_sub (his.fourier_smul (-n)) (hi.fourier_smul (-n))
  rw [heq, circle_fourierCoeff_translate]
  ring

theorem circle_fourierCoeff_phase_bound {f : AddCircle T → ℂ} (hf : Continuous f)
    {H : ℝ} {α : ℝ≥0}
    (hHolder : ∀ x y, ‖f x - f y‖ ≤ H * dist x y ^ (α : ℝ)) (a : AddCircle T) (n : ℤ) :
    ‖fourier n a - 1‖ * ‖fourierCoeff f n‖ ≤ H * ‖a‖ ^ (α : ℝ) := by
  have hb : ∀ θ : AddCircle T, ‖fourier (-n) θ • (f (θ + a) - f θ)‖ ≤ H * ‖a‖ ^ (α : ℝ) := by
    intro θ
    rw [norm_smul]
    simp only [fourier_apply, Circle.norm_coe, one_mul]
    simpa only [dist_eq_norm, add_sub_cancel_left] using hHolder (θ + a) θ
  have h := norm_integral_le_of_norm_le_const (μ := AddCircle.haarAddCircle)
    (Filter.Eventually.of_forall hb)
  change ‖fourierCoeff (fun θ => f (θ + a) - f θ) n‖ ≤ _ at h
  rw [circle_fourierCoeff_difference T f hf a n, norm_mul] at h
  simpa only [probReal_univ, mul_one] using h

/-- The character of frequency n changes sign under its half-wave shift. -/
theorem fourier_half_wave (n : ℕ) (hn : n ≠ 0) :
    fourier (n : ℤ) ((T / (2 * (n : ℝ)) : ℝ) : AddCircle T) = -1 := by
  have hT : T ≠ 0 := (Fact.out : 0 < T).ne'
  rw [fourier_coe_apply]
  have he : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * ((T / (2 * (n : ℝ)) : ℝ) : ℂ) / (T : ℂ) =
      (Real.pi : ℂ) * Complex.I := by
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hTC : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT
    push_cast
    field_simp [hnC, hTC]
  rw [show ((n : ℤ) : ℂ) = (n : ℂ) from by simp, he, Complex.exp_pi_mul_I]

theorem circle_half_wave_norm_le (n : ℕ) (hn : n ≠ 0) :
    ‖((T / (2 * (n : ℝ)) : ℝ) : AddCircle T)‖ ≤ T / (2 * (n : ℝ)) := by
  have hp : 0 ≤ T / (2 * (n : ℝ)) := div_nonneg (Fact.out : 0 < T).le (by positivity)
  simpa only [Real.norm_eq_abs, abs_of_nonneg hp] using
    (QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples T) (m := T / (2 * (n : ℝ))))

theorem circle_fourierCoeff_holder_decay {f : AddCircle T → ℂ} (hf : Continuous f)
    {H : ℝ} (hH : 0 ≤ H) {α : ℝ≥0}
    (hHolder : ∀ x y, ‖f x - f y‖ ≤ H * dist x y ^ (α : ℝ)) (n : ℕ) (hn : n ≠ 0) :
    2 * ‖fourierCoeff f (n : ℤ)‖ ≤ H * (T / (2 * (n : ℝ))) ^ (α : ℝ) := by
  have h := circle_fourierCoeff_phase_bound T hf hHolder
    ((T / (2 * (n : ℝ)) : ℝ) : AddCircle T) (n : ℤ)
  rw [fourier_half_wave T n hn] at h
  norm_num at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg _) (circle_half_wave_norm_le T n hn) α.coe_nonneg) hH)


variable {X : Type*} [MetricSpace X] [CompactSpace X]

omit [CompactSpace X] in
theorem source_complex_fourier_decay {α : ℝ≥0} (q : Source (X × AddCircle T) α)
    (x : X) (n : ℕ) (hn : n ≠ 0) :
    2 * ‖fourierCoeff (fun θ : AddCircle T => (values q (x, θ) : ℂ)) (n : ℤ)‖ ≤
      ‖q‖ * (T / (2 * (n : ℝ))) ^ (α : ℝ) := by
  have hc : Continuous (fun θ : AddCircle T => (values q (x, θ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((values q).continuous.comp (continuous_const.prodMk continuous_id))
  apply circle_fourierCoeff_holder_decay T hc (norm_nonneg q) _ n hn
  intro θ φ
  have hh := values_holder_bound q (x, θ) (x, φ)
  simp only [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] at hh
  simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hh

theorem cosineSourceCLM_value_decay {α : ℝ≥0} (q : Source (X × AddCircle T) α)
    (x : X) (n : ℕ) (hn : n ≠ 0) :
    |values (cosineSourceCLM T α (n : ℤ) q) x| ≤ ‖q‖ * (T / (2 * (n : ℝ))) ^ (α : ℝ) := by
  rw [cosineSourceCLM_fourierCoeff, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)).trans
    (source_complex_fourier_decay T q x n hn)

theorem sineSourceCLM_value_decay {α : ℝ≥0} (q : Source (X × AddCircle T) α)
    (x : X) (n : ℕ) (hn : n ≠ 0) :
    |values (sineSourceCLM T α (n : ℤ) q) x| ≤ ‖q‖ * (T / (2 * (n : ℝ))) ^ (α : ℝ) := by
  rw [sineSourceCLM_fourierCoeff, abs_mul, abs_neg,
    abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  exact (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (by norm_num)).trans
    (source_complex_fourier_decay T q x n hn)


end Steklov.Realization.Analytic.Holder
