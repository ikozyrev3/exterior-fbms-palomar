module

public import SteklovLean.Realization.Analytic.Holder.CircleFourierDecay
public import SteklovLean.Realization.Analytic.Holder.CircleWeakSecond

@[expose] public section

/-! # Genuine C²,α boundary data force frequency-weighted real coefficient decay
Two actual coordinate derivative identities and a Hölder second derivative
are used. No Fourier summability or coefficient decay is an input hypothesis.
-/
open scoped NNReal
noncomputable section
namespace Steklov.Realization.Analytic.Holder
local instance localInstance_24d6d3c7_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem circleSource_complex_fourier_decay {α : ℝ≥0}
    (q : Source (AddCircle (2 * Real.pi)) α) (n : ℕ) (hn : n ≠ 0) :
    2 * ‖fourierCoeff (fun θ : AddCircle (2 * Real.pi) => (values q θ : ℂ)) (n : ℤ)‖ ≤
      ‖q‖ * (Real.pi / (n : ℝ)) ^ (α : ℝ) := by
  have hc : Continuous (fun θ : AddCircle (2 * Real.pi) => (values q θ : ℂ)) :=
    Complex.continuous_ofReal.comp (values q).continuous
  have hh (x y : AddCircle (2 * Real.pi)) :
      ‖(values q x : ℂ) - (values q y : ℂ)‖ ≤ ‖q‖ * dist x y ^ (α : ℝ) := by
    simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using values_holder_bound q x y
  have hd := circle_fourierCoeff_holder_decay (2 * Real.pi) hc (norm_nonneg q) hh n hn
  have he : 2 * Real.pi / (2 * (n : ℝ)) = Real.pi / (n : ℝ) := by ring
  simpa only [he] using hd

theorem circleSource_real_moment_decay {α : ℝ≥0}
    (q : Source (AddCircle (2 * Real.pi)) α) (sine : Bool) (n : ℕ) (hn : n ≠ 0) :
    2 * |angularMoment (2 * Real.pi) (values q) sine (n : ℤ)| ≤
      ‖q‖ * (Real.pi / (n : ℝ)) ^ (α : ℝ) := by
  rw [angularMoment_fourierCoeff (2 * Real.pi) (values q).continuous]
  have hb := circleSource_complex_fourier_decay q n hn
  cases sine
  · exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)).trans hb
  · simpa only [ite_true, abs_neg] using
      (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (by norm_num)).trans hb

theorem circleSecondHolder_real_coefficient_decay {α : ℝ≥0}
    (f₀ f₁ : C(AddCircle (2 * Real.pi), ℝ)) (q : Source (AddCircle (2 * Real.pi)) α)
    (h₀ : ∀ t : ℝ, HasDerivAt (fun x : ℝ => f₀ (x : AddCircle (2 * Real.pi)))
      (f₁ (t : AddCircle (2 * Real.pi))) t)
    (h₁ : ∀ t : ℝ, HasDerivAt (fun x : ℝ => f₁ (x : AddCircle (2 * Real.pi)))
      (values q (t : AddCircle (2 * Real.pi))) t)
    (sine : Bool) (n : ℕ) (hn : n ≠ 0) :
    |2 * angularMoment (2 * Real.pi) f₀ sine (n : ℤ)| ≤
      (‖q‖ * (Real.pi / (n : ℝ)) ^ (α : ℝ)) / (n : ℝ) ^ 2 := by
  have he := angularMoment_second_coordinate_derivative f₀ f₁
    ⟨values q, (values q).continuous⟩ h₀ h₁ sine (n : ℤ)
  change angularMoment (2 * Real.pi) (values q) sine (n : ℤ) =
    -((n : ℤ) : ℝ) ^ 2 * angularMoment (2 * Real.pi) f₀ sine (n : ℤ) at he
  simp only [Int.cast_natCast] at he
  have ha := congrArg abs he
  simp only [abs_mul, abs_neg, abs_sq] at ha
  have hb := circleSource_real_moment_decay q sine n hn
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  apply (le_div_iff₀ (sq_pos_of_ne_zero hnR)).mpr
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  nlinarith only [ha, hb]

/-- The n^α growth in harmonic Hölder norms exactly cancels coefficient decay. -/
theorem circleSecondHolder_weighted_coefficient_decay {α : ℝ≥0}
    (f₀ f₁ : C(AddCircle (2 * Real.pi), ℝ)) (q : Source (AddCircle (2 * Real.pi)) α)
    (h₀ : ∀ t : ℝ, HasDerivAt (fun x : ℝ => f₀ (x : AddCircle (2 * Real.pi)))
      (f₁ (t : AddCircle (2 * Real.pi))) t)
    (h₁ : ∀ t : ℝ, HasDerivAt (fun x : ℝ => f₁ (x : AddCircle (2 * Real.pi)))
      (values q (t : AddCircle (2 * Real.pi))) t)
    (sine : Bool) (n : ℕ) (hn : n ≠ 0) :
    (n : ℝ) ^ (α : ℝ) * |2 * angularMoment (2 * Real.pi) f₀ sine (n : ℤ)| ≤
      (‖q‖ * Real.pi ^ (α : ℝ)) / (n : ℝ) ^ 2 := by
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hcancel : (n : ℝ) ^ (α : ℝ) * (Real.pi / (n : ℝ)) ^ (α : ℝ) = Real.pi ^ (α : ℝ) := by
    rw [← Real.mul_rpow hn0.le (by positivity)]
    congr 1
    field_simp
  calc
    _ ≤ (n : ℝ) ^ (α : ℝ) * ((‖q‖ * (Real.pi / (n : ℝ)) ^ (α : ℝ)) / (n : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left (circleSecondHolder_real_coefficient_decay f₀ f₁ q h₀ h₁ sine n hn) (by positivity)
    _ = _ := by
      rw [← mul_div_assoc]
      congr 1
      calc
        _ = ‖q‖ * ((n : ℝ) ^ (α : ℝ) * (Real.pi / (n : ℝ)) ^ (α : ℝ)) := by ring
        _ = _ := by rw [hcancel]

end Steklov.Realization.Analytic.Holder
