module

public import SteklovLean.Realization.Analytic.Holder.FiniteCircleHolder
public import SteklovLean.Realization.Analytic.NeckFiniteDirichletError

@[expose] public section

/-! # Twice differentiating an actual higher real trigonometric series
Only absolute coefficient moment summability is assumed here; applications
must establish it from their actual input functions.
-/
noncomputable section
namespace Steklov.Realization.Analytic.Holder
open Steklov.Realization.Analytic.Neck

def higherTrigonometricSeries (a : ℕ → ℝ) (sine : Bool) (θ : ℝ) : ℝ :=
  ∑' k : ℕ, a k * realAngularMode (2 * Real.pi) sine ((k + 2 : ℕ) : ℤ) (θ : AddCircle (2 * Real.pi))

def higherTrigonometricFirst (a : ℕ → ℝ) (sine : Bool) (θ : ℝ) : ℝ :=
  ∑' k : ℕ, a k * ((if sine then ((k + 2 : ℕ) : ℝ) else -((k + 2 : ℕ) : ℝ)) *
    realAngularMode (2 * Real.pi) (!sine) ((k + 2 : ℕ) : ℤ) (θ : AddCircle (2 * Real.pi)))

def higherTrigonometricSecond (a : ℕ → ℝ) (sine : Bool) (θ : ℝ) : ℝ :=
  ∑' k : ℕ, -((k + 2 : ℕ) : ℝ)^2 * (a k *
    realAngularMode (2 * Real.pi) sine ((k + 2 : ℕ) : ℤ) (θ : AddCircle (2 * Real.pi)))

theorem summable_higherTrigonometric_terms {a : ℕ → ℝ} (ha : Summable (fun k => |a k|))
    (sine : Bool) (θ : ℝ) :
    Summable (fun k : ℕ => a k * realAngularMode (2 * Real.pi) sine ((k + 2 : ℕ) : ℤ)
      (θ : AddCircle (2 * Real.pi))) := by
  apply Summable.of_norm_bounded ha
  intro k
  rw [Real.norm_eq_abs, abs_mul]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (abs_realAngularMode_le_one _ _ _) (abs_nonneg (a k))

theorem norm_higherTrigonometricFirst_term_le (a : ℕ → ℝ) (sine : Bool) (k : ℕ) (θ : ℝ) :
    ‖a k * ((if sine then ((k + 2 : ℕ) : ℝ) else -((k + 2 : ℕ) : ℝ)) *
      realAngularMode (2 * Real.pi) (!sine) ((k + 2 : ℕ) : ℤ) (θ : AddCircle (2 * Real.pi)))‖ ≤
      ((k + 2 : ℕ) : ℝ) * |a k| := by
  have he : |if sine then ((k + 2 : ℕ) : ℝ) else -((k + 2 : ℕ) : ℝ)| = ((k + 2 : ℕ) : ℝ) := by
    cases sine <;> simp only [Bool.false_eq_true, ite_false, ite_true, abs_neg] <;> exact abs_of_nonneg (by positivity)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, he]
  calc
    _ ≤ |a k| * (((k + 2 : ℕ) : ℝ) * 1) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (abs_realAngularMode_le_one _ _ _) (by positivity)) (abs_nonneg _)
    _ = _ := by ring

theorem hasDerivAt_higherTrigonometricSeries {a : ℕ → ℝ}
    (h0 : Summable (fun k => |a k|))
    (h1 : Summable (fun k => ((k + 2 : ℕ) : ℝ) * |a k|)) (sine : Bool) (θ : ℝ) :
    HasDerivAt (higherTrigonometricSeries a sine) (higherTrigonometricFirst a sine θ) θ := by
  apply hasDerivAt_tsum h1
    (fun k x => (hasDerivAt_realAngularMode sine (k + 2) x).const_mul (a k))
    (norm_higherTrigonometricFirst_term_le a sine)
    (summable_higherTrigonometric_terms h0 sine θ) θ

theorem hasDerivAt_higherTrigonometricFirst {a : ℕ → ℝ}
    (h1 : Summable (fun k => ((k + 2 : ℕ) : ℝ) * |a k|))
    (h2 : Summable (fun k => ((k + 2 : ℕ) : ℝ)^2 * |a k|)) (sine : Bool) (θ : ℝ) :
    HasDerivAt (higherTrigonometricFirst a sine) (higherTrigonometricSecond a sine θ) θ := by
  have hd (k : ℕ) (x : ℝ) : HasDerivAt
      (fun y : ℝ => a k * ((if sine then ((k + 2 : ℕ) : ℝ) else -((k + 2 : ℕ) : ℝ)) *
        realAngularMode (2 * Real.pi) (!sine) ((k + 2 : ℕ) : ℤ) (y : AddCircle (2 * Real.pi))))
      (-((k + 2 : ℕ) : ℝ)^2 * (a k * realAngularMode (2 * Real.pi) sine ((k + 2 : ℕ) : ℤ)
        (x : AddCircle (2 * Real.pi)))) x := by
    convert! ((hasDerivAt_realAngularMode (!sine) (k + 2) x).const_mul
      (if sine then ((k + 2 : ℕ) : ℝ) else -((k + 2 : ℕ) : ℝ))).const_mul (a k) using 1
    cases sine <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false, ite_true] <;> ring
  have hb (k : ℕ) (x : ℝ) : ‖-((k + 2 : ℕ) : ℝ)^2 * (a k *
      realAngularMode (2 * Real.pi) sine ((k + 2 : ℕ) : ℤ) (x : AddCircle (2 * Real.pi)))‖ ≤
        ((k + 2 : ℕ) : ℝ)^2 * |a k| := by
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _), abs_mul]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (abs_realAngularMode_le_one _ _ _) (abs_nonneg (a k))
  exact hasDerivAt_tsum h2 hd hb (Summable.of_norm_bounded h1 (fun k => norm_higherTrigonometricFirst_term_le a sine k θ)) θ

theorem higherTrigonometric_second_deriv {a : ℕ → ℝ}
    (h0 : Summable (fun k => |a k|))
    (h1 : Summable (fun k => ((k + 2 : ℕ) : ℝ) * |a k|))
    (h2 : Summable (fun k => ((k + 2 : ℕ) : ℝ)^2 * |a k|)) (sine : Bool) (θ : ℝ) :
    deriv (deriv (higherTrigonometricSeries a sine)) θ = higherTrigonometricSecond a sine θ := by
  have he : deriv (higherTrigonometricSeries a sine) = higherTrigonometricFirst a sine :=
    funext fun x => (hasDerivAt_higherTrigonometricSeries h0 h1 sine x).deriv
  rw [he]
  exact (hasDerivAt_higherTrigonometricFirst h1 h2 sine θ).deriv

end Steklov.Realization.Analytic.Holder
