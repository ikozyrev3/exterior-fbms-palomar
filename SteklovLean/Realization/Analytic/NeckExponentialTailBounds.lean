module

public import SteklovLean.Realization.Analytic.NeckExponentialTails

@[expose] public section

/-! Uniform scalar frequency bounds for the true exponential Green tails. -/
noncomputable section
open scoped BoundedContinuousFunction
namespace Steklov.Realization.Analytic.Neck
open Set MeasureTheory

theorem abs_expRightTail_le {k : ℝ} (hk : 0 < k) (q : ℝ →ᵇ ℝ) (s : ℝ) :
    |expRightTail k q s| ≤ ‖q‖ / k := by
  have hi := norm_integral_le_of_norm_le ((integrableOn_exp_mul_Ioi (show -k < 0 by linarith) s).const_mul ‖q‖)
    (Filter.Eventually.of_forall fun t => (show ‖Real.exp ((-k)*t) * q t‖ ≤ ‖q‖ * Real.exp ((-k)*t) from by
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_left (q.norm_coe_le_norm t) (Real.exp_pos _).le).trans_eq (by ring)))
  rw [integral_const_mul,integral_exp_mul_Ioi (show -k < 0 by linarith) s] at hi
  unfold expRightTail
  rw [abs_mul,abs_of_pos (Real.exp_pos _)]
  apply (mul_le_mul_of_nonneg_left hi (Real.exp_pos _).le).trans_eq
  have he : Real.exp (k*s) * Real.exp ((-k)*s) = 1 := by
    rw [← Real.exp_add,show k*s+(-k)*s = 0 by ring,Real.exp_zero]
  field_simp
  simp only [neg_mul] at he
  nlinarith only [congrArg (fun x : ℝ => x * ‖q‖) he]

theorem abs_expLeftTail_le {k : ℝ} (hk : 0 < k) (q : ℝ →ᵇ ℝ) (s : ℝ) :
    |expLeftTail k q s| ≤ ‖q‖ / k := by
  have hi := norm_integral_le_of_norm_le ((integrableOn_exp_mul_Iic hk s).const_mul ‖q‖)
    (Filter.Eventually.of_forall fun t => (show ‖Real.exp (k*t) * q t‖ ≤ ‖q‖ * Real.exp (k*t) from by
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_left (q.norm_coe_le_norm t) (Real.exp_pos _).le).trans_eq (by ring)))
  rw [integral_const_mul,integral_exp_mul_Iic hk s] at hi
  unfold expLeftTail
  rw [abs_mul,abs_of_pos (Real.exp_pos _)]
  apply (mul_le_mul_of_nonneg_left hi (Real.exp_pos _).le).trans_eq
  have he : Real.exp ((-k)*s) * Real.exp (k*s) = 1 := by
    rw [← Real.exp_add,show (-k)*s+k*s = 0 by ring,Real.exp_zero]
  field_simp
  simp only [neg_mul] at he
  nlinarith only [congrArg (fun x : ℝ => x * ‖q‖) he]

end Steklov.Realization.Analytic.Neck
