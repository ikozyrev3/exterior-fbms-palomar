module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

/-! Genuine exponential tails of any bounded continuous scalar source. -/
noncomputable section
open scoped BoundedContinuousFunction
namespace Steklov.Realization.Analytic.Neck
open Set MeasureTheory

theorem integrableOn_exp_times_bounded (q : ℝ →ᵇ ℝ) (a : ℝ) (A : Set ℝ)
    (hi : IntegrableOn (fun t : ℝ => Real.exp (a*t)) A volume) :
    IntegrableOn (fun t : ℝ => Real.exp (a*t) * q t) A volume := by
  apply (hi.const_mul ‖q‖).mono'
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul q.continuous).aestronglyMeasurable)
  apply Filter.Eventually.of_forall
  intro t
  change |Real.exp (a*t) * q t| ≤ ‖q‖ * Real.exp (a*t)
  rw [abs_mul,abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left (q.norm_coe_le_norm t) (Real.exp_pos _).le).trans_eq (by ring)

def expRightTail (k : ℝ) (q : ℝ →ᵇ ℝ) (s : ℝ) : ℝ :=
  Real.exp (k*s) * ∫ t in Ioi s, Real.exp ((-k)*t) * q t

def expLeftTail (k : ℝ) (q : ℝ →ᵇ ℝ) (s : ℝ) : ℝ :=
  Real.exp ((-k)*s) * ∫ t in Iic s, Real.exp (k*t) * q t

theorem hasDerivAt_expRightTail {k : ℝ} (hk : 0 < k) (q : ℝ →ᵇ ℝ) (s : ℝ) :
    HasDerivAt (expRightTail k q) (k * expRightTail k q s - q s) s := by
  let f : ℝ → ℝ := fun t => Real.exp ((-k)*t) * q t
  have hc : Continuous f := (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul q.continuous
  have hi (a : ℝ) : IntegrableOn f (Ioi a) volume :=
    integrableOn_exp_times_bounded q (-k) (Ioi a) (integrableOn_exp_mul_Ioi (by linarith) a)
  have hp := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have he : (fun a => ∫ t in Ioi a, f t) =
      (fun a => (∫ t in Ioi (0 : ℝ), f t) - ∫ t in (0 : ℝ)..a, f t) := by
    funext a
    have h := intervalIntegral.integral_Ioi_sub_Ioi' (hi 0) (hi a)
    linarith only [h]
  have ht : HasDerivAt (fun a => ∫ t in Ioi a, f t) (-f s) s := by
    rw [he]
    exact hp.const_sub _
  have he' := (Real.hasDerivAt_exp (k*s)).comp s ((hasDerivAt_id s).const_mul k)
  apply (he'.mul ht).congr_deriv
  have hcancel : Real.exp (k*s) * Real.exp ((-k)*s) = 1 := by
    rw [← Real.exp_add]
    rw [show k*s+(-k)*s = 0 by ring,Real.exp_zero]
  dsimp [expRightTail,f]
  nlinarith only [congrArg (fun x : ℝ => x * q s) hcancel]

theorem hasDerivAt_expLeftTail {k : ℝ} (hk : 0 < k) (q : ℝ →ᵇ ℝ) (s : ℝ) :
    HasDerivAt (expLeftTail k q) (q s - k * expLeftTail k q s) s := by
  let f : ℝ → ℝ := fun t => Real.exp (k*t) * q t
  have hc : Continuous f := (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul q.continuous
  have hi (a : ℝ) : IntegrableOn f (Iic a) volume :=
    integrableOn_exp_times_bounded q k (Iic a) (integrableOn_exp_mul_Iic hk a)
  have hp := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have he : (fun a => ∫ t in Iic a, f t) =
      (fun a => (∫ t in Iic (0 : ℝ), f t) + ∫ t in (0 : ℝ)..a, f t) := by
    funext a
    have h := intervalIntegral.integral_Iic_sub_Iic (hi 0) (hi a)
    linarith only [h]
  have ht : HasDerivAt (fun a => ∫ t in Iic a, f t) (f s) s := by
    rw [he]
    exact hp.const_add _
  have he' := (Real.hasDerivAt_exp ((-k)*s)).comp s ((hasDerivAt_id s).const_mul (-k))
  apply (he'.mul ht).congr_deriv
  have hcancel : Real.exp ((-k)*s) * Real.exp (k*s) = 1 := by
    rw [← Real.exp_add]
    rw [show (-k)*s+k*s = 0 by ring,Real.exp_zero]
  dsimp [expLeftTail,f]
  nlinarith only [congrArg (fun x : ℝ => x * q s) hcancel]

end Steklov.Realization.Analytic.Neck
