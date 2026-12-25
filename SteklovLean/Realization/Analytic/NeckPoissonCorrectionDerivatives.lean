module

public import SteklovLean.Realization.Analytic.NeckPoissonTailDecomposition

@[expose] public section

/-! # Actual derivatives of the vanishing Jacobi-to-Poisson correction -/
noncomputable section
namespace Steklov.Realization.Analytic.Neck

def modeRightPoissonCorrectionFirst (k S t : ℝ) : ℝ :=
  Real.exp (k*(t-S)) * (k*(zeroField S-zeroField t)-neckPotential t)/(k-zeroField S)

def modeRightPoissonCorrectionSecond (k S t : ℝ) : ℝ :=
  Real.exp (k*(t-S)) * (k^2*(zeroField S-zeroField t)-2*k*neckPotential t+
    2*zeroField t*neckPotential t)/(k-zeroField S)

def modeRightPoissonCorrectionThird (k S t : ℝ) : ℝ :=
  Real.exp (k*(t-S)) * (k^3*(zeroField S-zeroField t)-3*k^2*neckPotential t+
    6*k*zeroField t*neckPotential t+2*(neckPotential t)^2-
    4*(zeroField t)^2*neckPotential t)/(k-zeroField S)

theorem hasDerivAt_tail_exp (k S t : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (k*(x-S))) (Real.exp (k*(t-S))*k) t := by
  simpa only [mul_one, sub_zero] using!
    (((hasDerivAt_id t).sub_const S).const_mul k).exp

theorem hasDerivAt_modeRightPoissonCorrection (k S t : ℝ) :
    HasDerivAt (modeRightPoissonCorrection k S) (modeRightPoissonCorrectionFirst k S t) t := by
  have h := ((hasDerivAt_tail_exp k S t).mul
    ((hasDerivAt_const t (zeroField S)).sub (hasDerivAt_zeroField t))).div_const (k-zeroField S)
  apply h.congr_deriv
  unfold modeRightPoissonCorrectionFirst
  simp only [Pi.sub_apply]
  ring

theorem hasDerivAt_modeRightPoissonCorrectionFirst (k S t : ℝ) :
    HasDerivAt (modeRightPoissonCorrectionFirst k S) (modeRightPoissonCorrectionSecond k S t) t := by
  have h := ((hasDerivAt_tail_exp k S t).mul
    ((((hasDerivAt_const t (zeroField S)).sub (hasDerivAt_zeroField t)).const_mul k).sub
      (hasDerivAt_neckPotential t))).div_const (k-zeroField S)
  apply h.congr_deriv
  unfold modeRightPoissonCorrectionSecond
  simp only [Pi.sub_apply]
  ring

theorem hasDerivAt_modeRightPoissonCorrectionSecond (k S t : ℝ) :
    HasDerivAt (modeRightPoissonCorrectionSecond k S) (modeRightPoissonCorrectionThird k S t) t := by
  have h := ((hasDerivAt_tail_exp k S t).mul
    (((((hasDerivAt_const t (zeroField S)).sub (hasDerivAt_zeroField t)).const_mul (k^2)).sub
      ((hasDerivAt_neckPotential t).const_mul (2*k))).add
      (((hasDerivAt_zeroField t).const_mul 2).mul (hasDerivAt_neckPotential t)))).div_const (k-zeroField S)
  apply h.congr_deriv
  unfold modeRightPoissonCorrectionThird
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.add_apply]
  ring

theorem modeLeftPoissonCorrection_reflection (k S t : ℝ) :
    modeLeftPoissonCorrection k S t = modeRightPoissonCorrection k S (-t) := by
  unfold modeLeftPoissonCorrection modeRightPoissonCorrection
  have hZ : zeroField (-t) = -zeroField t := by simp [zeroField]
  rw [hZ]
  congr 2
  · congr 1
    ring
  · ring

theorem abs_zeroField_sub_le (s t : ℝ) : |zeroField s-zeroField t| ≤ |s-t| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x (_ : x ∈ (Set.univ : Set ℝ)) => (hasDerivAt_zeroField x).hasDerivWithinAt)
    (fun x (_ : x ∈ (Set.univ : Set ℝ)) => abs_neckPotential_le x)
    convex_univ (Set.mem_univ t) (Set.mem_univ s)
  simpa only [Real.norm_eq_abs, one_mul] using! h

/-- Vanishing of the correction numerator at the end gives a genuine
boundary-distance factor, uniform in neck length. -/
theorem abs_zeroField_end_difference_le {S t : ℝ} (ht : t ≤ S) :
    |zeroField S-zeroField t| ≤ S-t := by
  simpa only [abs_of_nonneg (sub_nonneg.mpr ht)] using abs_zeroField_sub_le S t

end Steklov.Realization.Analytic.Neck
