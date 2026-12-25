module

public import SteklovLean.Realization.Analytic.Holder.FiniteCircleHolder
public import SteklovLean.Realization.Analytic.NeckPoissonCorrectionJet

@[expose] public section

/-! # Actual coordinate differentiation of the full correction mode -/
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder
local instance localInstance_7470dcfd_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def rightCorrectionLiftedMode (S : ℝ) (n : ℕ) (sine : Bool) (t θ : ℝ) : ℝ :=
  modeRightPoissonCorrection (n : ℝ) S t * realAngularMode (2 * Real.pi) sine (n : ℤ)
    (θ : AddCircle (2 * Real.pi))

theorem hasDerivAt_rightCorrectionLiftedMode_radial (S : ℝ) (n : ℕ) (sine : Bool) (t θ : ℝ) :
    HasDerivAt (fun x : ℝ => rightCorrectionLiftedMode S n sine x θ)
      (modeRightPoissonCorrectionFirst (n : ℝ) S t * realAngularMode (2 * Real.pi) sine (n : ℤ)
        (θ : AddCircle (2 * Real.pi))) t :=
  (hasDerivAt_modeRightPoissonCorrection (n : ℝ) S t).mul_const _

theorem hasDerivAt_rightCorrectionLiftedMode_angular (S : ℝ) (n : ℕ) (sine : Bool) (t θ : ℝ) :
    HasDerivAt (fun y : ℝ => rightCorrectionLiftedMode S n sine t y)
      ((correctionAngularSign sine*(n : ℝ))*modeRightPoissonCorrection (n : ℝ) S t *
        realAngularMode (2 * Real.pi) (!sine) (n : ℤ) (θ : AddCircle (2 * Real.pi))) θ := by
  convert! (hasDerivAt_realAngularMode sine n θ).const_mul
    (modeRightPoissonCorrection (n : ℝ) S t) using 1
  cases sine <;> simp only [correctionAngularSign, Bool.false_eq_true, ite_false, ite_true] <;> ring


theorem hasDerivAt_rightCorrectionLiftedMode_mixed_angular (S : ℝ) (n : ℕ) (sine : Bool) (t θ : ℝ) :
    HasDerivAt (fun y : ℝ => deriv (fun x : ℝ => rightCorrectionLiftedMode S n sine x y) t)
      ((correctionAngularSign sine*(n : ℝ))*modeRightPoissonCorrectionFirst (n : ℝ) S t *
        realAngularMode (2 * Real.pi) (!sine) (n : ℤ) (θ : AddCircle (2 * Real.pi))) θ := by
  have he : (fun y : ℝ => deriv (fun x : ℝ => rightCorrectionLiftedMode S n sine x y) t) =
      (fun y : ℝ => modeRightPoissonCorrectionFirst (n : ℝ) S t *
        realAngularMode (2 * Real.pi) sine (n : ℤ) (y : AddCircle (2 * Real.pi))) := by
    funext y
    exact (hasDerivAt_rightCorrectionLiftedMode_radial S n sine t y).deriv
  rw [he]
  convert! (hasDerivAt_realAngularMode sine n θ).const_mul
    (modeRightPoissonCorrectionFirst (n : ℝ) S t) using 1
  cases sine <;> simp only [correctionAngularSign, Bool.false_eq_true, ite_false, ite_true] <;> ring

theorem hasDerivAt_rightCorrectionLiftedMode_second_angular (S : ℝ) (n : ℕ) (sine : Bool) (t θ : ℝ) :
    HasDerivAt (fun y : ℝ => deriv (fun x : ℝ => rightCorrectionLiftedMode S n sine t x) y)
      (-(n : ℝ)^2*modeRightPoissonCorrection (n : ℝ) S t *
        realAngularMode (2 * Real.pi) sine (n : ℤ) (θ : AddCircle (2 * Real.pi))) θ := by
  have he : (fun y : ℝ => deriv (fun x : ℝ => rightCorrectionLiftedMode S n sine t x) y) =
      (fun y : ℝ => (correctionAngularSign sine*(n : ℝ))*modeRightPoissonCorrection (n : ℝ) S t *
        realAngularMode (2 * Real.pi) (!sine) (n : ℤ) (y : AddCircle (2 * Real.pi))) := by
    funext y
    exact (hasDerivAt_rightCorrectionLiftedMode_angular S n sine t y).deriv
  rw [he]
  convert! (hasDerivAt_realAngularMode (!sine) n θ).const_mul
    ((correctionAngularSign sine*(n : ℝ))*modeRightPoissonCorrection (n : ℝ) S t) using 1
  cases sine <;> simp only [correctionAngularSign, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false, ite_true] <;> ring

end Steklov.Realization.Analytic.Neck
