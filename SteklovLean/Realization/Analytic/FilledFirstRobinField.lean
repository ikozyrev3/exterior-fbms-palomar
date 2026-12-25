module

public import SteklovLean.Realization.Analytic.NeckFirstODE

@[expose] public section

/-! The nondegenerate first-mode Robin fundamental field. Constructed from
the actual sech and sinh+t*sech basis, normalized to value one at a. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Neck

def filledFirstDenominator (c a : ℝ) : ℝ := c*firstField a-firstDerivative a

def filledFirstRobin (c a t : ℝ) : ℝ :=
  ((firstGrowingDerivative a-c*firstGrowing a)*firstField t+
    filledFirstDenominator c a*firstGrowing t)/2

def filledFirstRobinDerivative (c a t : ℝ) : ℝ :=
  ((firstGrowingDerivative a-c*firstGrowing a)*firstDerivative t+
    filledFirstDenominator c a*firstGrowingDerivative t)/2

theorem hasDerivAt_filledFirstRobin (c a t : ℝ) :
    HasDerivAt (filledFirstRobin c a) (filledFirstRobinDerivative c a t) t :=
  (((hasDerivAt_firstField t).const_mul _).add ((hasDerivAt_firstGrowing t).const_mul _)).div_const 2

theorem hasDerivAt_filledFirstRobinDerivative (c a t : ℝ) :
    HasDerivAt (filledFirstRobinDerivative c a)
      ((1-2*neckPotential t)*filledFirstRobin c a t) t := by
  apply ((((hasDerivAt_firstDerivative t).const_mul _).add
    ((hasDerivAt_firstGrowingDerivative t).const_mul _)).div_const 2).congr_deriv
  unfold filledFirstRobin
  ring

theorem filledFirstRobin_boundary_value (c a : ℝ) : filledFirstRobin c a a=1 := by
  unfold filledFirstRobin filledFirstDenominator
  nlinarith only [first_wronskian a]

theorem filledFirstRobin_boundary_derivative (c a : ℝ) : filledFirstRobinDerivative c a a=c := by
  unfold filledFirstRobinDerivative filledFirstDenominator
  have h := congrArg (fun z : ℝ => c*z) (first_wronskian a)
  nlinarith only [h]

theorem filledFirstRobin_wronskian (c a t : ℝ) :
    filledFirstRobinDerivative c a t*firstField t-filledFirstRobin c a t*firstDerivative t=
      filledFirstDenominator c a := by
  unfold filledFirstRobinDerivative filledFirstRobin
  have h := congrArg (fun z : ℝ => filledFirstDenominator c a*z) (first_wronskian t)
  nlinarith only [h]

theorem filledFirstDenominator_eq {c a : ℝ} (hw : zeroField a=c) :
    filledFirstDenominator c a=2*c*firstField a := by
  unfold filledFirstDenominator firstDerivative
  rw [hw]
  ring

theorem filledFirstDenominator_pos {c a : ℝ} (hc : 0<c) (hw : zeroField a=c) :
    0<filledFirstDenominator c a := by
  rw [filledFirstDenominator_eq hw]
  positivity [firstField_pos a]

theorem cosh_sub_zeroField_mul_sinh (a : ℝ) :
    Real.cosh a-zeroField a*Real.sinh a=firstField a := by
  unfold zeroField firstField
  rw [Real.tanh_eq_sinh_div_cosh]
  have hc := (Real.cosh_pos a).ne'
  field_simp
  nlinarith only [Real.cosh_sq_sub_sinh_sq a]

theorem filledFirstRobin_eq_article {c a : ℝ} (hw : zeroField a=c) (t : ℝ) :
    filledFirstRobin c a t=
      firstField a*((1+c*(t-a))*firstField t+c*Real.sinh t) := by
  have he := cosh_sub_zeroField_mul_sinh a
  rw [hw] at he
  rw [filledFirstRobin,filledFirstDenominator_eq hw]
  unfold firstGrowingDerivative firstGrowing firstDerivative
  rw [hw]
  nlinarith only [congrArg (fun z : ℝ => z*firstField t) he]

end Steklov.Realization.Analytic
