module

public import SteklovLean.Realization.Analytic.NeckDirichletErrorExponential
public import SteklovLean.Realization.Analytic.NeckTraceInverseConstants
public import SteklovLean.Realization.Analytic.NeckZeroUniqueness

@[expose] public section

/-! Actual asymptotics of the radial neck fields in the stacking matrix:
k=tanh S, k'=sech^2 S, kSharp=S*tanh S-1, kSharp'=k+S*k'. -/
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Filter

theorem zeroField_error_le_potential {S : ℝ} (hS : 0≤S) :
    0≤1-zeroField S ∧ 1-zeroField S≤neckPotential S := by
  have hz1 : zeroField S≤1 := (Real.tanh_lt_one S).le
  have hz0 : 0≤zeroField S := by
    rcases eq_or_lt_of_le hS with hs | hs
    · rw [← hs]; simp [zeroField]
    · exact (zeroField_pos hs).le
  constructor
  · linarith
  · unfold neckPotential
    nlinarith [mul_nonneg hz0 (sub_nonneg.mpr hz1)]

theorem tendsto_zeroField_atTop : Tendsto zeroField atTop (nhds 1) := by
  have he : Tendsto (fun S : ℝ => 1-zeroField S) atTop (nhds 0) := by
    apply squeeze_zero' _ _ (by
      simpa only [mul_zero] using neckErrorDecay_tendsto_zero.const_mul 4)
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with S hS
      exact (zeroField_error_le_potential hS).1
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with S hS
      have hp := (zeroField_error_le_potential hS).2.trans (neckPotential_le_four_exp S)
      have he := Real.exp_pos (-2*S)
      nlinarith
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub he
  convert h using 1 <;> simp [sub_sub_cancel]


end Steklov.Realization.Analytic.Neck
