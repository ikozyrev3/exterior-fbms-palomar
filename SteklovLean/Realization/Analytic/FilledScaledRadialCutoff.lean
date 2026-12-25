module

public import Mathlib.Topology.MetricSpace.Snowflaking
public import SteklovLean.Realization.Analytic.FilledRadialCutoff

@[expose] public section

/-! Actual adjustable-width radial cutoff jets. k>0 is the inverse width;
all Source bounds retain its explicit derivative powers. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Set

def filledScaledCutoffField (k s : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  k^n*filledRadialCutoffDerivative n (k*(t-s))

theorem filledScaledCutoffField_hasDerivAt (k s : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (filledScaledCutoffField k s n) (filledScaledCutoffField k s (n+1) t) t := by
  have h := ((filledRadialCutoffDerivative_hasDerivAt n (k*(t-s))).comp t
    (((hasDerivAt_id t).sub_const s).const_mul k)).const_mul (k^n)
  convert! h using 1 <;> simp only [filledScaledCutoffField,pow_succ] <;> ring

theorem abs_filledScaledCutoffField_le {k : ℝ} (hk : 0≤k) (s : ℝ) (n : ℕ) (t : ℝ) :
    |filledScaledCutoffField k s n t|≤k^n*filledRadialCutoffBound n := by
  rw [filledScaledCutoffField,abs_mul,abs_of_nonneg (pow_nonneg hk n)]
  exact mul_le_mul_of_nonneg_left (abs_filledRadialCutoffDerivative_le n _) (pow_nonneg hk n)


end Steklov.Realization.Analytic
