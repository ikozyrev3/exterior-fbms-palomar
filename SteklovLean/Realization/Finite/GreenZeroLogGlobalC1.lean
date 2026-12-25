module

public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Complex.AbelLimit
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import SteklovLean.Realization.Finite.LogarithmicPoleSmoothCorrection

@[expose] public section

/-! Uniform full-gradient control of the actual zero/logarithmic Green
regular part throughout the physical half-cylinder. -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace SteklovLean.Realization.Finite

/-- The exact cancellation of the original radial modulus holds on an open
angular strip containing the physical fundamental interval. -/
theorem logarithmicPoleCorrection_add_half_abs_eq_smooth_two_pi
    (x : ℝ × ℝ) (hθ : |x.2| < 2 * Real.pi) :
    logarithmicPoleCorrection x + |x.1| / 2 = smoothLogarithmicPoleCorrection x := by
  have hsinch : poleSinch (localLogDisplacement x / 2) ≠ 0 :=
    poleSinch_ne_zero_of_im_lt_two_pi (localLogDisplacement x) (by
      simpa [localLogDisplacement] using hθ)
  unfold logarithmicPoleCorrection
  rw [exponentialLogCorrection_eq_centered hsinch,
    poleCenteredLogCorrection_local_displacement]
  have hr : (localLogDisplacement x).re = -|x.1| := by
    simp [localLogDisplacement]
  rw [hr]
  unfold smoothLogarithmicPoleCorrection
  ring


end SteklovLean.Realization.Finite
