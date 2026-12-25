module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

/-! Genuine flat homogeneous interpolation of arbitrary data at both finite endpoints. -/
noncomputable section
namespace Steklov.Realization.Analytic.Neck

def flatBoundaryCorrection (k S a b s : ℝ) : ℝ :=
  (a * Real.sinh (k*(S-s)) + b * Real.sinh (k*(S+s))) / Real.sinh (2*k*S)

def flatBoundaryCorrectionFirst (k S a b s : ℝ) : ℝ :=
  (-a*k*Real.cosh (k*(S-s)) + b*k*Real.cosh (k*(S+s))) / Real.sinh (2*k*S)

theorem hasDerivAt_flatBoundaryCorrection (k S a b s : ℝ) :
    HasDerivAt (flatBoundaryCorrection k S a b) (flatBoundaryCorrectionFirst k S a b s) s := by
  have h0 := (Real.hasDerivAt_sinh (k*(S-s))).comp s
    (((hasDerivAt_const s S).sub (hasDerivAt_id s)).const_mul k)
  have h1 := (Real.hasDerivAt_sinh (k*(S+s))).comp s
    (((hasDerivAt_const s S).add (hasDerivAt_id s)).const_mul k)
  apply (((h0.const_mul a).add (h1.const_mul b)).div_const _).congr_deriv
  dsimp [flatBoundaryCorrectionFirst]
  ring

theorem hasDerivAt_flatBoundaryCorrectionFirst (k S a b s : ℝ) :
    HasDerivAt (flatBoundaryCorrectionFirst k S a b) (k^2*flatBoundaryCorrection k S a b s) s := by
  have h0 := (Real.hasDerivAt_cosh (k*(S-s))).comp s
    (((hasDerivAt_const s S).sub (hasDerivAt_id s)).const_mul k)
  have h1 := (Real.hasDerivAt_cosh (k*(S+s))).comp s
    (((hasDerivAt_const s S).add (hasDerivAt_id s)).const_mul k)
  apply (((h0.const_mul (-a*k)).add (h1.const_mul (b*k))).div_const _).congr_deriv
  dsimp [flatBoundaryCorrection]
  ring

theorem contDiff_flatBoundaryCorrection (k S a b : ℝ) :
    ContDiff ℝ 2 (flatBoundaryCorrection k S a b) := by
  unfold flatBoundaryCorrection
  fun_prop

theorem flatBoundaryCorrection_equation (k S a b s : ℝ) :
    deriv (deriv (flatBoundaryCorrection k S a b)) s - k^2*flatBoundaryCorrection k S a b s = 0 := by
  have he : deriv (flatBoundaryCorrection k S a b) = flatBoundaryCorrectionFirst k S a b :=
    funext fun t => (hasDerivAt_flatBoundaryCorrection k S a b t).deriv
  rw [he,(hasDerivAt_flatBoundaryCorrectionFirst k S a b s).deriv,sub_self]

theorem flatBoundaryCorrection_left {k S : ℝ} (hk : 0 < k) (hS : 0 < S) (a b : ℝ) :
    flatBoundaryCorrection k S a b (-S) = a := by
  have hd : Real.sinh (2*k*S) ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr (by positivity))
  unfold flatBoundaryCorrection
  rw [show k*(S-(-S)) = 2*k*S by ring,show k*(S+(-S)) = 0 by ring]
  simp [hd]

theorem flatBoundaryCorrection_right {k S : ℝ} (hk : 0 < k) (hS : 0 < S) (a b : ℝ) :
    flatBoundaryCorrection k S a b S = b := by
  have hd : Real.sinh (2*k*S) ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr (by positivity))
  unfold flatBoundaryCorrection
  rw [show k*(S-S) = 0 by ring,show k*(S+S) = 2*k*S by ring]
  simp [hd]

end Steklov.Realization.Analytic.Neck
