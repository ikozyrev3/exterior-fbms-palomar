module

public import SteklovLean.Realization.Finite.LogarithmicFourierSeries

@[expose] public section

/-! Local logarithmic comparison in the ACTUAL flat cylinder coordinates.
The regular correction is constructed from the divided difference of exp;
it is not an assumed continuous remainder or a model singularity. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology Function
namespace SteklovLean.Realization.Finite

def exponentialLogCorrection (z : ℂ) : ℝ := Real.log ‖dslope Complex.exp 0 z‖

theorem exponentialLogCorrection_zero : exponentialLogCorrection 0 = 0 := by
  simp [exponentialLogCorrection, dslope_same, Complex.deriv_exp]

theorem exponentialLogCorrection_continuousAt_zero : ContinuousAt exponentialLogCorrection 0 := by
  have hc : ContinuousAt (dslope Complex.exp 0) 0 :=
    continuousAt_dslope_same.mpr (Complex.hasDerivAt_exp 0).differentiableAt
  have hn : ‖dslope Complex.exp 0 0‖ ≠ 0 := by simp [dslope_same, Complex.deriv_exp]
  have hlog : ContinuousAt Real.log ‖dslope Complex.exp 0 0‖ := Real.continuousAt_log hn
  exact hlog.comp (f := fun z : ℂ => ‖dslope Complex.exp 0 z‖) hc.norm

/-- Actual logarithm factorization, using the ACTUAL divided difference
identity z*dslope(exp,0,z)=exp(z)-1 and nonzero factors. -/
theorem exponentialLogCorrection_eq_log_difference {z : ℂ} (hz : z ≠ 0)
    (hd : dslope Complex.exp 0 z ≠ 0) :
    Real.log ‖1 - Complex.exp z‖ - Real.log ‖z‖ = exponentialLogCorrection z := by
  have hf : z * dslope Complex.exp 0 z = Complex.exp z - 1 := by
    simpa only [sub_zero, smul_eq_mul, Complex.exp_zero] using sub_smul_dslope Complex.exp 0 z
  have hn : ‖1 - Complex.exp z‖ = ‖z‖ * ‖dslope Complex.exp 0 z‖ := by
    calc
      _ = ‖Complex.exp z - 1‖ := norm_sub_rev _ _
      _ = ‖z * dslope Complex.exp 0 z‖ := congrArg norm hf.symm
      _ = _ := norm_mul _ _
  rw [hn, Real.log_mul (norm_ne_zero_iff.mpr hz) (norm_ne_zero_iff.mpr hd)]
  dsimp only [exponentialLogCorrection]
  ring

/-- The radial absolute value is essential: this is the SAME exponent
-|h|+iφ appearing in the source Fourier sum, on both sides of the pole. -/
def localLogDisplacement (x : ℝ × ℝ) : ℂ := -((|x.1| : ℝ) : ℂ) + (x.2 : ℂ) * Complex.I

theorem localLogDisplacement_norm (x : ℝ × ℝ) :
    ‖localLogDisplacement x‖ = Real.sqrt (x.1 ^ 2 + x.2 ^ 2) := by
  have hre : (localLogDisplacement x).re = -|x.1| := by simp [localLogDisplacement]
  have him : (localLogDisplacement x).im = x.2 := by simp [localLogDisplacement]
  rw [Complex.norm_def, Complex.normSq_apply, hre, him]
  congr 1
  nlinarith [sq_abs x.1]

theorem localLogDisplacement_ne_zero {x : ℝ × ℝ} (hx : x ≠ (0, 0)) :
    localLogDisplacement x ≠ 0 := by
  intro he
  apply hx
  apply Prod.ext
  · have hr := congrArg Complex.re he
    simpa [localLogDisplacement] using hr
  · have hi := congrArg Complex.im he
    simpa [localLogDisplacement] using hi

def logarithmicPoleCorrection (x : ℝ × ℝ) : ℝ := exponentialLogCorrection (localLogDisplacement x)

theorem logarithmicPoleCorrection_zero : logarithmicPoleCorrection (0, 0) = 0 := by
  simpa [logarithmicPoleCorrection, localLogDisplacement] using exponentialLogCorrection_zero


/-- The source leading logarithm minus log of the ACTUAL flat coordinate
radius extends continuously to the pole, with correction value ZERO.
The neighborhood includes h=0,φ≠0; no damping/one-sided restriction remains. -/
theorem dampedLogKernel_local_regular_part :
    ∀ᶠ x : ℝ × ℝ in 𝓝 (0, 0), x ≠ (0, 0) →
      dampedLogKernel |x.1| x.2 - Real.log (Real.sqrt (x.1 ^ 2 + x.2 ^ 2)) =
        logarithmicPoleCorrection x := by
  have hz : Continuous localLogDisplacement := by unfold localLogDisplacement; fun_prop
  have hc : ContinuousAt (dslope Complex.exp 0) (localLogDisplacement (0, 0)) := by
    have hzero : localLogDisplacement (0, 0) = 0 := by simp [localLogDisplacement]
    rw [hzero]
    exact continuousAt_dslope_same.mpr (Complex.hasDerivAt_exp 0).differentiableAt
  have hcomp := hc.comp (f := localLogDisplacement) hz.continuousAt
  have hn : dslope Complex.exp 0 (localLogDisplacement (0, 0)) ≠ 0 := by
    simp [localLogDisplacement, dslope_same, Complex.deriv_exp]
  filter_upwards [hcomp.eventually_ne hn] with x hdx hx
  have he : Complex.exp (localLogDisplacement x) =
      (Real.exp (-|x.1|) : ℂ) * Complex.exp ((x.2 : ℂ) * Complex.I) := by
    simp only [localLogDisplacement, Complex.exp_add, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
  have h := exponentialLogCorrection_eq_log_difference (localLogDisplacement_ne_zero hx) hdx
  rw [he, localLogDisplacement_norm] at h
  exact h

theorem localLogDisplacement_exp (x : ℝ × ℝ) :
    Complex.exp (localLogDisplacement x) =
      (Real.exp (-|x.1|) : ℂ) * Complex.exp ((x.2 : ℂ) * Complex.I) := by
  simp only [localLogDisplacement, Complex.exp_add, ← Complex.ofReal_neg, ← Complex.ofReal_exp]


end SteklovLean.Realization.Finite


