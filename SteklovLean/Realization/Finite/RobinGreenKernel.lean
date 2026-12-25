module

public import SteklovLean.Realization.Finite.RobinGreenReflection

@[expose] public section

/-! The actual higher Fourier Green kernel, continuous across the pole with
unit right-minus-left derivative jump. Distributional identification and
uniform high-frequency remainder are separate obligations. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
namespace SteklovLean.Realization.Finite

def greenHigherKernel (c : ℝ) (n : ℕ) (t s : ℝ) : ℝ :=
  -(greenRobinSolution c n (min t s) * greenDecayingMode c n (max t s)) /
    (2 * (n : ℝ) * ((n : ℝ) ^ 2 - 1))

theorem greenHigherKernel_symm (c : ℝ) (n : ℕ) (t s : ℝ) :
    greenHigherKernel c n t s = greenHigherKernel c n s t := by
  simp only [greenHigherKernel, min_comm t s, max_comm t s]

theorem greenHigherKernel_left (c : ℝ) (n : ℕ) {t s : ℝ} (h : t ≤ s) :
    greenHigherKernel c n t s = -(greenRobinSolution c n t * greenDecayingMode c n s) /
      (2 * (n : ℝ) * ((n : ℝ) ^ 2 - 1)) := by
  simp only [greenHigherKernel, min_eq_left h, max_eq_right h]

theorem greenHigherKernel_right (c : ℝ) (n : ℕ) {t s : ℝ} (h : s ≤ t) :
    greenHigherKernel c n t s = -(greenRobinSolution c n s * greenDecayingMode c n t) /
      (2 * (n : ℝ) * ((n : ℝ) ^ 2 - 1)) := by
  simp only [greenHigherKernel, min_eq_right h, max_eq_left h]

/-- Joint continuity includes every point on the diagonal. -/
theorem greenHigherKernel_continuous (c : ℝ) (n : ℕ) :
    Continuous (fun p : ℝ × ℝ => greenHigherKernel c n p.1 p.2) := by
  have hu : Continuous (greenRobinSolution c n) := continuous_iff_continuousAt.mpr
    (fun t => (greenRobinSolution_derivative c n t).continuousAt)
  have hv : Continuous (greenDecayingMode c n) := continuous_iff_continuousAt.mpr
    (fun t => (greenDecayingMode_derivative c n t).continuousAt)
  exact (((hu.comp (continuous_fst.min continuous_snd)).mul
    (hv.comp (continuous_fst.max continuous_snd))).neg).div_const _

theorem greenHigherKernel_hasDeriv_left (c : ℝ) (n : ℕ) (s : ℝ) :
    HasDerivWithinAt (fun t => greenHigherKernel c n t s)
      (-(deriv (greenRobinSolution c n) s * greenDecayingMode c n s) /
        (2 * (n : ℝ) * ((n : ℝ) ^ 2 - 1))) (Iic s) s := by
  have h := (((greenRobinSolution_derivative c n s).mul_const
    (greenDecayingMode c n s)).neg.div_const
      (2 * (n : ℝ) * ((n : ℝ) ^ 2 - 1))).hasDerivWithinAt (s := Iic s)
  rw [(greenRobinSolution_derivative c n s).deriv]
  apply h.congr
  · intro t ht; exact greenHigherKernel_left c n ht
  · exact greenHigherKernel_left c n le_rfl

theorem greenHigherKernel_hasDeriv_right (c : ℝ) (n : ℕ) (s : ℝ) :
    HasDerivWithinAt (fun t => greenHigherKernel c n t s)
      (-(greenRobinSolution c n s * deriv (greenDecayingMode c n) s) /
        (2 * (n : ℝ) * ((n : ℝ) ^ 2 - 1))) (Ici s) s := by
  have h := (((greenDecayingMode_derivative c n s).const_mul
    (greenRobinSolution c n s)).neg.div_const
      (2 * (n : ℝ) * ((n : ℝ) ^ 2 - 1))).hasDerivWithinAt (s := Ici s)
  rw [(greenDecayingMode_derivative c n s).deriv]
  apply h.congr
  · intro t ht; exact greenHigherKernel_right c n ht
  · exact greenHigherKernel_right c n le_rfl

/-- The actual one-sided derivatives have the unit jump required by δ_s. -/
theorem greenHigherKernel_derivative_jump (c : ℝ) {n : ℕ} (hn : 2 ≤ n) (s : ℝ) :
    derivWithin (fun t => greenHigherKernel c n t s) (Ici s) s -
      derivWithin (fun t => greenHigherKernel c n t s) (Iic s) s = 1 := by
  rw [(greenHigherKernel_hasDeriv_right c n s).derivWithin (uniqueDiffWithinAt_Ici s),
    (greenHigherKernel_hasDeriv_left c n s).derivWithin (uniqueDiffWithinAt_Iic s)]
  have hw := greenRobinSolution_wronskian c n s
  have hd := greenModeWronskian_ne_zero hn
  rw [← sub_div]
  apply (div_eq_one_iff_eq hd).mpr
  nlinarith [hw]

/-- Decay on the actual end for every fixed pole and positive higher mode. -/
theorem greenHigherKernel_tendsto_zero (c : ℝ) {n : ℕ} (hn : 2 ≤ n) (s : ℝ) :
    Tendsto (fun t => greenHigherKernel c n t s) atTop (𝓝 0) := by
  have he : (fun t => greenHigherKernel c n t s) =ᶠ[atTop]
      (fun t => -(greenRobinSolution c n s * greenDecayingMode c n t) /
        (2 * (n : ℝ) * ((n : ℝ) ^ 2 - 1))) := by
    filter_upwards [eventually_ge_atTop s] with t ht
    exact greenHigherKernel_right c n ht
  apply Tendsto.congr' he.symm
  simpa only [mul_zero, neg_zero, zero_div] using
    (((greenDecayingMode_tendsto_zero c (by omega : 1 ≤ n)).const_mul
      (greenRobinSolution c n s)).neg.div_const (2 * (n : ℝ) * ((n : ℝ) ^ 2 - 1)))

end SteklovLean.Realization.Finite


