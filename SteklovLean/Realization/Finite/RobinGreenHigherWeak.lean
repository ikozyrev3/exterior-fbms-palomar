module

public import SteklovLean.Realization.Finite.FourierJacobiWeakIdentity
public import SteklovLean.Realization.Finite.RobinGreenKernel
public import SteklovLean.Realization.Finite.RobinGreenSmoothModes

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Interval
end SteklovLean.Interval

@[expose] public section

/-! Actual finite-interval weak evaluation identity for the higher Green
kernel. Integrals here are Bochner/Lebesgue interval integrals, not formal
boundary bookkeeping or an assumed distributional conclusion. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology MeasureTheory
open scoped Interval ContDiff
namespace SteklovLean.Realization.Finite

theorem greenHigherKernel_weak_interval (c : ℝ) {n : ℕ} (hn : 2 ≤ n)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {l s r : ℝ} (hl : l ≤ s) (hr : s ≤ r)
    (hφl : φ l = 0) (hφr : φ r = 0) (hdφl : deriv φ l = 0) (hdφr : deriv φ r = 0) :
    (∫ t in l..r, greenHigherKernel c n t s * fourierJacobi (n : ℝ) φ t) = φ s := by
  let D : ℝ := 2 * (n : ℝ) * ((n : ℝ) ^ 2 - 1)
  let L : ℝ → ℝ := fun t => (-greenDecayingMode c n s / D) * greenRobinSolution c n t
  let R : ℝ → ℝ := fun t => (-greenRobinSolution c n s / D) * greenDecayingMode c n t
  have hL : ContDiff ℝ ∞ L := contDiff_const.mul (greenRobinSolution_contDiff c n)
  have hR : ContDiff ℝ ∞ R := contDiff_const.mul (greenDecayingMode_contDiff c n)
  have hLODE (t : ℝ) : fourierJacobi (n : ℝ) L t = 0 := by
    rw [show L = fun x => (-greenDecayingMode c n s / D) * greenRobinSolution c n x from rfl,
      fourierJacobi_const_mul, greenRobinSolution_equation, mul_zero]
  have hRODE (t : ℝ) : fourierJacobi (n : ℝ) R t = 0 := by
    rw [show R = fun x => (-greenRobinSolution c n s / D) * greenDecayingMode c n x from rfl,
      fourierJacobi_const_mul, greenDecayingMode_equation, mul_zero]
  have hK : Continuous (fun t => greenHigherKernel c n t s) :=
    (greenHigherKernel_continuous c n).comp (continuous_id.prodMk continuous_const)
  apply fourierJacobi_patched_weak_integral (n : ℝ) hK hL hR hφ hLODE hRODE hl hr
    _ _ (greenHigherKernel_derivative_jump c hn s) hφl hφr hdφl hdφr
  · intro t ht
    rw [greenHigherKernel_left c n ht]
    dsimp only [L, D]
    ring
  · intro t ht
    rw [greenHigherKernel_right c n ht]
    dsimp only [R, D]
    ring

end SteklovLean.Realization.Finite


