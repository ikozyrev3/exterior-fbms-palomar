module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import SteklovLean.Realization.Finite.PolePairingContinuity
public import SteklovLean.Realization.Finite.RobinGreenClassicalBranches

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Interval
end SteklovLean.Interval

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory
open scoped Topology ContDiff Interval
namespace SteklovLean.Realization.Finite


/-- The actual smooth left branch has the source homogeneous Robin
condition, derived from its actual local equality to the Green coefficient. -/
theorem robinGreenLeftBranch_robin {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (n : ℕ) {s : ℝ} (hs : Real.artanh c < s) :
    radialRobin c (robinGreenLeftBranch c n s) = 0 := by
  have he : (fun t => robinGreenCoefficient c n t s) =ᶠ[𝓝 (Real.artanh c)] robinGreenLeftBranch c n s := by
    filter_upwards [Iio_mem_nhds hs] with t ht
    exact robinGreenLeftBranch_agrees c n ht.le
  have hd := (((robinGreenLeftBranch_contDiff c n s).differentiable (by simp))
    (Real.artanh c)).hasDerivAt.congr_of_eventuallyEq he
  have hr := robinGreenCoefficient_boundary_trace hc hc1 n hs
  rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici _), he.eq_of_nhds] at hr
  exact hr


/-- An actual Jacobi solution has a controlled actual second derivative
where its actual values are bounded. -/
theorem fourierJacobi_second_deriv_bound (a : ℝ) {f : ℝ → ℝ} {t B : ℝ}
    (hode : fourierJacobi a f t = 0) (hf : |f t| ≤ B) :
    |deriv (deriv f) t| ≤ (a ^ 2 + 2) * B := by
  have hp := cylinderJacobi_potential_bound t
  have he : deriv (deriv f) t = a ^ 2 * f t - (2 / Real.cosh t ^ 2) * f t := by
    dsimp only [fourierJacobi, radialJacobi] at hode
    linarith
  rw [he]
  calc
    _ ≤ |a ^ 2 * f t| + |(2 / Real.cosh t ^ 2) * f t| := abs_sub _ _
    _ ≤ a ^ 2 * B + 2 * B := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg a)]
      exact add_le_add (mul_le_mul_of_nonneg_left hf (sq_nonneg a))
        (mul_le_mul hp hf (abs_nonneg _) (by norm_num))
    _ = _ := by ring


end SteklovLean.Realization.Finite


