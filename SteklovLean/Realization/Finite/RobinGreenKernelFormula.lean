module

public import SteklovLean.Realization.Finite.RobinGreenKernel

@[expose] public section

/-! Exact agreement of the product construction with the pinned source's
higher-mode Green formula, including both exponential terms. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite

theorem greenHigherKernel_ordered_formula (c : ℝ) (n : ℕ) {t s : ℝ} (h : t ≤ s) :
    greenHigherKernel c n t s =
      -(Real.exp (-(n : ℝ) * (s - t)) * ((n : ℝ) - radialW t) * ((n : ℝ) + radialW s) +
        greenModeReflection c n * Real.exp (-(n : ℝ) * (t + s - 2 * Real.artanh c)) *
          ((n : ℝ) + radialW t) * ((n : ℝ) + radialW s)) /
      (2 * (n : ℝ) * ((n : ℝ) ^ 2 - 1)) := by
  rw [greenHigherKernel_left c n h]
  simp only [greenRobinSolution, greenDecayingMode_formula, jacobiExponentialMode]
  have he1 : Real.exp ((n : ℝ) * (t - Real.artanh c)) *
      Real.exp (-(n : ℝ) * (s - Real.artanh c)) = Real.exp (-(n : ℝ) * (s - t)) := by
    rw [← Real.exp_add]
    congr 1 <;> ring
  have he2 : Real.exp (-(n : ℝ) * (t - Real.artanh c)) *
      Real.exp (-(n : ℝ) * (s - Real.artanh c)) =
      Real.exp (-(n : ℝ) * (t + s - 2 * Real.artanh c)) := by
    rw [← Real.exp_add]
    congr 1 <;> ring
  apply congrArg (fun q : ℝ => -q / (2 * (n : ℝ) * ((n : ℝ) ^ 2 - 1)))
  calc
    _ = (Real.exp ((n : ℝ) * (t - Real.artanh c)) *
          Real.exp (-(n : ℝ) * (s - Real.artanh c))) *
          ((n : ℝ) - radialW t) * ((n : ℝ) + radialW s) +
        greenModeReflection c n * (Real.exp (-(n : ℝ) * (t - Real.artanh c)) *
          Real.exp (-(n : ℝ) * (s - Real.artanh c))) *
          ((n : ℝ) + radialW t) * ((n : ℝ) + radialW s) := by ring
    _ = _ := by rw [he1, he2]

theorem greenHigherKernel_sorted_formula (c : ℝ) (n : ℕ) (t s : ℝ) :
    greenHigherKernel c n t s =
      -(Real.exp (-(n : ℝ) * |t - s|) * ((n : ℝ) - radialW (min t s)) *
          ((n : ℝ) + radialW (max t s)) +
        greenModeReflection c n * Real.exp (-(n : ℝ) * (t + s - 2 * Real.artanh c)) *
          ((n : ℝ) + radialW (min t s)) * ((n : ℝ) + radialW (max t s))) /
      (2 * (n : ℝ) * ((n : ℝ) ^ 2 - 1)) := by
  have hg : greenHigherKernel c n t s = greenHigherKernel c n (min t s) (max t s) := by
    simp only [greenHigherKernel, min_eq_left ((min_le_max : min t s ≤ max t s)), max_eq_right ((min_le_max : min t s ≤ max t s))]
  rw [hg, greenHigherKernel_ordered_formula c n ((min_le_max : min t s ≤ max t s)),
    max_sub_min_eq_abs, min_add_max, abs_sub_comm s t]

/-- The LITERAL displayed formula for G_n, n≥2, in the pinned article.
No side ordering, coordinate restriction or hidden error term is used. -/
theorem greenHigherKernel_source_formula (c : ℝ) (n : ℕ) (t s : ℝ) :
    greenHigherKernel c n t s =
      -(Real.exp (-(n : ℝ) * |t - s|) * ((n : ℝ) - radialW (min t s)) *
          ((n : ℝ) + radialW (max t s)) +
        greenModeReflection c n * Real.exp (-(n : ℝ) * (t + s - 2 * Real.artanh c)) *
          ((n : ℝ) + radialW t) * ((n : ℝ) + radialW s)) /
      (2 * (n : ℝ) * ((n : ℝ) ^ 2 - 1)) := by
  rw [greenHigherKernel_sorted_formula]
  rcases le_total t s with h | h
  · simp only [min_eq_left h, max_eq_right h]
  · simp only [min_eq_right h, max_eq_left h]
    ring

end SteklovLean.Realization.Finite


