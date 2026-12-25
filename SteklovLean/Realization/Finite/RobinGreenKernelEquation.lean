module

public import SteklovLean.Realization.Finite.RobinGreenKernel

@[expose] public section

/-! Actual off-pole ODE and Robin trace of the constructed higher kernel. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
namespace SteklovLean.Realization.Finite

theorem greenHigherKernel_left_germ (c : ℝ) (n : ℕ) {t s : ℝ} (h : t < s) :
    (fun x => greenHigherKernel c n x s) =ᶠ[𝓝 t]
      (fun x => (-(greenDecayingMode c n s) /
        (2 * (n : ℝ) * ((n : ℝ) ^ 2 - 1))) * greenRobinSolution c n x) := by
  filter_upwards [Iio_mem_nhds h] with x hx
  rw [greenHigherKernel_left c n hx.le]
  ring


/-- Ordinary derivative of the extended formula agrees with its actual
one-sided boundary trace for a strictly interior pole. -/
theorem greenHigherKernel_robin {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : Real.artanh c < s) :
    radialRobin c (fun t => greenHigherKernel c n t s) = 0 := by
  have he := greenHigherKernel_left_germ c n hs
  have hR := greenRobinSolution_robin hc hc1 (by omega : 1 ≤ n)
  dsimp only [radialRobin] at hR ⊢
  rw [he.deriv_eq, he.eq_of_nhds, deriv_const_mul_field]
  calc
    _ = (-(greenDecayingMode c n s) / (2 * (n : ℝ) * ((n : ℝ) ^ 2 - 1))) *
      (deriv (greenRobinSolution c n) (Real.artanh c) -
        c * greenRobinSolution c n (Real.artanh c)) := by ring
    _ = 0 := by rw [hR, mul_zero]

theorem greenHigherKernel_boundary_trace {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : Real.artanh c < s) :
    derivWithin (fun t => greenHigherKernel c n t s) (Ici (Real.artanh c)) (Real.artanh c) -
      c * greenHigherKernel c n (Real.artanh c) s = 0 := by
  have he := greenHigherKernel_left_germ c n hs
  have hd := ((greenRobinSolution_derivative c n (Real.artanh c)).const_mul
    (-(greenDecayingMode c n s) / (2 * (n : ℝ) * ((n : ℝ) ^ 2 - 1)))).congr_of_eventuallyEq he
  have hwithin := hd.differentiableAt.hasDerivAt.hasDerivWithinAt
    (s := Ici (Real.artanh c))
  rw [hwithin.derivWithin (uniqueDiffWithinAt_Ici _)]
  exact greenHigherKernel_robin hc hc1 hn hs


end SteklovLean.Realization.Finite


