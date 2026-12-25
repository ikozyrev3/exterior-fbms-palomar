module

public import Mathlib.Analysis.Distribution.TestFunction
public import SteklovLean.Realization.Finite.RobinGreenGlobalWeak
public import SteklovLean.Realization.Finite.RobinGreenUniformEstimate

@[expose] public section

/-! Source-facing assembly of Lemma lem:green, lines 439–454.
The homogeneous Robin condition uses an INTERIOR pole, as qualified by
E-green-boundary-pole. Exact formulas and the uniform estimate retain the
entire closed physical domain, including a boundary pole. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology MeasureTheory Function
open scoped ContDiff
namespace SteklovLean.Realization.Finite


/-- Complete higher-frequency uniform remainder, with numerical constant
35 independent of c,n,t,s and threshold n≥2, on the ENTIRE closed domain. -/
theorem robinGreenCoefficient_uniform_remainder {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {n : ℕ} (hn : 2 ≤ n) (t s : ℝ) :
    |robinGreenCoefficient c n t s +
      (Real.exp (-(n : ℝ) * |t - s|) +
        Real.exp (-(n : ℝ) * (t + s - 2 * Real.artanh c))) / (2 * (n : ℝ))| ≤
      35 * (Real.exp (-(n : ℝ) * |t - s|) +
        Real.exp (-(n : ℝ) * (t + s - 2 * Real.artanh c))) / (n : ℝ) ^ 2 := by
  have he : robinGreenCoefficient c n t s = greenHigherKernel c n t s := by
    cases n with
    | zero => omega
    | succ n => cases n with
      | zero => omega
      | succ n => rfl
  rw [he]
  exact greenHigherKernel_uniform_remainder hc hc1 hn t s


end SteklovLean.Realization.Finite


