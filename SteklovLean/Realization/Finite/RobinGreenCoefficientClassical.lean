module

public import SteklovLean.Realization.Finite.RobinGreenGlobalWeak
public import SteklovLean.Realization.Finite.RobinGreenKernelEquation

@[expose] public section

/-! Classical properties of the single actual source coefficient family,
including both exceptional frequencies. Interior poles are explicit. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
namespace SteklovLean.Realization.Finite


theorem robinGreenCoefficient_boundary_trace {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (n : ℕ) {s : ℝ} (hs : Real.artanh c < s) :
    derivWithin (fun t => robinGreenCoefficient c n t s) (Ici (Real.artanh c)) (Real.artanh c) -
      c * robinGreenCoefficient c n (Real.artanh c) s = 0 := by
  cases n with
  | zero =>
    simpa only [robinGreenCoefficient_zero] using greenZeroKernel_boundary_trace hc hc1 hs
  | succ n => cases n with
    | zero =>
      simpa only [Nat.zero_add, robinGreenCoefficient_one] using greenFirstKernel_boundary_trace hc hc1 hs
    | succ n =>
      simpa only [Nat.add_assoc, Nat.reduceAdd, robinGreenCoefficient_add_two] using
        greenHigherKernel_boundary_trace hc hc1 (by omega : 2 ≤ n + 2) hs

theorem robinGreenCoefficient_derivative_jump {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hd : criticality c ≠ 0) (n : ℕ) (s : ℝ) :
    derivWithin (fun t => robinGreenCoefficient c n t s) (Ici s) s -
      derivWithin (fun t => robinGreenCoefficient c n t s) (Iic s) s = 1 := by
  cases n with
  | zero =>
    simpa only [robinGreenCoefficient_zero] using greenZeroKernel_derivative_jump hd s
  | succ n => cases n with
    | zero =>
      simpa only [Nat.zero_add, robinGreenCoefficient_one] using greenFirstKernel_derivative_jump hc hc1 s
    | succ n =>
      simpa only [Nat.add_assoc, Nat.reduceAdd, robinGreenCoefficient_add_two] using
        greenHigherKernel_derivative_jump c (by omega : 2 ≤ n + 2) s

theorem robinGreenCoefficient_positive_tendsto_zero (c : ℝ) {n : ℕ} (hn : 1 ≤ n) (s : ℝ) :
    Tendsto (fun t => robinGreenCoefficient c n t s) atTop (𝓝 0) := by
  cases n with
  | zero => omega
  | succ n => cases n with
    | zero =>
      simpa only [Nat.zero_add, robinGreenCoefficient_one] using greenFirstKernel_tendsto_zero c s
    | succ n =>
      simpa only [Nat.add_assoc, Nat.reduceAdd, robinGreenCoefficient_add_two] using
        greenHigherKernel_tendsto_zero c (by omega : 2 ≤ n + 2) s

/-- Actual tail boundedness is derived for every frequency, with no
boundedness assumption on the displayed kernel. -/
theorem robinGreenCoefficient_boundedAtTop (c : ℝ) (n : ℕ) (s : ℝ) :
    IsBoundedUnder (· ≤ ·) atTop (fun t => |robinGreenCoefficient c n t s|) := by
  cases n with
  | zero =>
    simpa only [robinGreenCoefficient_zero] using greenZeroKernel_boundedAtTop c s
  | succ n =>
    exact (robinGreenCoefficient_positive_tendsto_zero c (by omega : 1 ≤ n + 1) s).abs.isBoundedUnder_le

end SteklovLean.Realization.Finite


