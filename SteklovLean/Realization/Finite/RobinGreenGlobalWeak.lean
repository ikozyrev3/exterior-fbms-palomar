module

public import SteklovLean.Realization.Finite.FourierJacobiCompactTests
public import SteklovLean.Realization.Finite.RobinGreenHigherWeak
public import SteklovLean.Realization.Finite.RobinGreenLowWeak

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Interval
end SteklovLean.Interval

@[expose] public section

/-! Actual global weak delta identities for all explicit Green coefficients,
quantified over ALL smooth compactly supported real test functions. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology MeasureTheory
open scoped Interval ContDiff
namespace SteklovLean.Realization.Finite

theorem greenHigherKernel_weak_global (c : ℝ) {n : ℕ} (hn : 2 ≤ n) (s : ℝ)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ t : ℝ, greenHigherKernel c n t s * fourierJacobi (n : ℝ) φ t) = φ s := by
  apply fourierJacobi_global_weak_of_interval (n : ℝ) (fun t => greenHigherKernel c n t s) s _ hφ hc
  intro φ hφ l r hl hr hφl hφr hdφl hdφr
  exact greenHigherKernel_weak_interval c hn hφ hl hr hφl hφr hdφl hdφr

theorem greenZeroKernel_weak_global {c : ℝ} (hd : criticality c ≠ 0) (s : ℝ)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ t : ℝ, greenZeroKernel c t s * fourierJacobi 0 φ t) = φ s := by
  apply fourierJacobi_global_weak_of_interval 0 (fun t => greenZeroKernel c t s) s _ hφ hc
  intro φ hφ l r hl hr hφl hφr hdφl hdφr
  exact greenZeroKernel_weak_interval hd hφ hl hr hφl hφr hdφl hdφr

theorem greenFirstKernel_weak_global {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (s : ℝ)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcompact : HasCompactSupport φ) :
    (∫ t : ℝ, greenFirstKernel c t s * fourierJacobi 1 φ t) = φ s := by
  apply fourierJacobi_global_weak_of_interval 1 (fun t => greenFirstKernel c t s) s _ hφ hcompact
  intro φ hφ l r hl hr hφl hφr hdφl hdφr
  exact greenFirstKernel_weak_interval hc hc1 hφ hl hr hφl hφr hdφl hdφr

/-- The actual entire coefficient family, with the two exceptional modes
kept distinct from the higher-frequency formula. -/
def robinGreenCoefficient (c : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0 => greenZeroKernel c
  | 1 => greenFirstKernel c
  | n + 2 => greenHigherKernel c (n + 2)

@[simp] theorem robinGreenCoefficient_zero (c t s : ℝ) :
    robinGreenCoefficient c 0 t s = greenZeroKernel c t s := rfl

@[simp] theorem robinGreenCoefficient_one (c t s : ℝ) :
    robinGreenCoefficient c 1 t s = greenFirstKernel c t s := rfl

@[simp] theorem robinGreenCoefficient_add_two (c : ℝ) (n : ℕ) (t s : ℝ) :
    robinGreenCoefficient c (n + 2) t s = greenHigherKernel c (n + 2) t s := rfl

/-- The genuine global weak delta identity for EVERY frequency, with no
support cutoff or endpoint-vanishing premise supplied by the caller. -/
theorem robinGreenCoefficient_weak_global {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hd : criticality c ≠ 0) (n : ℕ) (s : ℝ)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcompact : HasCompactSupport φ) :
    (∫ t : ℝ, robinGreenCoefficient c n t s * fourierJacobi (n : ℝ) φ t) = φ s := by
  cases n with
  | zero => simpa only [robinGreenCoefficient_zero, Nat.cast_zero] using greenZeroKernel_weak_global hd s hφ hcompact
  | succ n => cases n with
    | zero => simpa only [Nat.zero_add, robinGreenCoefficient_one, Nat.cast_one] using greenFirstKernel_weak_global hc hc1 s hφ hcompact
    | succ n =>
      simpa only [Nat.add_assoc, Nat.reduceAdd, robinGreenCoefficient_add_two] using
        greenHigherKernel_weak_global c (by omega : 2 ≤ n + 2) s hφ hcompact

theorem robinGreenCoefficient_continuous (c : ℝ) (n : ℕ) :
    Continuous (fun p : ℝ × ℝ => robinGreenCoefficient c n p.1 p.2) := by
  cases n with
  | zero => simpa only [robinGreenCoefficient_zero] using greenZeroKernel_continuous c
  | succ n => cases n with
    | zero => simpa only [Nat.zero_add, robinGreenCoefficient_one] using greenFirstKernel_continuous c
    | succ n => simpa only [Nat.add_assoc, Nat.reduceAdd, robinGreenCoefficient_add_two] using
        greenHigherKernel_continuous c (n + 2)

theorem robinGreenCoefficient_continuous_section (c : ℝ) (n : ℕ) (s : ℝ) :
    Continuous (fun t => robinGreenCoefficient c n t s) := by
  exact Continuous.comp (g := fun p : ℝ × ℝ => robinGreenCoefficient c n p.1 p.2)
    (f := fun t : ℝ => (t, s)) (robinGreenCoefficient_continuous c n)
    (continuous_id.prodMk continuous_const)


theorem robinGreenCoefficient_test_integrable (c : ℝ) (n : ℕ) (s : ℝ)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Integrable (fun t => robinGreenCoefficient c n t s * fourierJacobi (n : ℝ) φ t) :=
  fourierJacobi_testPair_integrable (n : ℝ) (robinGreenCoefficient_continuous_section c n s) hφ hc

end SteklovLean.Realization.Finite


