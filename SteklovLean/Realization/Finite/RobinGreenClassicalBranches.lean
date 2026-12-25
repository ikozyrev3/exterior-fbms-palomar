module

public import SteklovLean.Realization.Finite.RobinGreenCoefficientClassical

@[expose] public section

/-! The actual smooth left/right branches of every source Green coefficient.
Their derivatives supply classical transmission data, including at the pole. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped ContDiff
namespace SteklovLean.Realization.Finite

def robinGreenLeftBranch (c : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, s, t => (radialW s / criticality c) * upsilon c t
  | 1, s, t => (greenDecayingMode c 1 s / (-greenModeNu c 1)) * greenFirstRobin c t
  | n + 2, s, t => (-greenDecayingMode c (n + 2) s / (2 * (n + 2 : ℝ) * ((n + 2 : ℝ) ^ 2 - 1))) * greenRobinSolution c (n + 2) t

theorem robinGreenLeftBranch_contDiff (c : ℝ) (n : ℕ) (s : ℝ) :
    ContDiff ℝ ∞ (robinGreenLeftBranch c n s) := by
  cases n with
  | zero =>
    exact contDiff_const.mul (upsilon_contDiff c)
  | succ n => cases n with
    | zero =>
      exact contDiff_const.mul (greenFirstRobin_contDiff c)
    | succ n =>
      exact contDiff_const.mul (greenRobinSolution_contDiff c (n + 2))

theorem robinGreenLeftBranch_equation (c : ℝ) (n : ℕ) (s t : ℝ) :
    fourierJacobi (n : ℝ) (robinGreenLeftBranch c n s) t = 0 := by
  cases n with
  | zero =>
    simp only [Nat.cast_zero]
    change fourierJacobi 0 (fun t => (radialW s / criticality c) * upsilon c t) t = 0
    rw [fourierJacobi_const_mul]
    have he : fourierJacobi 0 (upsilon c) t = 0 := by
      simpa only [fourierJacobi, zero_pow (by decide : 2 ≠ 0), zero_mul, sub_zero] using upsilon_equation c t
    simp only [he, mul_zero]
  | succ n => cases n with
    | zero =>
      simp only [Nat.zero_add, Nat.cast_one]
      change fourierJacobi 1 (fun t => (greenDecayingMode c 1 s / (-greenModeNu c 1)) * greenFirstRobin c t) t = 0
      rw [fourierJacobi_const_mul]
      have he := greenFirstRobin_equation c t
      simp only [he, mul_zero]
    | succ n =>
      change fourierJacobi ((n + 2 : ℕ) : ℝ) (fun t => (-greenDecayingMode c (n + 2) s / (2 * (n + 2 : ℝ) * ((n + 2 : ℝ) ^ 2 - 1))) * greenRobinSolution c (n + 2) t) t = 0
      rw [fourierJacobi_const_mul]
      have he := greenRobinSolution_equation c (n + 2) t
      simp only [he, mul_zero]

theorem robinGreenLeftBranch_agrees (c : ℝ) (n : ℕ) {s t : ℝ} (h : t ≤ s) :
    robinGreenCoefficient c n t s = robinGreenLeftBranch c n s t := by
  cases n with
  | zero =>
    change greenZeroKernel c t s = _
    rw [greenZeroKernel_left c h]
    simp only [robinGreenLeftBranch]
    try push_cast
    ring
  | succ n => cases n with
    | zero =>
      change greenFirstKernel c t s = _
      rw [greenFirstKernel_left c h]
      simp only [robinGreenLeftBranch]
      try push_cast
      ring
    | succ n =>
      change greenHigherKernel c (n + 2) t s = _
      rw [greenHigherKernel_left c (n + 2) h]
      simp only [robinGreenLeftBranch]
      try push_cast
      ring

def robinGreenRightBranch (c : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, s, t => (upsilon c s / criticality c) * radialW t
  | 1, s, t => (greenFirstRobin c s / (-greenModeNu c 1)) * greenDecayingMode c 1 t
  | n + 2, s, t => (-greenRobinSolution c (n + 2) s / (2 * (n + 2 : ℝ) * ((n + 2 : ℝ) ^ 2 - 1))) * greenDecayingMode c (n + 2) t

theorem robinGreenRightBranch_contDiff (c : ℝ) (n : ℕ) (s : ℝ) :
    ContDiff ℝ ∞ (robinGreenRightBranch c n s) := by
  cases n with
  | zero =>
    exact contDiff_const.mul radialW_contDiff
  | succ n => cases n with
    | zero =>
      exact contDiff_const.mul (greenDecayingMode_contDiff c 1)
    | succ n =>
      exact contDiff_const.mul (greenDecayingMode_contDiff c (n + 2))

theorem robinGreenRightBranch_equation (c : ℝ) (n : ℕ) (s t : ℝ) :
    fourierJacobi (n : ℝ) (robinGreenRightBranch c n s) t = 0 := by
  cases n with
  | zero =>
    simp only [Nat.cast_zero]
    change fourierJacobi 0 (fun t => (upsilon c s / criticality c) * radialW t) t = 0
    rw [fourierJacobi_const_mul]
    have he : fourierJacobi 0 radialW t = 0 := by
      simpa only [fourierJacobi, zero_pow (by decide : 2 ≠ 0), zero_mul, sub_zero] using radialW_equation t
    simp only [he, mul_zero]
  | succ n => cases n with
    | zero =>
      simp only [Nat.zero_add, Nat.cast_one]
      change fourierJacobi 1 (fun t => (greenFirstRobin c s / (-greenModeNu c 1)) * greenDecayingMode c 1 t) t = 0
      rw [fourierJacobi_const_mul]
      have he := greenDecayingMode_equation c 1 t
      simp only [Nat.cast_one] at he
      simp only [he, mul_zero]
    | succ n =>
      change fourierJacobi ((n + 2 : ℕ) : ℝ) (fun t => (-greenRobinSolution c (n + 2) s / (2 * (n + 2 : ℝ) * ((n + 2 : ℝ) ^ 2 - 1))) * greenDecayingMode c (n + 2) t) t = 0
      rw [fourierJacobi_const_mul]
      have he := greenDecayingMode_equation c (n + 2) t
      simp only [he, mul_zero]

theorem robinGreenRightBranch_agrees (c : ℝ) (n : ℕ) {s t : ℝ} (h : s ≤ t) :
    robinGreenCoefficient c n t s = robinGreenRightBranch c n s t := by
  cases n with
  | zero =>
    change greenZeroKernel c t s = _
    rw [greenZeroKernel_right c h]
    simp only [robinGreenRightBranch]
    try push_cast
    ring
  | succ n => cases n with
    | zero =>
      change greenFirstKernel c t s = _
      rw [greenFirstKernel_right c h]
      simp only [robinGreenRightBranch]
      try push_cast
      ring
    | succ n =>
      change greenHigherKernel c (n + 2) t s = _
      rw [greenHigherKernel_right c (n + 2) h]
      simp only [robinGreenRightBranch]
      try push_cast
      ring


theorem robinGreenCoefficient_hasDeriv_left (c : ℝ) (n : ℕ) (s : ℝ) {t : ℝ} (ht : t ≤ s) :
    HasDerivWithinAt (fun x => robinGreenCoefficient c n x s)
      (deriv (robinGreenLeftBranch c n s) t) (Iic s) t := by
  have h := ((robinGreenLeftBranch_contDiff c n s).differentiable (by simp) t).hasDerivAt
  apply h.hasDerivWithinAt.congr_of_mem _ ht
  intro x hx
  exact robinGreenLeftBranch_agrees c n hx

theorem robinGreenCoefficient_hasDeriv_right (c : ℝ) (n : ℕ) (s : ℝ) {t : ℝ} (ht : s ≤ t) :
    HasDerivWithinAt (fun x => robinGreenCoefficient c n x s)
      (deriv (robinGreenRightBranch c n s) t) (Ici s) t := by
  have h := ((robinGreenRightBranch_contDiff c n s).differentiable (by simp) t).hasDerivAt
  apply h.hasDerivWithinAt.congr_of_mem _ ht
  intro x hx
  exact robinGreenRightBranch_agrees c n hx

theorem robinGreenBranches_derivative_jump {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hd : criticality c ≠ 0) (n : ℕ) (s : ℝ) :
    deriv (robinGreenRightBranch c n s) s - deriv (robinGreenLeftBranch c n s) s = 1 := by
  have h := robinGreenCoefficient_derivative_jump hc hc1 hd n s
  rwa [(robinGreenCoefficient_hasDeriv_left c n s le_rfl).derivWithin (uniqueDiffWithinAt_Iic s),
    (robinGreenCoefficient_hasDeriv_right c n s le_rfl).derivWithin (uniqueDiffWithinAt_Ici s)] at h


end SteklovLean.Realization.Finite


