module

public import SteklovLean.Realization.Finite.StackingPositiveHeight

@[expose] public section

noncomputable section
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Exact source waist ratio, with the physical common scale cancelled. -/
theorem stackingPhysicalWaist_ratio (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (q tau : ℝ) (hq : q ≠ 0) (ht : tau ≠ 0)
    (p : StackingNormalizedHeightInput n m) (i : Fin (m+1)) (j : Fin (n i.val+1)) :
    stackingPhysicalWaist n m v q tau p (i.val+1) j / (tau*q^i.val) =
      Real.exp (p.1*(p.2.2 i).2.val j) := by
  rw [stackingPhysicalWaist_active]
  unfold stackingForceWaistFactor
  field_simp

/-- Explicit uniform relative waist error for ALL original bridge centres. -/
theorem stackingPhysicalWaist_relative_error (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (q tau : ℝ) (hq : q ≠ 0) (ht : tau ≠ 0)
    (p : StackingNormalizedHeightInput n m) (hsmall : |p.1| * ‖p.2.2‖ ≤ 1)
    (i : Fin (m+1)) (j : Fin (n i.val+1)) :
    |stackingPhysicalWaist n m v q tau p (i.val+1) j / (tau*q^i.val)-1| ≤
      2*|p.1| * ‖p.2.2‖ := by
  rw [stackingPhysicalWaist_ratio n m v q tau hq ht p i j]
  have hb := stackingHeightVariables_waist_bound n m p.2.2 i j
  have he : |p.1*(p.2.2 i).2.val j| ≤ |p.1| * ‖p.2.2‖ := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  have hh := Real.abs_exp_sub_one_le (he.trans hsmall)
  calc
    _ ≤ 2*|p.1*(p.2.2 i).2.val j| := hh
    _ ≤ 2*(|p.1| * ‖p.2.2‖) := mul_le_mul_of_nonneg_left he (by norm_num)
    _ = _ := by ring

/-- The source relative O(1/s) estimate with an explicit uniform constant. -/
theorem stackingPhysicalWaist_relative_error_large_s (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (q tau s C : ℝ)
    (hq : q ≠ 0) (ht : tau ≠ 0) (hs : 0 < s) (hCs : C ≤ s)
    (p : StackingNormalizedHeightInput n m) (hd : p.1 = 1/s) (hbound : ‖p.2.2‖ ≤ C)
    (i : Fin (m+1)) (j : Fin (n i.val+1)) :
    |stackingPhysicalWaist n m v q tau p (i.val+1) j / (tau*q^i.val)-1| ≤ 2*C/s := by
  have habs : |p.1| = 1/s := by rw [hd,abs_of_pos (one_div_pos.mpr hs)]
  have hsmall : |p.1| * ‖p.2.2‖ ≤ 1 := by
    rw [habs,one_div_mul_eq_div]
    exact (div_le_one hs).mpr (hbound.trans hCs)
  have hh := stackingPhysicalWaist_relative_error n m v q tau hq ht p hsmall i j
  calc
    _ ≤ 2*|p.1| * ‖p.2.2‖ := hh
    _ ≤ 2*|p.1| * C := mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = 2*C/s := by rw [habs]; ring


end SteklovLean.Realization.Finite
