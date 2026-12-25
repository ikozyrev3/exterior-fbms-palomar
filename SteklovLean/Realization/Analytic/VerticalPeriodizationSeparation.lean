module

public import SteklovLean.Realization.Analytic.FilledDoublingPhysicalEndConvex
public import SteklovLean.Realization.Analytic.FilledDoublingScale
public import SteklovLean.Realization.Analytic.VerticalPeriodization

@[expose] public section

/-! Separation of nontrivial angular translates from the physical inner
disk, and exact preservation of local source values by periodization. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Set Neck

theorem vertical_shift_separated {L : ℝ} (hL : 3≤L) {z : ℂ} (hz : ‖z‖≤1)
    {n : ℤ} (hn : n≠0) : 2≤‖z+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I‖ := by
  have hn1 : (1:ℝ)≤|(n : ℝ)| := by
    by_cases hp : 0<n
    · have hi : (1:ℤ)≤n := by omega
      have hr : (1:ℝ)≤(n : ℝ) := by exact_mod_cast hi
      exact hr.trans (le_abs_self _)
    · have hi : n≤(-1:ℤ) := by omega
      have hr : (n : ℝ)≤(-1:ℝ) := by exact_mod_cast hi
      have h := neg_le_abs (n : ℝ)
      linarith
  have hL0 : 0<L := by linarith
  have he : ‖((((n : ℝ)*L : ℝ) : ℂ)*Complex.I)‖=|(n : ℝ)| *L := by
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos hL0]
  have hs := norm_sub_le (z+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I) z
  rw [add_sub_cancel_left,he] at hs
  have hm := mul_le_mul_of_nonneg_right hn1 hL0.le
  nlinarith

theorem verticalPeriodization_eq_on_inner_domain {L : ℝ} (hL : 3≤L)
    (f : ℂ → ℝ) {S : Set ℂ}
    (hS : ∀ z∈S, ∀ n : ℤ, z+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I∈S)
    (hf : ∀ z∈S, 2≤‖z‖ → f z=0) {z : ℂ} (hzS : z∈S) (hz : ‖z‖≤1) :
    verticalPeriodization L f z=f z := by
  unfold verticalPeriodization
  rw [tsum_eq_single (0:ℤ) (by
    intro n hn
    exact hf _ (hS z hzS n) (vertical_shift_separated hL hz hn))]
  simp only [Int.cast_zero,zero_mul,Complex.ofReal_zero,add_zero]

theorem mem_filledDoublingComplexEndDomain_vertical_shift {d k : ℝ} (hk : 0<k)
    (base : ℝ × ℝ) (z : ℂ) (c : ℝ) :
    z+(c : ℂ)*Complex.I∈filledDoublingComplexEndDomain d k base ↔
      z∈filledDoublingComplexEndDomain d k base := by
  rw [mem_filledDoublingComplexEndDomain_iff hk,mem_filledDoublingComplexEndDomain_iff hk]
  simp

theorem filledDoubling_physical_angular_period_ge_three {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (t : Ici (filledDoublingA d)) : 3≤2*Real.pi*filledDoublingScale d t.val := by
  have hk := (filledDoublingC_lower hd).trans (filledDoublingScale_lower hd0 hd t.property)
  have h := mul_le_mul_of_nonneg_left hk (by positivity : 0≤2*Real.pi)
  nlinarith [Real.pi_gt_three]

end Steklov.Realization.Analytic
