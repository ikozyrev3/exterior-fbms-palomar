module

public import SteklovLean.Realization.Analytic.FilledDoublingParameters

@[expose] public section

/-! Actual zero kernel, end constant and weighted residual on the doubling
path. The only d-dependent pole in these estimates is of order one. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Neck

theorem abs_filledDoublingC_le_one {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) :
    |filledDoublingC d|≤1 := by
  rw [abs_of_nonneg (filledDoublingC_pos hd).le]
  exact (filledDoublingC_upper hd0).trans (by norm_num)


end Steklov.Realization.Analytic
