module

public import SteklovLean.Realization.Finite.StackingPhysicalHeight

@[expose] public section

noncomputable section
open scoped ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- The physical source offset is exactly the finite radial coordinate. -/
theorem stackingPhysicalHeightOffset_active (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (p : StackingNormalizedHeightInput n m)
    (i : Fin (m+1)) : stackingPhysicalHeightOffset n m v p (i.val+1) = (p.2.2 i).1 := by
  have hi : i.val+1 < m+2 := by have := i.isLt; omega
  have hp : (0 : Fin (m+3)) < ⟨i.val+1,by omega⟩ := by change 0 < i.val+1; omega
  simp [stackingPhysicalHeightOffset,stackingNormalizedHeightEmbedding,hi,hp,
    show i.val+1 < m+3 by omega]

/-- Uniform intrinsic bounds control each original radial height coordinate. -/
theorem stackingHeightVariables_radial_bound (n : ℕ → ℕ) (m : ℕ)
    (Y : StackingHeightVariables n m) (i : Fin (m+1)) : |(Y i).1| ≤ ‖Y‖ := by
  exact (norm_fst_le (Y i)).trans (norm_le_pi_norm Y i)

/-- Uniform intrinsic bounds also control each individual zero-mean waist correction. -/
theorem stackingHeightVariables_waist_bound (n : ℕ → ℕ) (m : ℕ)
    (Y : StackingHeightVariables n m) (i : Fin (m+1)) (j : Fin (n i.val+1)) :
    |(Y i).2.val j| ≤ ‖Y‖ := by
  have hh := norm_le_pi_norm (Y i).2.val j
  rw [Submodule.norm_coe] at hh
  exact hh.trans ((norm_snd_le (Y i)).trans (norm_le_pi_norm Y i))

/-- Physical half heights are strictly positive once s dominates the
actual bounded radial coordinates; no height positivity is assumed. -/
theorem stackingPhysicalRadialGrowth_halfGap_pos (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (p : StackingNormalizedHeightInput n m)
    (q s : ℝ) (hq : 0 < q) (hs : ‖p.2.2‖ < s) (i : Fin (m+1)) :
    0 < stackingHalfGapHeight
      (stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1))
        (stackingPhysicalHeightOffset n m v p) s) (i.val+1) := by
  rw [stackingPhysicalRadialGrowth_halfGap _ _ _ _ _ (by omega),stackingPhysicalHeightOffset_active]
  have hb := stackingHeightVariables_radial_bound n m p.2.2 i
  have hh : 0 < s + (p.2.2 i).1 := by
    have hl := neg_abs_le (p.2.2 i).1
    linarith
  exact mul_pos (mul_pos (Real.exp_pos _) (pow_pos hq _)) hh


end SteklovLean.Realization.Finite
