module

public import SteklovLean.Realization.Finite.ArticleGapExpansionCore

@[expose] public section

/-! Smooth one-sided boundary germs of the half-centre angular correction. -/
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.ArticleHalfCorrectionBoundary

/-- Smooth continuation across the straight edge near a nonzero tangential
coordinate. The sign is fixed by that coordinate. -/
def edgeCorrection (a σ x y : ℝ) : ℝ :=
  -a * (x + y * (σ * Real.pi / 2 - Real.arctan (x/y)))

theorem correction_eq_edgeCorrection (a x y : ℝ) (hx : 0 < x) (hy : y ≠ 0) :
    ArticleGapExpansionCore.correction a x y =
      edgeCorrection a (if 0 < y then 1 else -1) x y := by
  unfold ArticleGapExpansionCore.correction edgeCorrection
  by_cases h : 0 < y
  · rw [if_pos h]
    have hh := Real.arctan_inv_of_pos (div_pos hx h)
    rw [inv_div] at hh
    rw [hh]
    ring
  · have hy' : 0 < -y := neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt h) hy)
    rw [if_neg h]
    have hh := Real.arctan_inv_of_pos (div_pos hx hy')
    rw [inv_div] at hh
    simp only [neg_div, div_neg, Real.arctan_neg] at hh
    have hh' : Real.arctan (y/x) = -(Real.pi / 2) - Real.arctan (x/y) := by
      linarith
    rw [hh']
    ring

theorem edgeCorrection_contDiffAt (a σ : ℝ) (p : ℝ × ℝ) (hy : p.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => edgeCorrection a σ q.1 q.2) p := by
  have hh : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => Real.arctan (q.1 / q.2)) p :=
    Real.contDiff_arctan.contDiffAt.comp p (contDiffAt_fst.div contDiffAt_snd hy)
  exact contDiffAt_const.mul (contDiffAt_fst.add
    (contDiffAt_snd.mul (contDiffAt_const.sub hh)))


theorem edgeCorrection_value (a y : ℝ) :
    edgeCorrection a (if 0 < y then 1 else -1) 0 y =
      -a * |y| * (Real.pi / 2) := by
  unfold edgeCorrection
  by_cases h : 0 < y
  · rw [if_pos h, abs_of_pos h]
    simp
    ring
  · rw [if_neg h, abs_of_nonpos (le_of_not_gt h)]
    simp
    ring


end SteklovLean.Realization.Finite.ArticleHalfCorrectionBoundary


