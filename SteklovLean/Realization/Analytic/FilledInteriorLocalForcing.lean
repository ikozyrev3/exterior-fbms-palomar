module

public import SteklovLean.Realization.Analytic.FilledBoundaryCutoffSchedule
public import SteklovLean.Realization.Analytic.FilledBoundaryLocalForcing

@[expose] public section

/-! Interior-centered cutoff schedule and fixed local forcing on the
original closed cylinder, with distinct endpoint a and patch origin s. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Set

def filledInteriorScheduledCutoff (a s : ℝ) {α : ℝ≥0} (hα1 : (α : ℝ)≤1) (n : ℕ) :
    FilledC2HolderJet a α :=
  filledIntervalCutoffJet hα1
    ((by norm_num : (0 : ℝ)≤1).trans (filledBoundaryCutoffInverseWidth_one_le n))
    (filledBoundaryCutoff_ordered s n)

def filledInteriorOuterCutoff (a s : ℝ) {α : ℝ≥0} (hα1 : (α : ℝ)≤1) : FilledC2HolderJet a α :=
  filledIntervalCutoffJet hα1 (k := 1) (by norm_num) (l := s-2) (r := s+3) (by linarith)

def filledInteriorLocalSource {a : ℝ} (s : ℝ) {α : ℝ≥0} (hα1 : (α : ℝ)≤1)
    (f : FilledCylinderSource a α) : FilledCylinderSource a α :=
  sourceProduct ((filledInteriorOuterCutoff a s hα1).val 0) f


theorem filledInteriorScheduledSource_local_eq {a : ℝ} (s : ℝ) {α : ℝ≥0} (hα1 : (α : ℝ)≤1)
    (f : FilledCylinderSource a α) (n : ℕ) :
    sourceProduct ((filledInteriorScheduledCutoff a s hα1 n).val 0) f=
      sourceProduct ((filledInteriorScheduledCutoff a s hα1 n).val 0) (filledInteriorLocalSource s hα1 f) := by
  have hp := (filledBoundaryCutoff_half_pow n).1
  have hk : 0≤filledBoundaryCutoffInverseWidth n :=
    (by norm_num : (0 : ℝ)≤1).trans (filledBoundaryCutoffInverseWidth_one_le n)
  have hk8 : 8≤filledBoundaryCutoffInverseWidth n := by
    have he : 1≤(2 : ℝ)^n := one_le_pow₀ (by norm_num)
    unfold filledBoundaryCutoffInverseWidth
    linarith
  apply Eq.symm
  apply filledNestedIntervalCutoff_source_product_eq hα1 hk (by norm_num)
    (filledBoundaryCutoff_ordered s n) (show s-2≤s+3 by linarith)
  · unfold filledBoundaryCutoffLeft
    linarith
  · unfold filledBoundaryCutoffRight
    linarith
  · unfold filledBoundaryCutoffLeft
    nlinarith only [hk8,mul_nonneg hk hp.le]
  · unfold filledBoundaryCutoffRight
    nlinarith only [hk8,mul_nonneg hk hp.le]

theorem norm_filledInteriorScheduledSource_le {a : ℝ} (s : ℝ) {α : ℝ≥0} (hα1 : (α : ℝ)≤1)
    (f : FilledCylinderSource a α) (n : ℕ) :
    ‖sourceProduct ((filledInteriorScheduledCutoff a s hα1 n).val 0) f‖≤
      (2048*filledIntervalCutoffProfileBound*‖filledInteriorLocalSource s hα1 f‖)*(8 : ℝ)^n := by
  rw [filledInteriorScheduledSource_local_eq s hα1 f n]
  have hn := (norm_filledC2HolderJet_coordinate_le (filledInteriorScheduledCutoff a s hα1 n) 0).trans
    (norm_filledIntervalCutoffJet_le_cubic (a := a) hα1
      (filledBoundaryCutoffInverseWidth_one_le n) (filledBoundaryCutoff_ordered s n))
  have he := (norm_sourceProduct_le ((filledInteriorScheduledCutoff a s hα1 n).val 0)
    (filledInteriorLocalSource s hα1 f)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by norm_num)) (norm_nonneg (filledInteriorLocalSource s hα1 f)))
  rw [filledBoundaryCutoffInverseWidth_cube] at he
  exact he.trans_eq (by ring)


theorem filledInteriorCutoff_boundary_gap {a s : ℝ} (hs : a+2≤s) (n : ℕ) :
    a<filledBoundaryCutoffLeft s n ∧
      2<filledBoundaryCutoffInverseWidth n*(filledBoundaryCutoffLeft s n-a) := by
  have hp := (filledBoundaryCutoff_half_pow n).1
  have hk8 : 8≤filledBoundaryCutoffInverseWidth n := by
    have he : 1≤(2 : ℝ)^n := one_le_pow₀ (by norm_num)
    unfold filledBoundaryCutoffInverseWidth
    linarith
  have hk0 : 0≤filledBoundaryCutoffInverseWidth n := by linarith
  have hl : 1≤filledBoundaryCutoffLeft s n-a := by
    unfold filledBoundaryCutoffLeft
    linarith
  refine ⟨by linarith,?_⟩
  nlinarith only [hk8,mul_nonneg hk0 (sub_nonneg.mpr hl)]

theorem norm_filledInteriorScheduledProduct_le (a s : ℝ) {α : ℝ≥0} (hα1 : (α : ℝ)≤1)
    (U : FilledC2HolderJet a α) (n : ℕ) :
    ‖filledC2JetProduct (filledInteriorScheduledCutoff a s hα1 n) U‖≤
      (8192*filledIntervalCutoffProfileBound*‖U‖)*(8 : ℝ)^n := by
  have hn := norm_filledIntervalCutoffJet_le_cubic (a := a) hα1
    (filledBoundaryCutoffInverseWidth_one_le n) (filledBoundaryCutoff_ordered s n)
  have he := (norm_filledC2JetProduct_le (filledInteriorScheduledCutoff a s hα1 n) U).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by norm_num)) (norm_nonneg U))
  rw [filledBoundaryCutoffInverseWidth_cube] at he
  exact he.trans_eq (by ring)

end Steklov.Realization.Analytic
