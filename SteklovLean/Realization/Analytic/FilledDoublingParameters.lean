module

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import SteklovLean.Realization.Analytic.FilledCylinderWeightedCorrectionUniform

@[expose] public section

/-! Exact doubling parameter path in the pinned article, lines 1521-1536.
For 0<d<=1/2 it lies in the already proved uniform filled-sheet range. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Neck Holder Set

def filledDoublingC (d : ℝ) : ℝ := Real.sqrt ((1-d)/2)
def filledDoublingA (d : ℝ) : ℝ := Real.artanh (filledDoublingC d)
def filledDoublingT (d : ℝ) : ℝ := filledDoublingA d+10*Real.log (1/d)

/-- The range of the criticality parameter used in the article: `d > 0` in the doubling and `d = -7/25`, that is
`c = 4/5`, in the stacking. The lower end is equivalent to `c ≤ 4/5`. -/
structure FilledRange (d : ℝ) : Prop where
  lower : -(7/25) ≤ d

theorem FilledRange.of_nonneg {d : ℝ} (h : 0≤d) : FilledRange d := ⟨by linarith⟩

instance {d : ℝ} : Coe (0≤d) (FilledRange d) := ⟨FilledRange.of_nonneg⟩

theorem filledRange_stacking : FilledRange (-(7/25)) := ⟨le_rfl⟩

/-- The nonzero values of the criticality parameter in the range of the article. -/
structure FilledPole (d : ℝ) : Prop where
  le : FilledRange d
  ne' : d≠0

theorem FilledPole.of_pos {d : ℝ} (h : 0<d) : FilledPole d := ⟨.of_nonneg h.le,h.ne'⟩

instance {d : ℝ} : Coe (0<d) (FilledPole d) := ⟨FilledPole.of_pos⟩

theorem filledPole_stacking : FilledPole (-(7/25)) := ⟨filledRange_stacking,by norm_num⟩

theorem FilledPole.abs_pos {d : ℝ} (h : FilledPole d) : 0 < |d| := _root_.abs_pos.mpr h.ne'

theorem FilledPole.abs_le_half {d : ℝ} (h : FilledPole d) (hd : d≤1/2) : |d| ≤ 1/2 :=
  abs_le.mpr ⟨by linarith [h.le.lower],hd⟩

theorem FilledPole.one_le_inv {d : ℝ} (h : FilledPole d) (hd : d≤1/2) : 1≤1/|d| := by
  rw [le_div_iff₀ h.abs_pos]; linarith [h.abs_le_half hd]

theorem log_one_div_abs (d : ℝ) : Real.log (1/|d|)=Real.log (1/d) := by
  rw [one_div,one_div,Real.log_inv,Real.log_inv,Real.log_abs]

theorem FilledPole.one_le_inv' {d : ℝ} (h : FilledPole d) (hd : d≤1/2) : 1≤|d|⁻¹ := by
  rw [← one_div]; exact h.one_le_inv hd

theorem FilledPole.log_nonneg {d : ℝ} (h : FilledPole d) (hd : d≤1/2) : 0≤Real.log (1/d) := by
  rw [← log_one_div_abs]; exact Real.log_nonneg (h.one_le_inv hd)

theorem filledDoublingC_stacking : filledDoublingC (-(7/25))=4/5 := by
  unfold filledDoublingC
  rw [show (1- -(7/25 : ℝ))/2=(4/5)^2 by norm_num,Real.sqrt_sq (by norm_num)]

theorem filledDoublingC_pos {d : ℝ} (hd : d≤1/2) : 0<filledDoublingC d :=
  Real.sqrt_pos.mpr (by linarith)

theorem filledDoublingC_sq {d : ℝ} (hd : d≤1/2) :
    (filledDoublingC d)^2=(1-d)/2 := Real.sq_sqrt (by linarith)

theorem filledDoublingC_lower {d : ℝ} (hd : d≤1/2) : 1/2≤filledDoublingC d := by
  have h := Real.sqrt_le_sqrt (show (1/2 : ℝ)^2≤(1-d)/2 by linarith)
  rw [Real.sqrt_sq (by norm_num : (0 : ℝ)≤1/2)] at h
  exact h

theorem filledDoublingC_upper {d : ℝ} (hd : FilledRange d) : filledDoublingC d≤4/5 := by
  have hl := hd.lower
  have h := Real.sqrt_le_sqrt (show (1-d)/2≤(4/5 : ℝ)^2 by linarith)
  rw [Real.sqrt_sq (by norm_num : (0 : ℝ)≤4/5)] at h
  exact h

theorem filledDoubling_critical_relation {d : ℝ} (hd : d≤1/2) :
    d=1-2*(filledDoublingC d)^2 := by rw [filledDoublingC_sq hd]; ring

theorem filledDoublingA_nonneg {d : ℝ} (hd : d≤1/2) : 0≤filledDoublingA d :=
  Real.artanh_nonneg (filledDoublingC_pos hd).le

theorem zeroField_filledDoublingA {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) :
    zeroField (filledDoublingA d)=filledDoublingC d :=
  Real.tanh_artanh ⟨by linarith [filledDoublingC_pos hd],by linarith [filledDoublingC_upper hd0]⟩

theorem exp_filledDoublingA_le_three {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) :
    Real.exp (filledDoublingA d)≤3 := by
  simpa only [one_mul] using exp_boundary_weight_le_three (δ := 1)
    (filledDoublingA_nonneg hd) le_rfl (zeroField_filledDoublingA hd0 hd) (filledDoublingC_upper hd0)

theorem filledDoublingA_le_log_three {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) :
    filledDoublingA d≤Real.log 3 := by
  apply Real.exp_le_exp.mp
  rw [Real.exp_log (by norm_num : (0 : ℝ)<3)]
  exact exp_filledDoublingA_le_three hd0 hd


end Steklov.Realization.Analytic
