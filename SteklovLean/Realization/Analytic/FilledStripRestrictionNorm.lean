module

public import SteklovLean.Realization.Analytic.FilledInteriorLocalForcing
public import SteklovLean.Realization.Analytic.Holder.CutoffRestrictionNorm

@[expose] public section

/-! Control of actual compactly localized forcing by the standard Holder
norm of its restriction to one explicitly enlarged radial strip. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Set

def filledRadialStrip (a L R : ℝ) : Set (FilledCylinder a) := {p | p.1.val∈Icc L R}

theorem filledIntervalCutoff_zero_off_strip {a k l r δ : ℝ} {α : ℝ≥0}
    (hα1 : (α : ℝ)≤1) (hk : 0≤k) (hlr : l≤r) (hδ : 0<δ) (hgap : 2<k*δ)
    (p : FilledCylinder a) (hp : p∉filledRadialStrip a (l-δ) (r+δ)) :
    values ((filledIntervalCutoffJet hα1 hk hlr).val 0) p=0 := by
  change p.1.val∉Icc (l-δ) (r+δ) at hp
  by_cases hL : l-δ≤p.1.val
  · have hR : r+δ<p.1.val := lt_of_not_ge (fun h => hp ⟨hL,h⟩)
    apply filledIntervalCutoffJet_zero_right hα1 hk hlr p (by linarith) _ 0
    rw [abs_of_nonneg (mul_nonneg hk (by linarith : 0≤p.1.val-r))]
    nlinarith only [hgap,mul_nonneg hk (show 0≤p.1.val-r-δ by linarith)]
  · have hL' : p.1.val<l-δ := lt_of_not_ge hL
    apply filledIntervalCutoffJet_zero_left hα1 hk hlr p (by linarith) _ 0
    rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hk (by linarith : p.1.val-l≤0))]
    nlinarith only [hgap,mul_nonneg hk (show 0≤l-δ-p.1.val by linarith)]

theorem norm_filledIntervalCutoff_source_le_restriction {a k l r δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hk : 1≤k) (hlr : l≤r)
    (hδ : 0<δ) (hgap : 2<k*δ) (f : FilledCylinderSource a α) :
    ‖sourceProduct ((filledIntervalCutoffJet hα1 (le_trans (by norm_num) hk) hlr).val 0) f‖≤
      (4*k^3*filledIntervalCutoffProfileBound)*‖sourceRestriction (filledRadialStrip a (l-δ) (r+δ)) f‖ := by
  have he := norm_sourceProduct_le_restriction hα hα1 (filledRadialStrip a (l-δ) (r+δ))
    ((filledIntervalCutoffJet hα1 (le_trans (by norm_num) hk) hlr).val 0) f
    (filledIntervalCutoff_zero_off_strip hα1 _ hlr hδ hgap)
  have hn := (norm_filledC2HolderJet_coordinate_le _ 0).trans
    (norm_filledIntervalCutoffJet_le_cubic (a := a) hα1 hk hlr)
  exact he.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by norm_num))
    (norm_nonneg _)).trans_eq (by ring))

theorem norm_filledInteriorLocalSource_le_classical_restriction {a : ℝ} (s : ℝ) {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (f : FilledCylinderSource a α) :
    ‖filledInteriorLocalSource s hα1 f‖≤4*filledIntervalCutoffProfileBound*
      (‖values (sourceRestriction (filledRadialStrip a (s-5) (s+6)) f)‖+
        (nnHolderNorm α (values (sourceRestriction (filledRadialStrip a (s-5) (s+6)) f)) : ℝ)) := by
  have he := norm_filledIntervalCutoff_source_le_restriction hα hα1 (k := 1) (by norm_num)
    (l := s-2) (r := s+3) (by linarith) (δ := 3) (by norm_num) (by norm_num) f
  have hD : filledRadialStrip a (s-2-3) (s+3+3)=filledRadialStrip a (s-5) (s+6) := by
    congr 1 <;> ring
  rw [hD] at he
  have hB : 0≤filledIntervalCutoffProfileBound :=
    (by norm_num : (0 : ℝ)≤1).trans filledIntervalCutoffProfileBound_one_le
  have hn := mul_le_mul_of_nonneg_left (norm_source_le_sum_nnHolderNorm
    (sourceRestriction (filledRadialStrip a (s-5) (s+6)) f))
    (show 0≤4*filledIntervalCutoffProfileBound by positivity)
  exact he.trans (by simpa only [one_pow,mul_one] using hn)


end Steklov.Realization.Analytic
