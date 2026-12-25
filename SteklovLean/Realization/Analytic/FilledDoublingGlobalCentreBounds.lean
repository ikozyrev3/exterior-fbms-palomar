module

public import SteklovLean.Realization.Analytic.FilledDoublingGlobalCentreProfiles

@[expose] public section

/-! Geometry-independent bounds for the physical centre coefficient sources. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set

theorem physicalCentreProfileNorm_envelope {k s M L : ℝ} (hk : 1/2≤k) (hs : s≤1)
    (hM : 0≤M) (hL : 0≤L) :
    (1/k)*max (2*M) (3*(s/k)*L)≤2*max (2*M) (6*L) ∧
    (1/k^2)*max (2*M) (3*(s/k)*L)≤4*max (2*M) (6*L) := by
  have hk0 : 0<k := by linarith
  have hi : 1/k≤2 := (div_le_iff₀ hk0).mpr (by linarith)
  have hisq : 1/k^2≤4 := (div_le_iff₀ (sq_pos_of_pos hk0)).mpr (by nlinarith [sq_nonneg (k-1/2)])
  have hsdiv : s/k≤2 := (div_le_iff₀ hk0).mpr (by linarith)
  have hm : max (2*M) (3*(s/k)*L)≤max (2*M) (6*L) := by
    apply max_le (le_max_left _ _)
    exact (show 3*(s/k)*L≤6*L by nlinarith [mul_le_mul_of_nonneg_right hsdiv hL]).trans (le_max_right _ _)
  have hK : 0≤max (2*M) (6*L) := le_trans (by positivity : 0≤2*M) (le_max_left _ _)
  constructor
  · exact (mul_le_mul_of_nonneg_left hm (by positivity : 0≤1/k)).trans
      (mul_le_mul_of_nonneg_right hi hK)
  · exact (mul_le_mul_of_nonneg_left hm (by positivity : 0≤1/k^2)).trans
      (mul_le_mul_of_nonneg_right hisq hK)

theorem norm_filledDoublingGlobalCentreDriftSource_uniform_le {d s : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (t : Ici (filledDoublingA d)) (hs : 0≤s) (hs1 : s≤1) {α : ℝ≥0} (hα1 : (α : ℝ)≤1) :
    ‖filledDoublingGlobalCentreDriftSource hd0 hd t hs hα1‖≤
      2*max (2*filledDoublingGlobalDriftSize) (6*filledDoublingGlobalDriftLipschitzSize) := by
  have hk := (filledDoublingC_lower hd).trans (filledDoublingScale_lower hd0 hd t.property)
  exact (norm_filledDoublingGlobalCentreDriftSource_le hd0 hd t hs hα1).trans
    (physicalCentreProfileNorm_envelope hk hs1 filledDoublingGlobalDriftSize_nonneg
      filledDoublingGlobalDriftLipschitzSize_nonneg).1

theorem norm_filledDoublingGlobalCentrePotentialSource_uniform_le {d s : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (t : Ici (filledDoublingA d)) (hs : 0≤s) (hs1 : s≤1) {α : ℝ≥0} (hα1 : (α : ℝ)≤1) :
    ‖filledDoublingGlobalCentrePotentialSource hd0 hd t hs hα1‖≤
      4*max (2*filledDoublingGlobalPotentialSize) (6*filledDoublingGlobalPotentialLipschitzSize) := by
  have hk := (filledDoublingC_lower hd).trans (filledDoublingScale_lower hd0 hd t.property)
  exact (norm_filledDoublingGlobalCentrePotentialSource_le hd0 hd t hs hα1).trans
    (physicalCentreProfileNorm_envelope hk hs1 filledDoublingGlobalPotentialSize_nonneg
      filledDoublingGlobalPotentialLipschitzSize_nonneg).2

end Steklov.Realization.Analytic
