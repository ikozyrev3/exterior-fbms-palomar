module

public import SteklovLean.Realization.Analytic.Holder.ScaledSourceNormElementary
public import SteklovLean.Realization.Analytic.Holder.SourceScaledHomogeneity
public import SteklovLean.Realization.Analytic.LogPoleJointInverseMetric

@[expose] public section

/-! Uniform joint coefficient bounds in the actual physical chart k>=1/2.
The constants are independent of d,centre height and hole radius. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck

theorem norm_logPolePhysicalHeight_pullback_le {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (t0 : ℝ) {k : ℝ} (hk : 0 < k) (hklo : 1/2 ≤ k) (q : Source ℝ α) :
    ‖lipschitzSourcePullback (logPolePhysicalHeight t0 k) (logPolePhysicalHeight_lipschitz t0 hk) q‖ ≤ 2*‖q‖ := by
  have hi : 1/k ≤ 2 := (div_le_iff₀ hk).mpr (by linarith)
  have hp : (1/k)^(α : ℝ) ≤ 2 :=
    (Real.rpow_le_rpow (by positivity) hi α.property).trans
      (Real.rpow_le_self_of_one_le (by norm_num : (1 : ℝ) ≤ 2) hα1)
  exact (norm_lipschitzSourcePullback_le _ _ q).trans
    (mul_le_mul_of_nonneg_right (max_le (by norm_num) hp) (norm_nonneg q))

theorem scaledNorm_logPolePhysicalHeight_pullback_le {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (t0 : ℝ) {k R : ℝ} (hk : 0 < k) (hklo : 1/2 ≤ k) (hR : 0 ≤ R) (hR1 : R ≤ 1)
    (q : Source ℝ α) :
    sourceScaledHolderNorm R
      (lipschitzSourcePullback (logPolePhysicalHeight t0 k) (logPolePhysicalHeight_lipschitz t0 hk) q) ≤ 4*‖q‖ :=
  (sourceScaledHolderNorm_le_two_norm hR hR1 _).trans
    ((mul_le_mul_of_nonneg_left (norm_logPolePhysicalHeight_pullback_le hα1 t0 hk hklo q)
      (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring))

theorem norm_logPoleDriftProfileSource_le {d : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1/2)
    {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) :
    ‖logPoleDriftProfileSource hd0 hd hα1‖ ≤
      max (2*filledDoublingGlobalDriftSize) filledDoublingGlobalDriftLipschitzSize := by
  unfold logPoleDriftProfileSource
  exact norm_boundedLipschitzHolderSource_le hα1 _ _ _ filledDoublingGlobalDriftSize_nonneg _
    filledDoublingGlobalDriftLipschitzSize_nonneg _

theorem norm_logPolePotentialProfileSource_le {d : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1/2)
    {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) :
    ‖logPolePotentialProfileSource hd0 hd hα1‖ ≤
      max (2*filledDoublingGlobalPotentialSize) filledDoublingGlobalPotentialLipschitzSize := by
  unfold logPolePotentialProfileSource
  exact norm_boundedLipschitzHolderSource_le hα1 _ _ _ filledDoublingGlobalPotentialSize_nonneg _
    filledDoublingGlobalPotentialLipschitzSize_nonneg _

theorem scaledNorm_logPolePhysicalDriftSource_le {d k R : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1/2)
    {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (t0 : ℝ) (hk : 0 < k) (hklo : 1/2 ≤ k)
    (hR : 0 ≤ R) (hR1 : R ≤ 1) :
    sourceScaledHolderNorm R (logPolePhysicalDriftSource hd0 hd hα1 t0 hk) ≤
      8*max (2*filledDoublingGlobalDriftSize) filledDoublingGlobalDriftLipschitzSize := by
  have hi : 1/k ≤ 2 := (div_le_iff₀ hk).mpr (by linarith)
  have hp := scaledNorm_logPolePhysicalHeight_pullback_le hα1 t0 hk hklo hR hR1
    (logPoleDriftProfileSource hd0 hd hα1)
  unfold logPolePhysicalDriftSource
  rw [sourceScaledHolderNorm_smul,abs_of_pos (one_div_pos.mpr hk)]
  calc
    _ ≤ (1/k)*(4*‖logPoleDriftProfileSource hd0 hd hα1‖) := mul_le_mul_of_nonneg_left hp (by positivity)
    _ ≤ 2*(4*‖logPoleDriftProfileSource hd0 hd hα1‖) := mul_le_mul_of_nonneg_right hi (by positivity)
    _ = 8*‖logPoleDriftProfileSource hd0 hd hα1‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (norm_logPoleDriftProfileSource_le hd0 hd hα1) (by norm_num)

theorem scaledNorm_logPolePhysicalPotentialSource_le {d k R : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1/2)
    {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (t0 : ℝ) (hk : 0 < k) (hklo : 1/2 ≤ k)
    (hR : 0 ≤ R) (hR1 : R ≤ 1) :
    sourceScaledHolderNorm R (logPolePhysicalPotentialSource hd0 hd hα1 t0 hk) ≤
      16*max (2*filledDoublingGlobalPotentialSize) filledDoublingGlobalPotentialLipschitzSize := by
  have hi : 1/k^2 ≤ 4 := (div_le_iff₀ (sq_pos_of_pos hk)).mpr (by nlinarith)
  have hp := scaledNorm_logPolePhysicalHeight_pullback_le hα1 t0 hk hklo hR hR1
    (logPolePotentialProfileSource hd0 hd hα1)
  unfold logPolePhysicalPotentialSource
  rw [sourceScaledHolderNorm_smul,abs_of_pos (one_div_pos.mpr (sq_pos_of_pos hk))]
  calc
    _ ≤ (1/k^2)*(4*‖logPolePotentialProfileSource hd0 hd hα1‖) := mul_le_mul_of_nonneg_left hp (by positivity)
    _ ≤ 4*(4*‖logPolePotentialProfileSource hd0 hd hα1‖) := mul_le_mul_of_nonneg_right hi (by positivity)
    _ = 16*‖logPolePotentialProfileSource hd0 hd hα1‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (norm_logPolePotentialProfileSource_le hd0 hd hα1) (by norm_num)

theorem norm_logPoleInverseMetricProfileSource_le {d : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1/2)
    {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (t0 : ℝ) :
    ‖logPoleInverseMetricProfileSource hd0 hd hα1 t0‖ ≤ 2*Real.exp 8 := by
  unfold logPoleInverseMetricProfileSource
  simpa only [max_self] using norm_boundedLipschitzHolderSource_le hα1
    (logPoleClippedInverseMetric hd0 hd t0) (Real.exp 8) (2*Real.exp 8)
    (Real.exp_pos _).le (logPoleClippedInverseMetric_bound hd0 hd t0) (by positivity)
    (fun x y => by simpa only [Real.dist_eq] using logPoleClippedInverseMetric_lipschitz hd0 hd t0 x y)

theorem scaledNorm_logPolePhysicalInverseMetricSource_le {d k R : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1/2)
    {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (t0 : ℝ) (hk : 0 < k) (hklo : 1/2 ≤ k)
    (hR : 0 ≤ R) (hR1 : R ≤ 1) :
    sourceScaledHolderNorm R (logPolePhysicalInverseMetricSource hd0 hd hα1 t0 hk) ≤ 8*Real.exp 8 :=
  (scaledNorm_logPolePhysicalHeight_pullback_le hα1 t0 hk hklo hR hR1 _).trans
    ((mul_le_mul_of_nonneg_left (norm_logPoleInverseMetricProfileSource_le hd0 hd hα1 t0)
      (by norm_num : (0 : ℝ) ≤ 4)).trans_eq (by ring))

end Steklov.Realization.Analytic
