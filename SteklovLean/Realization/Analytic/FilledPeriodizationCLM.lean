module

public import SteklovLean.Realization.Analytic.FilledPeriodizationLinearity
public import SteklovLean.Realization.Analytic.Holder.ScaledSourceNormComparison

@[expose] public section

/-! A complete fixed-cutoff source space and bounded genuine periodization.
The target uses the cylinder product metric. The bound is for fixed geometry. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set

def compactFourSourceSubmodule (α : ℝ≥0) : Submodule ℝ (Source ℂ α) where
  carrier := {q | ∀ z, 4≤‖z‖ → values q z=0}
  zero_mem' := by intro z hz; rfl
  add_mem' := by intro q r hq hr z hz; change values q z+values r z=0; rw [hq z hz,hr z hz,add_zero]
  smul_mem' := by intro c q hq z hz; change c*values q z=0; rw [hq z hz,mul_zero]


abbrev CompactFourSource (α : ℝ≥0) := compactFourSourceSubmodule α


section
variable {d : ℝ} {α : ℝ≥0} (hd0 : FilledRange d) (hd : d≤1/2)
    (t : Ici (filledDoublingA d)) (θ0 : ℝ)

def filledPeriodizationScale : ℝ := 1/(1+2*filledDoublingScale d t.val)

include hd0 hd in
theorem filledPeriodizationScale_pos : 0<filledPeriodizationScale t := by
  unfold filledPeriodizationScale
  exact one_div_pos.mpr (by linarith [filledDoublingScale_pos hd0 hd t.property])

theorem filledPeriodizedHolderSource_norm_le (q : CompactFourSource α) :
    ‖filledPeriodizedHolderSource hd0 hd t θ0 q.val q.property‖≤
      (24/(filledPeriodizationScale t)^(α : ℝ))*‖q‖ := by
  let T := filledPeriodizationScale t
  have hk := filledDoublingScale_pos hd0 hd t.property
  have hT : 0<T := filledPeriodizationScale_pos hd0 hd t
  have hT1 : T≤1 := by
    dsimp [T,filledPeriodizationScale]
    apply (div_le_one (by linarith)).mpr
    linarith
  have hTk : T*(2*filledDoublingScale d t.val)≤1 := by
    dsimp [T,filledPeriodizationScale]
    rw [one_div_mul_eq_div]
    apply (div_le_one (by linarith)).mpr
    linarith
  have hs : sourceScaledHolderNorm 1 q.val≤2*‖q‖ := by
    rw [sourceScaledHolderNorm_eq,Real.one_rpow,one_mul]
    change ‖values q.val‖+‖quotient q.val‖≤2*‖q.val‖
    rw [norm_source_eq]
    linarith [le_max_left ‖values q.val‖ ‖quotient q.val‖,
      le_max_right ‖values q.val‖ ‖quotient q.val‖]
  have hp := scaledNorm_filledPeriodizedHolderSource_le hd0 hd t θ0 q.val q.property
    (R := 1) (by norm_num) le_rfl hT.le hTk
  have hn := norm_source_le_of_scaled_bound hT le_rfl hT1 _ hp
  calc
    _ ≤ (12*sourceScaledHolderNorm 1 q.val)/T^(α : ℝ) := hn
    _ ≤ (12*(2*‖q‖))/T^(α : ℝ) := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs (by norm_num)) (Real.rpow_nonneg hT.le _)
    _ = _ := by dsimp only [T]; ring

def filledPeriodizationLinearMap : CompactFourSource α →ₗ[ℝ]
    Source (FilledCylinder (filledDoublingA d)) α where
  toFun q := filledPeriodizedHolderSource hd0 hd t θ0 q.val q.property
  map_add' q r := filledPeriodizedHolderSource_add hd0 hd t θ0 q.val r.val q.property r.property (q+r).property
  map_smul' c q := filledPeriodizedHolderSource_smul hd0 hd t θ0 c q.val q.property (c • q).property

def filledPeriodizationCLM : CompactFourSource α →L[ℝ]
    Source (FilledCylinder (filledDoublingA d)) α :=
  (filledPeriodizationLinearMap hd0 hd t θ0).mkContinuous
    (24/(filledPeriodizationScale t)^(α : ℝ)) (filledPeriodizedHolderSource_norm_le hd0 hd t θ0)


end
end Steklov.Realization.Analytic
