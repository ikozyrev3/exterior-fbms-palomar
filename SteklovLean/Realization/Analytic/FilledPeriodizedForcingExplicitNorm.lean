module

public import SteklovLean.Realization.Analytic.FilledForcingWeightMultiplier
public import SteklovLean.Realization.Analytic.Holder.ScaledSourceNormComparison

@[expose] public section

/-! The previously unspecified forcing norm constant is now explicit. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set

theorem filledPeriodizedCylinderForcing_explicit_norm_bound {d δ R : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (hδ : 0≤δ) (hα1 : (α : ℝ)≤1)
    (t0 : Ici (filledDoublingA d)) (θ0 : ℝ) (hR : 0<R) (hR1 : R≤1)
    (q : Source ℂ α) (hq : ∀ z, 4≤‖z‖ → values q z=0)
    (G : FilledCylinderSource (filledDoublingA d) α)
    (hG : ∀ p, values G p=Real.exp (δ*p.1.val)*filledNativeToCylinderFactor d p.1.val*
      filledPhysicalPeriodizedForcing t0 θ0 q p) :
    ‖G‖≤(24*filledForcingMultiplierNormBound δ (t0.val+8))*sourceScaledHolderNorm R q/
      (R/(2*filledDoublingScale d t0.val))^(α : ℝ) := by
  obtain ⟨w,hw,hwn⟩ := exists_filledForcingWeightMultiplier_norm_bound hd0 hd hδ hα1 t0
  let k := filledDoublingScale d t0.val
  let ρ := R/(2*k)
  let F := filledPeriodizedHolderSource hd0 hd t0 θ0 q hq
  have hk : 0<k := filledDoublingScale_pos hd0 hd t0.property
  have hk1 : 1≤2*k := by
    have hl := (filledDoublingC_lower hd).trans (filledDoublingScale_lower hd0 hd t0.property)
    linarith
  have hρ : 0<ρ := div_pos hR (by positivity : 0<2*k)
  have hρ1 : ρ≤1 := (div_le_self hR.le hk1).trans hR1
  have hρR : ρ*(2*k)≤R := by dsimp only [ρ]; rw [div_mul_cancel₀ _ (by positivity : 2*k≠0)]
  have hF := norm_source_le_of_scaled_bound hρ le_rfl hρ1 F
    (scaledNorm_filledPeriodizedHolderSource_le hd0 hd t0 θ0 q hq hR.le hR1 hρ.le hρR)
  have he : G=sourceProduct w F := by
    apply source_ext
    intro p
    rw [hG p,sourceProduct_values,hw,values_filledPeriodizedHolderSource]
    by_cases hp : p.1.val≤t0.val+8
    · rw [min_eq_left hp]
      rfl
    · rw [filledPhysicalPeriodizedForcing_zero_far hd0 hd t0 θ0 q hq p (le_of_lt (lt_of_not_ge hp))]
      simp
  have hS : 0≤sourceScaledHolderNorm R q := by rw [sourceScaledHolderNorm_eq]; positivity
  rw [he]
  calc
    _ ≤ 2*‖w‖*‖F‖ := norm_sourceProduct_le w F
    _ ≤ 2*‖w‖*(12*sourceScaledHolderNorm R q/ρ^(α : ℝ)) :=
      mul_le_mul_of_nonneg_left hF (by positivity)
    _ = (24*‖w‖)*sourceScaledHolderNorm R q/ρ^(α : ℝ) := by ring
    _ ≤ (24*filledForcingMultiplierNormBound δ (t0.val+8))*sourceScaledHolderNorm R q/ρ^(α : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwn (by norm_num : (0 : ℝ)≤24)) hS)
        (Real.rpow_nonneg hρ.le _)

end Steklov.Realization.Analytic
