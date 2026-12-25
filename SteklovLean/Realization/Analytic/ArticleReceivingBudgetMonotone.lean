module

public import SteklovLean.Realization.Analytic.ArticleHalfCentreTrueSeedTrace

@[expose] public section

/-! The explicit receiving trace budget decreases when its geometric receiver
radius grows. This lets a fixed regular-polygon gap control the exact
centre-to-centre coefficients. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck

theorem receivingHalfSeedExplicitRateConstant_receiver_antitone
    {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    {vHs vKs vKh nHs nKs nKh b₁ b₂ a : ℝ}
    (hvH : 0 ≤ vHs) (hvK : 0 ≤ vKs) (hvC : 0 ≤ vKh)
    (hnH : 0 ≤ nHs) (hnK : 0 ≤ nKs) (hnC : 0 ≤ nKh)
    (hb₁ : 0 < b₁) (hb₁₂ : b₁ ≤ b₂) (ha : 0 ≤ a) :
    receivingHalfSeedExplicitRateConstant α vHs vKs vKh nHs nKs nKh b₂ a ≤
      receivingHalfSeedExplicitRateConstant α vHs vKs vKh nHs nKs nKh b₁ a := by
  have hb₂ : 0 < b₂ := hb₁.trans_le hb₁₂
  have hP : 0 ≤ poissonC2HolderConstant α :=
    (norm_nonneg _).trans (norm_poissonC2HolderCLM_le hα hα1)
  have hG : holeSeedGradientBound α 1 b₂ 1 ≤ holeSeedGradientBound α 1 b₁ 1 :=
    holeSeedGradientBound_radius_le hα (by norm_num) hb₁ hb₁₂ (by norm_num)
  have hV : holeExteriorSeedValueBound α 1 b₂ 1 ≤ holeExteriorSeedValueBound α 1 b₁ 1 := by
    have hc := filledRadialCutoffBound_nonneg 0
    have hProj : 0 ≤ firstHolderProjectionConstant α := by
      unfold firstHolderProjectionConstant
      positivity
    have hrecip : 12 * (1 : ℝ) / b₂ ≤ 12 * 1 / b₁ :=
      div_le_div_of_nonneg_left (by norm_num) hb₁ hb₁₂
    unfold holeExteriorSeedValueBound
    gcongr
  have hc₁ : 0 < min b₁ (1 / 2 : ℝ) := lt_min hb₁ (by norm_num)
  have hc₁₂ : min b₁ (1 / 2 : ℝ) ≤ min b₂ (1 / 2 : ℝ) :=
    min_le_min hb₁₂ le_rfl
  have hden : (min b₁ (1 / 2 : ℝ)) ^ (α : ℝ) * (min b₁ (1 / 2 : ℝ)) ^ 3 ≤
      (min b₂ (1 / 2 : ℝ)) ^ (α : ℝ) * (min b₂ (1 / 2 : ℝ)) ^ 3 := by
    gcongr
  have hrecipDen :
      1 / ((min b₂ (1 / 2 : ℝ)) ^ (α : ℝ) * (min b₂ (1 / 2 : ℝ)) ^ 3) ≤
      1 / ((min b₁ (1 / 2 : ℝ)) ^ (α : ℝ) * (min b₁ (1 / 2 : ℝ)) ^ 3) :=
    one_div_le_one_div_of_le (by positivity) hden
  have hrecipCube : 1 / b₂ ^ 3 ≤ 1 / b₁ ^ 3 := by
    apply one_div_le_one_div_of_le (by positivity)
    gcongr
  have hValueBudget :
      receivingHalfSeedValueC2BudgetWith α vHs vKs vKh 1 b₂ a 1 ≤
        receivingHalfSeedValueC2BudgetWith α vHs vKs vKh 1 b₁ a 1 := by
    unfold receivingHalfSeedValueC2BudgetWith
    dsimp only
    have hC :
        vKh * (1 + Real.pi ^ (α : ℝ)) * poissonC2HolderConstant α * 1 * 1 /
            (min b₂ (1 / 2 : ℝ)) ^ (α : ℝ) / (min b₂ (1 / 2 : ℝ)) ^ 3 ≤
          vKh * (1 + Real.pi ^ (α : ℝ)) * poissonC2HolderConstant α * 1 * 1 /
            (min b₁ (1 / 2 : ℝ)) ^ (α : ℝ) / (min b₁ (1 / 2 : ℝ)) ^ 3 := by
      have hnum : 0 ≤ vKh * (1 + Real.pi ^ (α : ℝ)) * poissonC2HolderConstant α * 1 * 1 := by positivity
      have hden' :
          0 < (min b₁ (1 / 2 : ℝ)) ^ (α : ℝ) * (min b₁ (1 / 2 : ℝ)) ^ 3 := by positivity
      calc
        _ = (vKh * (1 + Real.pi ^ (α : ℝ)) * poissonC2HolderConstant α * 1 * 1) /
            ((min b₂ (1 / 2 : ℝ)) ^ (α : ℝ) * (min b₂ (1 / 2 : ℝ)) ^ 3) := by ring
        _ ≤ _ := div_le_div_of_nonneg_left hnum hden' hden
        _ = _ := by ring
    have hM :
        vKs * (1 + 1 / b₂ ^ 3) * (poissonC2HolderConstant α * 1 * 1) ≤
          vKs * (1 + 1 / b₁ ^ 3) * (poissonC2HolderConstant α * 1 * 1) := by
      have hbase : 0 ≤ poissonC2HolderConstant α * 1 * 1 := by positivity
      gcongr
    have hH :
        4 * (vHs * (1 + 1 / b₂ ^ 3) * (poissonC2HolderConstant α * 1 * 1)) ≤
          4 * (vHs * (1 + 1 / b₁ ^ 3) * (poissonC2HolderConstant α * 1 * 1)) := by
      have hbase : 0 ≤ poissonC2HolderConstant α * 1 * 1 := by positivity
      gcongr
    gcongr
  have hConormalBudget :
      receivingHalfSeedConormalC1BudgetWith α nHs nKs nKh 1 b₂ a 1 1 ≤
        receivingHalfSeedConormalC1BudgetWith α nHs nKs nKh 1 b₁ a 1 1 := by
    unfold receivingHalfSeedConormalC1BudgetWith
    dsimp only
    have hC :
        nKh * (1 + Real.pi ^ (α : ℝ)) * poissonC2HolderConstant α * 1 * 1 /
            (min b₂ (1 / 2 : ℝ)) ^ (α : ℝ) / (min b₂ (1 / 2 : ℝ)) ^ 3 ≤
          nKh * (1 + Real.pi ^ (α : ℝ)) * poissonC2HolderConstant α * 1 * 1 /
            (min b₁ (1 / 2 : ℝ)) ^ (α : ℝ) / (min b₁ (1 / 2 : ℝ)) ^ 3 := by
      have hnum : 0 ≤ nKh * (1 + Real.pi ^ (α : ℝ)) * poissonC2HolderConstant α * 1 * 1 := by positivity
      have hden' :
          0 < (min b₁ (1 / 2 : ℝ)) ^ (α : ℝ) * (min b₁ (1 / 2 : ℝ)) ^ 3 := by positivity
      calc
        _ = (nKh * (1 + Real.pi ^ (α : ℝ)) * poissonC2HolderConstant α * 1 * 1) /
            ((min b₂ (1 / 2 : ℝ)) ^ (α : ℝ) * (min b₂ (1 / 2 : ℝ)) ^ 3) := by ring
        _ ≤ _ := div_le_div_of_nonneg_left hnum hden' hden
        _ = _ := by ring
    have hM :
        nKs * (1 + 1 / b₂ ^ 3) * (poissonC2HolderConstant α * 1 * 1) ≤
          nKs * (1 + 1 / b₁ ^ 3) * (poissonC2HolderConstant α * 1 * 1) := by
      have hbase : 0 ≤ poissonC2HolderConstant α * 1 * 1 := by positivity
      gcongr
    have hH :
        4 * (nHs * (1 + 1 / b₂ ^ 3) * (poissonC2HolderConstant α * 1 * 1)) ≤
          4 * (nHs * (1 + 1 / b₁ ^ 3) * (poissonC2HolderConstant α * 1 * 1)) := by
      have hbase : 0 ≤ poissonC2HolderConstant α * 1 * 1 := by positivity
      gcongr
    have hG' : holeSeedGradientBound α 1 b₂ 1 ≤ holeSeedGradientBound α 1 b₁ 1 := hG
    have hρ : 0 ≤ a * 1 := by positivity
    gcongr
  unfold receivingHalfSeedExplicitRateConstant
  exact add_le_add hValueBudget hConormalBudget

theorem articleBoundaryReceivingPolynomialConstant_receiver_antitone
    {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    {δ b₁ b₂ : ℝ} (_hδ : 0 < δ) (_hδ1 : δ < 1)
    (hb₁ : 0 < b₁) (hb₁₂ : b₁ ≤ b₂) :
    articleBoundaryReceivingPolynomialConstant α δ b₂ ≤
      articleBoundaryReceivingPolynomialConstant α δ b₁ := by
  have hseed := receivingHalfSeedExplicitRateConstant_receiver_antitone hα hα1
    (vHs:=receivingHalfValueHs) (vKs:=receivingHalfValueKs)
    (vKh:=receivingHalfValueKh) (nHs:=receivingHalfConormalHs)
    (nKs:=receivingHalfConormalKs) (nKh:=receivingHalfConormalKh)
    (b₁:=b₁) (b₂:=b₂) (a:=1)
    receivingHalfValueHs_nonneg receivingHalfValueKs_nonneg receivingHalfValueKh_nonneg
    receivingHalfConormalHs_nonneg receivingHalfConormalKs_nonneg
    receivingHalfConormalKh_nonneg hb₁ hb₁₂ (by norm_num)
  have hE : 0 ≤ halfNeumannC2ExtensionConstant := by
    unfold halfNeumannC2ExtensionConstant
    positivity
  unfold articleBoundaryReceivingPolynomialConstant
  exact mul_le_mul_of_nonneg_left
    (add_le_add hseed le_rfl) hE

end Steklov.Realization.Analytic
