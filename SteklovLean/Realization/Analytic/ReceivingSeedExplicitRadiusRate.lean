module

public import SteklovLean.Realization.Analytic.ReceivingSeedRadiusFactor

@[expose] public section

/-! Explicit seed rate constants: monotonicity in receiving radius replaces
compactness. Unit source radius is a numeric normalization only. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck

theorem receivingHalfSeedValueC2BudgetWith_receiving_mono
    {α : ℝ≥0} {Hs Ks Kh R b ρ σ m : ℝ}
    (hHs : 0≤Hs) (hKs : 0≤Ks) (hKh : 0≤Kh)
    (hP : 0≤poissonC2HolderConstant α) (hG : 0≤holeSeedGradientBound α R b m)
    (hR : 0≤R) (hb : 0≤b) (hm : 0≤m) (hρ : 0≤ρ) (hρσ : ρ≤σ) :
    receivingHalfSeedValueC2BudgetWith α Hs Ks Kh R b ρ m≤
      receivingHalfSeedValueC2BudgetWith α Hs Ks Kh R b σ m := by
  have hc : 0≤min b (1/2 : ℝ) := le_min hb (by norm_num)
  have hα : 0≤(α : ℝ) := α.coe_nonneg
  have hσ : 0≤σ := hρ.trans hρσ
  unfold receivingHalfSeedValueC2BudgetWith
  dsimp only
  gcongr <;> positivity

theorem receivingHalfSeedConormalC1BudgetWith_receiving_mono
    {α : ℝ≥0} {Hs Ks Kh R b a S T m : ℝ}
    (hHs : 0≤Hs) (hKs : 0≤Ks) (hKh : 0≤Kh)
    (hP : 0≤poissonC2HolderConstant α) (hG : 0≤holeSeedGradientBound α R b m)
    (hR : 0≤R) (hb : 0≤b) (hm : 0≤m) (ha : 0≤a) (hS : 0≤S) (hST : S≤T) :
    receivingHalfSeedConormalC1BudgetWith α Hs Ks Kh R b a S m≤
      receivingHalfSeedConormalC1BudgetWith α Hs Ks Kh R b a T m := by
  have hc : 0≤min b (1/2 : ℝ) := le_min hb (by norm_num)
  have hα : 0≤(α : ℝ) := α.coe_nonneg
  have hT : 0≤T := hS.trans hST
  unfold receivingHalfSeedConormalC1BudgetWith
  dsimp only
  gcongr <;> positivity

/-- Explicit unit-radius numeric budget; no geometric construction at radius one. -/
def receivingHalfSeedExplicitRateConstant (α : ℝ≥0)
    (vHs vKs vKh nHs nKs nKh b a : ℝ) : ℝ :=
  receivingHalfSeedValueC2BudgetWith α vHs vKs vKh 1 b a 1+
    receivingHalfSeedConormalC1BudgetWith α nHs nKs nKh 1 b a 1 1

theorem receivingHalfSeed_common_radius_le_explicit_rate
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    {vHs vKs vKh nHs nKs nKh b a R : ℝ}
    (hvH : 0≤vHs) (hvK : 0≤vKs) (hvC : 0≤vKh)
    (hnH : 0≤nHs) (hnK : 0≤nKs) (hnC : 0≤nKh)
    (hb : 0≤b) (ha : 0≤a) (hR : 0≤R) (hR1 : R≤1) :
    receivingHalfSeedValueC2BudgetWith α vHs vKs vKh R b (a*R) 1+
      receivingHalfSeedConormalC1BudgetWith α nHs nKs nKh R b a R 1≤
    receivingHalfSeedExplicitRateConstant α vHs vKs vKh nHs nKs nKh b a*R := by
  have hP : 0≤poissonC2HolderConstant α :=
    (norm_nonneg _).trans (norm_poissonC2HolderCLM_le hα hα1)
  have hc0 := filledRadialCutoffBound_nonneg 0
  have hc1 := filledRadialCutoffBound_nonneg 1
  have hf : 0≤firstHolderProjectionConstant α := by unfold firstHolderProjectionConstant; positivity
  have hq : 0≤poissonNormalHolderConstant α :=
    mul_nonneg (conjugateHolderNormConstant_nonneg hα) hf
  have hG : 0≤holeSeedGradientBound α 1 b 1 := by unfold holeSeedGradientBound; positivity
  have hv := receivingHalfSeedValueC2BudgetWith_receiving_mono hvH hvK hvC hP hG
    (by norm_num) hb (by norm_num) (mul_nonneg ha hR) (mul_le_of_le_one_right ha hR1)
  have hn := receivingHalfSeedConormalC1BudgetWith_receiving_mono hnH hnK hnC hP hG
    (by norm_num) hb (by norm_num) ha hR hR1
  rw [receivingHalfSeedValueC2BudgetWith_radius_scale _ _ _ _ _ _ _ _ hR,
    receivingHalfSeedConormalC1BudgetWith_radius_scale _ _ _ _ _ _ _ _ _ hR,← mul_add]
  exact (mul_le_mul_of_nonneg_left (add_le_add hv hn) hR).trans_eq (mul_comm _ _)

theorem receivingHalfSeedExplicitRateConstant_nonneg
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    {vHs vKs vKh nHs nKs nKh b a : ℝ}
    (hvH : 0≤vHs) (hvK : 0≤vKs) (hvC : 0≤vKh)
    (hnH : 0≤nHs) (hnK : 0≤nKs) (hnC : 0≤nKh) (hb : 0≤b) (ha : 0≤a) :
    0≤receivingHalfSeedExplicitRateConstant α vHs vKs vKh nHs nKs nKh b a := by
  have hP : 0≤poissonC2HolderConstant α :=
    (norm_nonneg _).trans (norm_poissonC2HolderCLM_le hα hα1)
  have hc0 := filledRadialCutoffBound_nonneg 0
  have hc1 := filledRadialCutoffBound_nonneg 1
  have hf : 0≤firstHolderProjectionConstant α := by unfold firstHolderProjectionConstant; positivity
  have hq : 0≤poissonNormalHolderConstant α :=
    mul_nonneg (conjugateHolderNormConstant_nonneg hα) hf
  have hc : 0≤min b (1/2 : ℝ) := le_min hb (by norm_num)
  unfold receivingHalfSeedExplicitRateConstant receivingHalfSeedValueC2BudgetWith
    receivingHalfSeedConormalC1BudgetWith holeSeedGradientBound holeExteriorSeedValueBound
  positivity

end Steklov.Realization.Analytic
