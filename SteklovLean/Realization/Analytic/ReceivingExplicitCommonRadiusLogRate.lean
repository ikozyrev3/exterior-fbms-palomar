module

public import SteklovLean.Realization.Analytic.HoleGlobalNativeStripLogRate
public import SteklovLean.Realization.Analytic.ReceivingCommonRadiusBudgetSmallness
public import SteklovLean.Realization.Analytic.ReceivingSeedExplicitRadiusRate

@[expose] public section

/-! Explicit dependence on receiving geometry in the full trace rate.
The six universal analytic constants remain the previously proved constants;
no new compactness-selected constant depending on a,b is used. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck

def receivingHalfExplicitTraceLogRateConstant (α : ℝ≥0) (δ L d t b a : ℝ) : ℝ :=
  halfNeumannC2ExtensionConstant*(
    receivingHalfSeedExplicitRateConstant α
      receivingHalfValueHs receivingHalfValueKs receivingHalfValueKh
      receivingHalfConormalHs receivingHalfConormalKs receivingHalfConormalKh b a+
    receivingValueConormalTraceFactor*1024*
      holeGlobalNativeStripLogRateConstant α δ L d t (filledDoublingA d+2) 1)

theorem receivingHalfExplicitTraceLogRateConstant_nonneg
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (δ L d t : ℝ) {b a : ℝ} (hb : 0≤b) (ha : 0≤a) :
    0≤receivingHalfExplicitTraceLogRateConstant α δ L d t b a := by
  have hseed := receivingHalfSeedExplicitRateConstant_nonneg hα hα1
    receivingHalfValueHs_nonneg receivingHalfValueKs_nonneg receivingHalfValueKh_nonneg
    receivingHalfConormalHs_nonneg receivingHalfConormalKs_nonneg receivingHalfConormalKh_nonneg hb ha
  have hp := holeGlobalNativeStripLogRateConstant_nonneg α δ L d t (filledDoublingA d+2) 1
  unfold receivingHalfExplicitTraceLogRateConstant
  have hE : 0≤halfNeumannC2ExtensionConstant := by unfold halfNeumannC2ExtensionConstant; positivity
  have hF : 0≤receivingValueConormalTraceFactor := by unfold receivingValueConormalTraceFactor; positivity
  positivity

theorem receivingHalfCommonRadiusTraceCoefficient_le_explicit_log_rate
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (δ L d t : ℝ) {b a R : ℝ} (hb : 0≤b) (ha : 0≤a) (hR : 0≤R) (hR1 : R≤1) :
    receivingHalfCommonRadiusTraceCoefficient α δ L d t b a R≤
      receivingHalfExplicitTraceLogRateConstant α δ L d t b a*R*(1+|Real.log R|)^2 := by
  let M := receivingHalfSeedExplicitRateConstant α
    receivingHalfValueHs receivingHalfValueKs receivingHalfValueKh
    receivingHalfConormalHs receivingHalfConormalKs receivingHalfConormalKh b a
  have hM : 0≤M := receivingHalfSeedExplicitRateConstant_nonneg hα hα1
    receivingHalfValueHs_nonneg receivingHalfValueKs_nonneg receivingHalfValueKh_nonneg
    receivingHalfConormalHs_nonneg receivingHalfConormalKs_nonneg receivingHalfConormalKh_nonneg hb ha
  have hs := receivingHalfSeed_common_radius_le_explicit_rate hα hα1
    receivingHalfValueHs_nonneg receivingHalfValueKs_nonneg receivingHalfValueKh_nonneg
    receivingHalfConormalHs_nonneg receivingHalfConormalKs_nonneg receivingHalfConormalKh_nonneg hb ha hR hR1
  let P := holeGlobalNativeStripLogRateConstant α δ L d t (filledDoublingA d+2) 1
  have hE : 0≤halfNeumannC2ExtensionConstant := by unfold halfNeumannC2ExtensionConstant; positivity
  have hF : 0≤receivingValueConormalTraceFactor := by unfold receivingValueConormalTraceFactor; positivity
  let T := (1+|Real.log R|)^2
  have hT : 1≤T := by dsimp only [T]; nlinarith [abs_nonneg (Real.log R),sq_nonneg |Real.log R|]
  have hmr : M*R≤M*R*T := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hT (mul_nonneg hM hR)
  have hp : |holeGlobalNativeStripPatchBound α δ L d t (filledDoublingA d+2) R 1|≤P*R*T :=
    abs_holeGlobalNativeStripPatchBound_le_log_rate α δ L d t (filledDoublingA d+2) R 1 hR
  unfold receivingHalfCommonRadiusTraceCoefficient
  calc
    _ ≤ halfNeumannC2ExtensionConstant*(M*R*T+receivingValueConormalTraceFactor*(1024*(P*R*T))) :=
      mul_le_mul_of_nonneg_left (add_le_add (hs.trans hmr)
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (by norm_num)) hF)) hE
    _ = _ := by unfold receivingHalfExplicitTraceLogRateConstant; dsimp only [M,P,T]; ring

end Steklov.Realization.Analytic
