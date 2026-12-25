module

public import SteklovLean.Realization.Analytic.HoleGlobalNativeStripPatchBound
public import SteklovLean.Realization.Analytic.ReceivingHalfSeedBudgetScaling

@[expose] public section

/-! Actual common-cut-radius trace coefficient tends to zero for FIXED
geometry. Both source and receiver radii shrink together, s=R. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Filter


def receivingHalfCommonRadiusTraceCoefficient (α : ℝ≥0) (δ L d t b a R : ℝ) : ℝ :=
  halfNeumannC2ExtensionConstant*(
    receivingHalfSeedValueC2BudgetWith α receivingHalfValueHs receivingHalfValueKs receivingHalfValueKh R b (a*R) 1+
    receivingHalfSeedConormalC1BudgetWith α receivingHalfConormalHs receivingHalfConormalKs receivingHalfConormalKh R b a R 1+
    receivingValueConormalTraceFactor*(1024*|holeGlobalNativeStripPatchBound α δ L d t (filledDoublingA d+2) R 1|))


theorem receivingHalfCommonRadiusTraceBudget_scale (α : ℝ≥0) (δ L d t b a R : ℝ)
    (F : HalfMeanZeroC2Jet α) :
    let m := halfNeumannC2ExtensionConstant*‖F‖
    receivingHalfSeedValueC2BudgetWith α receivingHalfValueHs receivingHalfValueKs receivingHalfValueKh R b (a*R) m+
      receivingHalfSeedConormalC1BudgetWith α receivingHalfConormalHs receivingHalfConormalKs receivingHalfConormalKh R b a R m+
      receivingValueConormalTraceFactor*(1024*(m*|holeGlobalNativeStripPatchBound α δ L d t (filledDoublingA d+2) R 1|))=
      receivingHalfCommonRadiusTraceCoefficient α δ L d t b a R*‖F‖ := by
  intro m
  have hm : 0≤m := by dsimp only [m]; unfold halfNeumannC2ExtensionConstant; positivity
  have hs := receivingHalfSeedBudgets_pair_data_scale α receivingHalfValueHs receivingHalfValueKs receivingHalfValueKh
    receivingHalfConormalHs receivingHalfConormalKs receivingHalfConormalKh R b a R m
    receivingValueConormalTraceFactor |holeGlobalNativeStripPatchBound α δ L d t (filledDoublingA d+2) R 1| hm
  refine hs.trans ?_
  exact mul_right_comm _ _ _


end Steklov.Realization.Analytic
