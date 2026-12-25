module

public import SteklovLean.Realization.Analytic.HoleGlobalCutoffResidualBound
public import SteklovLean.RegularEndGraph

@[expose] public section

/-! Uniform O(R) bound in the actual CircleC2Jet norm of the boundary data. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck

theorem holeJointFullCutoffBoundValue_data_envelope (α : ℝ≥0) {v n a v0 n0 a0 m b c d : ℝ}
    (hm : 0≤m) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d)
    (hv : v≤v0*m) (hn : n≤n0*m) (ha : a≤a0*m) :
    holeJointFullCutoffBoundValue α 1 1 v n a b c d≤
      m*holeJointFullCutoffBoundValue α 1 1 v0 n0 a0 b c d := by
  have hK := holeJointCutoffResidualConstant_nonneg α
  have hW := weightedPoissonJointConstant_nonneg α
  have hC0 := holeDyadicCutoffConstant_nonneg 0
  have hC1 := holeDyadicCutoffConstant_nonneg 1
  have h : holeJointFullCutoffBoundValue α 1 1 v n a b c d≤
      holeJointFullCutoffBoundValue α 1 1 (v0*m) (n0*m) (a0*m) b c d := by
    unfold holeJointFullCutoffBoundValue
    gcongr
  exact h.trans_eq (by unfold holeJointFullCutoffBoundValue; ring)

def holeGlobalCutoffResidualConstant (α : ℝ≥0) : ℝ :=
  (1+Real.pi^(α : ℝ))*holeJointFullCutoffBoundValue α 1 1
    (firstHolderProjectionConstant α) (poissonNormalHolderConstant α) (firstHolderProjectionConstant α)
    (8*max (2*filledDoublingGlobalDriftSize) (6*filledDoublingGlobalDriftLipschitzSize))
    (8*max (2*filledDoublingGlobalDriftSize) (6*filledDoublingGlobalDriftLipschitzSize))
    (4*max (2*filledDoublingGlobalPotentialSize) (6*filledDoublingGlobalPotentialLipschitzSize))

theorem holeGlobalCutoffResidualDataBound_le {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (f : CircleC2Jet α) :
    holeGlobalCutoffResidualDataBound hα hα1 f≤holeGlobalCutoffResidualConstant α*‖f‖ := by
  have hn : ‖(poissonNormalHolderCLM hα hα1 f).val.1‖≤poissonNormalHolderConstant α*‖f‖ :=
    (norm_fst_le (poissonNormalHolderCLM hα hα1 f).val).trans
      (((poissonNormalHolderCLM hα hα1).le_opNorm f).trans
        (mul_le_mul_of_nonneg_right (norm_poissonNormalHolderCLM_le hα hα1) (norm_nonneg f)))
  have hb : 0≤8*max (2*filledDoublingGlobalDriftSize) (6*filledDoublingGlobalDriftLipschitzSize) := by
    have h := filledDoublingGlobalDriftSize_nonneg
    positivity
  have hd : 0≤4*max (2*filledDoublingGlobalPotentialSize) (6*filledDoublingGlobalPotentialLipschitzSize) := by
    have h := filledDoublingGlobalPotentialSize_nonneg
    positivity
  have he := holeJointFullCutoffBoundValue_data_envelope α (norm_nonneg f) hb hb hd
    (norm_circleC2ValueHolderSource_le hα1.le f) hn (norm_circleC2FirstHolderSource_le hα1.le f)
  have h := mul_le_mul_of_nonneg_left he (by positivity : 0≤1+Real.pi^(α : ℝ))
  rw [mul_left_comm (1+Real.pi^(α : ℝ)) ‖f‖] at h
  exact h.trans_eq (mul_comm _ _)

theorem holeGlobalPhysicalCutoffResidualSource_operator_norm_le {d R s : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (t : Set.Ici (filledDoublingA d)) (hR : 0<R) (hs : R≤s) (hs1 : s≤1)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0) :
    sourceScaledHolderNorm s (holeGlobalPhysicalCutoffResidualSource hd0 hd t hR hs hα hα1 f hf)≤
      holeGlobalCutoffResidualConstant α*R*‖f‖ := by
  have h := (holeGlobalPhysicalCutoffResidualSource_scaled_norm_le hd0 hd t hR hs hs1 hα hα1 f hf).trans
    (mul_le_mul_of_nonneg_left (holeGlobalCutoffResidualDataBound_le hα hα1 f) hR.le)
  exact h.trans_eq (by ring)

theorem holeGlobalCutoffResidualConstant_nonneg {α : ℝ≥0} (hα : 0<(α : ℝ)) :
    0≤holeGlobalCutoffResidualConstant α := by
  have hK := holeJointCutoffResidualConstant_nonneg α
  have hW := weightedPoissonJointConstant_nonneg α
  have hC0 := holeDyadicCutoffConstant_nonneg 0
  have hC1 := holeDyadicCutoffConstant_nonneg 1
  have hP := firstHolderProjectionConstant_nonneg α
  have hN : 0≤poissonNormalHolderConstant α :=
    mul_nonneg (conjugateHolderNormConstant_nonneg hα) hP
  have hb := filledDoublingGlobalDriftSize_nonneg
  have hd := filledDoublingGlobalPotentialSize_nonneg
  unfold holeGlobalCutoffResidualConstant holeJointFullCutoffBoundValue
  positivity

end Steklov.Realization.Analytic
