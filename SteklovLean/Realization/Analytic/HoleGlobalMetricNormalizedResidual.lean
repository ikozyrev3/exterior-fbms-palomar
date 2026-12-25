module

public import SteklovLean.Realization.Analytic.FilledDoublingCentreInverseMetricSource
public import SteklovLean.Realization.Analytic.Holder.SourceScaledProduct
public import SteklovLean.Realization.Analytic.HoleGlobalCutoffResidualOperatorBound

@[expose] public section

/-! The inverse genuine metric multiplier normalizes the full global residual
without changing its O(R) estimate in the boundary-data norm. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck MeasureTheory Set
local instance localInstance_41a8b87e_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem filledDoublingPhysicalDyadicRatio_le_two {d s : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (t : Ici (filledDoublingA d)) (hs1 : s≤1) : s/filledDoublingScale d t.val≤2 := by
  apply (div_le_iff₀ (filledDoublingScale_pos hd0 hd t.property)).mpr
  have hk := (filledDoublingC_lower hd).trans (filledDoublingScale_lower hd0 hd t.property)
  linarith

def holeGlobalMetricNormalizedResidualSource {d R s : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (t : Ici (filledDoublingA d)) (hR : 0<R) (hs : R≤s) (hs1 : s≤1)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0) : Source (HolePhysicalAnnulus s) α :=
  sourceProduct
    (holePhysicalSource (hR.trans_le hs) (filledDoublingCentreInverseMetricSource hd0 hd
      (div_nonneg (hR.trans_le hs).le (filledDoublingScale_pos hd0 hd t.property).le)
      (filledDoublingPhysicalDyadicRatio_le_two hd0 hd t hs1) t.val hα1.le))
    (holeGlobalPhysicalCutoffResidualSource hd0 hd t hR hs hα hα1 f hf)

def holeGlobalMetricResidualConstant (α : ℝ≥0) : ℝ :=
  ((1+Real.pi^(α : ℝ))*(12*Real.exp 8))*holeGlobalCutoffResidualConstant α

theorem holeGlobalMetricResidualConstant_nonneg {α : ℝ≥0} (hα : 0<(α : ℝ)) :
    0≤holeGlobalMetricResidualConstant α := by
  have h := holeGlobalCutoffResidualConstant_nonneg hα
  unfold holeGlobalMetricResidualConstant
  positivity

theorem holeGlobalMetricNormalizedResidualSource_scaled_norm_le {d R s : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (t : Ici (filledDoublingA d)) (hR : 0<R) (hs : R≤s) (hs1 : s≤1)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0) :
    sourceScaledHolderNorm s (holeGlobalMetricNormalizedResidualSource hd0 hd t hR hs hs1 hα hα1 f hf)≤
      holeGlobalMetricResidualConstant α*R*‖f‖ := by
  have hs0 := hR.trans_le hs
  have hm := filledDoublingCentreInverseMetricSource_physical_norm_le hd0 hd
    (div_nonneg hs0.le (filledDoublingScale_pos hd0 hd t.property).le)
    (filledDoublingPhysicalDyadicRatio_le_two hd0 hd t hs1) t.val hs0 hα1.le
  have hr := holeGlobalPhysicalCutoffResidualSource_operator_norm_le hd0 hd t hR hs hs1 hα hα1 f hf
  have hr0 : 0≤sourceScaledHolderNorm s (holeGlobalPhysicalCutoffResidualSource hd0 hd t hR hs hα hα1 f hf) := by
    rw [sourceScaledHolderNorm_eq]
    positivity
  have h := sourceScaledHolderNorm_sourceProduct_le hs0.le
    (holePhysicalSource hs0 (filledDoublingCentreInverseMetricSource hd0 hd
      (div_nonneg hs0.le (filledDoublingScale_pos hd0 hd t.property).le)
      (filledDoublingPhysicalDyadicRatio_le_two hd0 hd t hs1) t.val hα1.le))
    (holeGlobalPhysicalCutoffResidualSource hd0 hd t hR hs hα hα1 f hf)
  exact h.trans ((mul_le_mul hm hr hr0 (by positivity)).trans_eq (by
    unfold holeGlobalMetricResidualConstant
    ring))

end Steklov.Realization.Analytic
