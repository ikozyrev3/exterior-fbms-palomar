module

public import SteklovLean.Realization.Analytic.Holder.SourceScaledHomogeneity
public import SteklovLean.Realization.Analytic.HoleGlobalResidualPointValue

@[expose] public section

/-! Dyadic residuals with their actual common unnormalized point values. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck MeasureTheory Set
local instance localInstance_84a486db_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def holeGlobalUnnormalizedResidualSource {d R s : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (t : Ici (filledDoublingA d)) (hR : 0<R) (hs : R≤s) (hs1 : s≤1)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0) : Source (HolePhysicalAnnulus s) α :=
  (1/s^2) • holeGlobalMetricNormalizedResidualSource hd0 hd t hR hs hs1 hα hα1 f hf

theorem holeGlobalUnnormalizedResidualSource_scaled_norm_le {d R s : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (t : Ici (filledDoublingA d)) (hR : 0<R) (hs : R≤s) (hs1 : s≤1)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0) :
    sourceScaledHolderNorm s (holeGlobalUnnormalizedResidualSource hd0 hd t hR hs hs1 hα hα1 f hf)≤
      (holeGlobalMetricResidualConstant α*R/s^2)*‖f‖ := by
  rw [holeGlobalUnnormalizedResidualSource,sourceScaledHolderNorm_smul,
    abs_of_pos (by have h := hR.trans_le hs; positivity : 0<(1:ℝ)/s^2)]
  exact (mul_le_mul_of_nonneg_left
    (holeGlobalMetricNormalizedResidualSource_scaled_norm_le hd0 hd t hR hs hs1 hα hα1 f hf)
    (by positivity : 0≤(1:ℝ)/s^2)).trans_eq (by ring)

theorem holeGlobalUnnormalizedResidualSource_point {d R s : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (t : Ici (filledDoublingA d)) (θ0 : ℝ) (hR : 0<R) (hs : R≤s) (hs1 : s≤1)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0) (z : HolePhysicalAnnulus s)
    (hp : R<‖z.val‖)
    (hend : filledDoublingA d≤(filledDoublingCentreCover (filledDoublingScale d t.val) (t.val,θ0)
      (Complex.equivRealProdCLM z.val)).1) :
    values (holeGlobalUnnormalizedResidualSource hd0 hd t hR hs hs1 hα hα1 f hf) z=
      holeGlobalResidualPointValue hd0 hd t θ0 R f z.val := by
  change (1/s^2)*values (holeGlobalMetricNormalizedResidualSource hd0 hd t hR hs hs1 hα hα1 f hf) z=_
  rw [holeGlobalMetricNormalizedResidualSource_point hd0 hd t θ0 hR hs hs1 hα hα1 f hf z hp hend,
    ← mul_assoc,one_div,inv_mul_cancel₀ (pow_ne_zero 2 (hR.trans_le hs).ne'),one_mul]

end Steklov.Realization.Analytic
