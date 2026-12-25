module

public import SteklovLean.Realization.Analytic.HoleFullCutoffBoundMonotone
public import SteklovLean.Realization.Analytic.HoleGlobalNativeFixedCutoffResidual

@[expose] public section

/-! Uniform O(R) full physical residual for the actual global article operator. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck MeasureTheory Set
local instance localInstance_52590eaa_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def holeGlobalPhysicalCutoffResidualSource {d R s : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (t : Ici (filledDoublingA d)) (hR : 0<R) (hs : R≤s)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0) : Source (HolePhysicalAnnulus s) α :=
  holePhysicalNormalizedFullCutoffResidualSource hR hs hα hα1 f hf
    (filledDoublingGlobalCentreRadialDriftSource hd0 hd t (hR.trans_le hs).le hα1.le)
    (filledDoublingGlobalCentreAngularDriftSource hd0 hd t (hR.trans_le hs).le hα1.le)
    (filledDoublingGlobalCentrePotentialSource hd0 hd t (hR.trans_le hs).le hα1.le)

def holeGlobalCutoffResidualDataBound {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (f : CircleC2Jet α) : ℝ :=
  (1+Real.pi^(α : ℝ))*holeJointFullCutoffBoundValue α 1 1
    ‖circleC2ValueHolderSource hα1.le f‖ ‖(poissonNormalHolderCLM hα hα1 f).val.1‖
    ‖circleC2FirstHolderSource hα1.le f‖
    (8*max (2*filledDoublingGlobalDriftSize) (6*filledDoublingGlobalDriftLipschitzSize))
    (8*max (2*filledDoublingGlobalDriftSize) (6*filledDoublingGlobalDriftLipschitzSize))
    (4*max (2*filledDoublingGlobalPotentialSize) (6*filledDoublingGlobalPotentialLipschitzSize))

theorem holeGlobalPhysicalCutoffResidualSource_scaled_norm_le {d R s : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (t : Ici (filledDoublingA d)) (hR : 0<R) (hs : R≤s) (hs1 : s≤1)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0) :
    sourceScaledHolderNorm s (holeGlobalPhysicalCutoffResidualSource hd0 hd t hR hs hα hα1 f hf)≤
      R*holeGlobalCutoffResidualDataBound hα hα1 f := by
  have hs0 := hR.trans_le hs
  have hb := norm_filledDoublingGlobalCentreRadialDriftSource_le hd0 hd t hs0.le hs1 hα1.le
  have hc := norm_filledDoublingGlobalCentreAngularDriftSource_le hd0 hd t hs0.le hs1 hα1.le
  have hv := norm_filledDoublingGlobalCentrePotentialSource_uniform_le hd0 hd t hs0.le hs1 hα1.le
  have he := holeJointFullCutoffBoundValue_envelope α
    (v := ‖circleC2ValueHolderSource hα1.le f‖)
    (n := ‖(poissonNormalHolderCLM hα hα1 f).val.1‖)
    (a := ‖circleC2FirstHolderSource hα1.le f‖) hR.le hs0.le hs1
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hb hc hv
  have h := holePhysicalNormalizedFullCutoffResidualSource_scaled_norm_le hR hs hα hα1 f hf
    (filledDoublingGlobalCentreRadialDriftSource hd0 hd t hs0.le hα1.le)
    (filledDoublingGlobalCentreAngularDriftSource hd0 hd t hs0.le hα1.le)
    (filledDoublingGlobalCentrePotentialSource hd0 hd t hs0.le hα1.le)
  have hm := mul_le_mul_of_nonneg_left he (by positivity : 0≤1+Real.pi^(α : ℝ))
  rw [mul_left_comm (1+Real.pi^(α : ℝ)) R] at hm
  exact h.trans hm


theorem holeGlobalPhysicalCutoffResidualSource_native {d R s : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (t : Ici (filledDoublingA d)) (θ0 : ℝ) (hR : 0<R) (hs : R≤s)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0)
    (x : Icc (1 : ℝ) 2) (θ : ℝ) (hp : R<s*x.val)
    (hend : filledDoublingA d≤holeDyadicProfileMap t.val (s/filledDoublingScale d t.val) (x,(θ : AddCircle (2*Real.pi)))) :
    values (holeGlobalPhysicalCutoffResidualSource hd0 hd t hR hs hα hα1 f hf)
      (holePhysicalAnnulusHomeomorph (hR.trans_le hs) (x,(θ : AddCircle (2*Real.pi))))=
      s^2*filledDoublingCentreNativeGlobalPhysicalOperator (k := filledDoublingScale d t.val)
        hd0 hd (t.val,θ0) (holeCartesianFixedCutoffValue R f.val.1) (realPolarPoint (s*x.val) θ) :=
  holePhysicalNormalizedFullCutoffResidualSource_global_native hd0 hd t θ0 hR hs hα hα1 f hf x θ hp hend

end Steklov.Realization.Analytic
