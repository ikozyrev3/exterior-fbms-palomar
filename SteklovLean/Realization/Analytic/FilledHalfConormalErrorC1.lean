module

public import SteklovLean.Realization.Analytic.FilledBoundaryConormalTraceError
public import SteklovLean.Realization.Analytic.FilledConormalMultiplierC1Jet
public import SteklovLean.Realization.Analytic.Holder.CircleC1Product

@[expose] public section

/-! Genuine compatible C1 Holder field of the actual induced-metric
half-cut conormal error, with norm controlled by the small correction trace. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_bbb30873_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩
section
variable {d δ R : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (hδ : 0≤δ) (hδ1 : δ≤1) (C : ℝ) (U : FilledC2HolderJet (filledDoublingA d) α)
    (hRobin : ∀ θ, filledWeightedEndRobin (filledDoublingC d) δ C U θ=0)
    (t0 : Ici (filledDoublingA d)) (ht0 : t0.val=filledDoublingA d) (θ0 : ℝ)
    (hR : 0<R) (hR1 : R≤1) (f : CircleC2Jet α)
local notation "k" => filledDoublingScale d t0.val
local notation "hk" => filledDoublingScale_pos hd0 hd t0.property
local notation "hklo" => le_trans (filledDoublingC_lower hd) (filledDoublingScale_lower hd0 hd t0.property)
local notation "W" => filledNativeBoundaryCircleNormalJet hd0 hd hα hα1.le hδ hδ1 C U hRobin hk hklo hR.le hR1 θ0
local notation "N" => poissonNormalHolderCLM hα hα1 f
local notation "D" => filledConormalMultiplierDifferenceC1Jet hd0 hd t0 hR.le hR1 hα1.le

def filledHalfConormalErrorC1Jet : CircleC1Jet α := circleC1JetProduct D (N+W)+W

include ht0

theorem filledHalfConormalErrorC1Jet_value (θ : AddCircle (2*Real.pi))
    (hcos : 0≤circleCosine (2*Real.pi) 1 θ) :
    values (filledHalfConormalErrorC1Jet hd0 hd hα hα1 hδ hδ1 C U hRobin t0 θ0 hR hR1 f).val.1 θ=
      filledPhysicalCutScaledConormalTrace d k (t0.val,θ0) θ R
        (filledPeriodizedHomogeneousSeed hd hα1.le hδ hδ1 t0 θ0 R f C U)-values (N).val.1 θ := by
  rw [filledHalfLift_conormal_compatible_field hd0 hd hα hα1 hδ hδ1 C U hRobin t0 ht0 θ0 hR hR1 f θ hcos]
  change (k/filledDoublingScale d (t0.val+R*circleCosine (2*Real.pi) 1 θ/k)-1)*
      (values (N).val.1 θ+values (W).val.1 θ)+values (W).val.1 θ=_
  change _=(k/filledDoublingScale d (t0.val+R*1*circleCosine (2*Real.pi) 1 θ/k))*
      (values (N).val.1 θ+values (W).val.1 θ)-values (N).val.1 θ
  simp only [mul_one]
  ring

omit ht0 in
 theorem norm_filledHalfConormalErrorC1Jet_le :
    ‖filledHalfConormalErrorC1Jet hd0 hd hα hα1 hδ hδ1 C U hRobin t0 θ0 hR hR1 f‖≤
      256*(1+2*Real.exp 2)*R*(‖N‖+‖W‖)+‖W‖ := by
  have hp := norm_circleC1JetProduct_le D (N+W)
  have hdif := norm_filledConormalMultiplierDifferenceC1Jet_le hd0 hd t0 hR.le hR1 hα1.le
  have hm := mul_le_mul
    (mul_le_mul_of_nonneg_left hdif (by norm_num : (0 : ℝ)≤4))
    (norm_add_le N W) (norm_nonneg _) (by positivity)
  change ‖circleC1JetProduct D (N+W)+W‖≤_
  calc
    _ ≤ 4*(64*(1+2*Real.exp 2)*R)*(‖N‖+‖W‖)+‖W‖ :=
      (norm_add_le (circleC1JetProduct D (N+W)) W).trans (add_le_add (hp.trans hm) (le_refl ‖W‖))
    _ = _ := by ring

end
end Steklov.Realization.Analytic
