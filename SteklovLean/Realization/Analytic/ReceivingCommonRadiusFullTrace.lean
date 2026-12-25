module

public import SteklovLean.Realization.Analytic.ReceivingCommonRadiusBudgetSmallness
public import SteklovLean.Realization.Analytic.ReceivingHalfCentreSeparatedFullTrace

@[expose] public section

/-! Actual full traces at COMMON source/receiving radius R, with the
ORIGINAL half-data norm factored from their total coefficient. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory
local instance localInstance_7f81f364_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem receivingHalf_common_radius_full_trace_bound {d R δ b : ℝ} {α : ℝ≥0}
    (hd0 : FilledPole d) (hd : d≤1/2) (hδ : 0<δ) (hδ1 : δ<1)
    (t : Ici (filledDoublingA d)) (θ0 : ℝ) (hR : 0<R) (hsmall : 2*R<1) (hR1 : R≤1)
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (F : HalfMeanZeroC2Jet α)
    (C : ℝ) (U : FilledC2HolderJet (filledDoublingA d) α)
    (hRobin : ∀ θ, filledWeightedEndRobin (filledDoublingC d) δ C U θ=0)
    (t1 : Ici (filledDoublingA d)) (hcentre1 : t1.val=filledDoublingA d) (θ1 : ℝ)
    (hb : R<b) {L : ℝ}
    (htrace : receivingHalfTraceConclusion (L:=L) (m:=halfNeumannC2ExtensionConstant*‖F‖)
      hd0 hd hδ hδ1 hα hα1 t θ0 (halfNeumannC2EvenExtension F.val).val hR1 C U hRobin
      t1 hcentre1 θ1 hR le_rfl) :
    let f := (halfNeumannC2EvenExtension F.val).val
    let K := halfNeumannC2ExtensionConstant*‖F‖
    let k := filledDoublingScale d t.val
    let k1 := filledDoublingScale d t1.val
          let a := k/k1
          (b+a*R≤k*dist (t1.val,(θ1 : AddCircle (2*Real.pi)))
            (t.val,(θ0 : AddCircle (2*Real.pi)))) →
          ∃ (V : HalfIntervalC2Jet α) (N : HalfIntervalC1Jet α),
            (∀ θ, V.val.1 θ=filledPeriodizedHomogeneousSeed hd hα1.le hδ.le hδ1.le t θ0 R f C U
              (filledPhysicalRadialCurve k1 (t1.val,θ1) (θ.val : AddCircle (2*Real.pi)) R)) ∧
            (∀ θ, N.val.1 θ=filledPhysicalCutScaledConormalTrace d k1 (t1.val,θ1) (θ.val : AddCircle (2*Real.pi)) R
              (filledPeriodizedHomogeneousSeed hd hα1.le hδ.le hδ1.le t θ0 R f C U)) ∧
            ‖V‖+‖N‖≤receivingHalfCommonRadiusTraceCoefficient α δ L d t.val b a R*‖F‖ := by
  intro f K k k1 a hsep
  have hbound := receivingHalf_full_trace_of_centre_separation hd0 hd hδ hδ1 t θ0 hR hsmall hR1
    hα hα1 F C U hRobin t1 hcentre1 θ1 hb hR le_rfl htrace hsep
  exact exists_norm_pair_bound_mono hbound
    (receivingHalfCommonRadiusTraceBudget_scale α δ L d t.val b a R F).le

end Steklov.Realization.Analytic
