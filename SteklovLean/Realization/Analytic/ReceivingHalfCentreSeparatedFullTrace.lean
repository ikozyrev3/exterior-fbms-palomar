module

public import SteklovLean.Realization.Analytic.ReceivingCircleCentreSeparation
public import SteklovLean.Realization.Analytic.ReceivingHalfFullTraceFromCorrection

@[expose] public section

/-! Full receiving value/true-conormal trace bounds from a SCALAR genuine
quotient-centre distance hypothesis, preserving NONZERO seed contributions. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory
local instance localInstance_54254ab2_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem receivingHalf_full_trace_of_centre_separation {d R δ s b : ℝ} {α : ℝ≥0}
    (hd0 : FilledPole d) (hd : d≤1/2) (hδ : 0<δ) (hδ1 : δ<1)
    (t : Ici (filledDoublingA d)) (θ0 : ℝ) (hR : 0<R) (hsmall : 2*R<1) (hR1 : R≤1)
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (F : HalfMeanZeroC2Jet α)
    (C : ℝ) (U : FilledC2HolderJet (filledDoublingA d) α)
    (hRobin : ∀ θ, filledWeightedEndRobin (filledDoublingC d) δ C U θ=0)
    (t1 : Ici (filledDoublingA d)) (hcentre1 : t1.val=filledDoublingA d) (θ1 : ℝ)
    (hb : R<b) (hs : 0<s) (hsR : s≤R) {L : ℝ}
    (htrace : receivingHalfTraceConclusion (L:=L) (m:=halfNeumannC2ExtensionConstant*‖F‖)
      hd0 hd hδ hδ1 hα hα1 t θ0 (halfNeumannC2EvenExtension F.val).val hR1 C U hRobin
      t1 hcentre1 θ1 hs hsR) :
    let f := (halfNeumannC2EvenExtension F.val).val
    let K := halfNeumannC2ExtensionConstant*‖F‖
    let k := filledDoublingScale d t.val
    let k1 := filledDoublingScale d t1.val
          let a := k/k1
          (b+a*s≤k*dist (t1.val,(θ1 : AddCircle (2*Real.pi)))
            (t.val,(θ0 : AddCircle (2*Real.pi)))) →
          ∃ (V : HalfIntervalC2Jet α) (N : HalfIntervalC1Jet α),
            (∀ θ, V.val.1 θ=filledPeriodizedHomogeneousSeed hd hα1.le hδ.le hδ1.le t θ0 R f C U
              (filledPhysicalRadialCurve k1 (t1.val,θ1) (θ.val : AddCircle (2*Real.pi)) s)) ∧
            (∀ θ, N.val.1 θ=filledPhysicalCutScaledConormalTrace d k1 (t1.val,θ1) (θ.val : AddCircle (2*Real.pi)) s
              (filledPeriodizedHomogeneousSeed hd hα1.le hδ.le hδ1.le t θ0 R f C U)) ∧
            ‖V‖+‖N‖≤receivingHalfSeedValueC2BudgetWith α receivingHalfValueHs receivingHalfValueKs receivingHalfValueKh R b (a*s) K+
              receivingHalfSeedConormalC1BudgetWith α receivingHalfConormalHs receivingHalfConormalKs receivingHalfConormalKh R b a s K+
              receivingValueConormalTraceFactor*(1024*(K*|holeGlobalNativeStripPatchBound α δ L d t.val
                (filledDoublingA d+2) R 1|)) := by
  intro f K k k1 a hsep
  exact receivingHalf_full_trace_from_correction_estimate hd0 hd hδ hδ1 t θ0 hR hsmall hR1 hα hα1 F
    C U hRobin t1 hcentre1 θ1 hb hs hsR htrace
    (filledReceivingCircle_all_translates_exterior hd0.le hd
      (filledDoublingScale_pos hd0.le hd t1.property) hs.le t θ0 (t1.val,θ1) hsep)

end Steklov.Realization.Analytic
