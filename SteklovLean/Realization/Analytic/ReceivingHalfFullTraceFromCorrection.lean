module

public import SteklovLean.Realization.Analytic.FilledCorrectionReceivingHalfTraces
public import SteklovLean.Realization.Analytic.ReceivingHalfFullTraceBudget

@[expose] public section

/-! Complete trace estimate from the PROVED correction-pair bound,
with no solution norms left on the right and no new correction witness. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory
local instance localInstance_7264746e_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem receivingHalf_full_trace_from_correction_estimate {d R δ s b : ℝ} {α : ℝ≥0}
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
          let centre := Complex.equivRealProdCLM.symm (k • ((t1.val,θ1)-(t.val,θ0)))
          (∀ (θ : AddCircle (2*Real.pi)) (n : ℤ),
            b≤‖centre+holePolarPoint (a*s) 1 θ+(((n : ℝ)*(2*Real.pi*k) : ℝ) : ℂ)*Complex.I‖) →
          ∃ (V : HalfIntervalC2Jet α) (N : HalfIntervalC1Jet α),
            (∀ θ, V.val.1 θ=filledPeriodizedHomogeneousSeed hd hα1.le hδ.le hδ1.le t θ0 R f C U
              (filledPhysicalRadialCurve k1 (t1.val,θ1) (θ.val : AddCircle (2*Real.pi)) s)) ∧
            (∀ θ, N.val.1 θ=filledPhysicalCutScaledConormalTrace d k1 (t1.val,θ1) (θ.val : AddCircle (2*Real.pi)) s
              (filledPeriodizedHomogeneousSeed hd hα1.le hδ.le hδ1.le t θ0 R f C U)) ∧
            ‖V‖+‖N‖≤receivingHalfSeedValueC2BudgetWith α receivingHalfValueHs receivingHalfValueKs receivingHalfValueKh R b (a*s) K+
              receivingHalfSeedConormalC1BudgetWith α receivingHalfConormalHs receivingHalfConormalKs receivingHalfConormalKh R b a s K+
              receivingValueConormalTraceFactor*(1024*(K*|holeGlobalNativeStripPatchBound α δ L d t.val
                (filledDoublingA d+2) R 1|)) := by
  intro f K k k1 a centre hout
  exact receivingHalf_full_trace_constants_spec hd0.le hd hδ.le hδ1.le hR hsmall hb hs
    (hsR.trans hR1) hα hα1 F t t1 hcentre1 θ0 θ1 C U hRobin hout htrace.2.1

end Steklov.Realization.Analytic
