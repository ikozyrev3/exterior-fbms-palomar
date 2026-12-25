module

public import SteklovLean.Realization.Analytic.FilledJacobiLocalization
public import SteklovLean.Realization.Analytic.FilledNativeCorrectionC2Jet
public import SteklovLean.Realization.Analytic.FilledNativeCorrectionNeumann

@[expose] public section

/-! The actual native Omega correction jet satisfies the Neumann boundary
identity, proved by uniqueness of its genuine one-sided derivative. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set

theorem filledNativeCorrectionC2Jet_robin {d δ : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (hα1 : (α : ℝ)≤1) (hδ : 0≤δ) (hδ1 : δ≤1)
    (C : ℝ) (U : FilledC2HolderJet (filledDoublingA d) α) (θ : AddCircle (2*Real.pi)) :
    filledJetRobinValue 0 (filledNativeCorrectionC2Jet hd0 hd hα1 hδ hδ1 C U) θ=
      filledWeightedEndRobin (filledDoublingC d) δ C U θ := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective θ
  let J := filledNativeCorrectionC2Jet hd0 hd hα1 hδ hδ1 C U
  let a : Ici (filledDoublingA d) := ⟨filledDoublingA d,by change filledDoublingA d≤filledDoublingA d; exact le_rfl⟩
  have hD := filledC2HolderJet_radial_derivative J 0 a (x : AddCircle (2*Real.pi))
  change HasDerivWithinAt (fun s => values (J.val 0)
    (halfLineRetraction (filledDoublingA d) s,(x : AddCircle (2*Real.pi))))
    (values (J.val 1) (a,(x : AddCircle (2*Real.pi)))) (Ici (filledDoublingA d)) (filledDoublingA d) at hD
  have hN := filledNativeOmegaCorrection_boundary_hasDerivWithinAt hd0 hd hα1 hδ hδ1 C U x
  have he := hD.congr_of_mem
    (fun s hs => (filledNativeCorrectionC2Jet_value hd0 hd hα1 hδ hδ1 C U (s,x) hs).symm)
    (by change filledDoublingA d≤filledDoublingA d; exact le_rfl)
  have hEq := (he.derivWithin (uniqueDiffWithinAt_Ici (filledDoublingA d))).symm.trans
    (hN.derivWithin (uniqueDiffWithinAt_Ici (filledDoublingA d)))
  simpa only [filledJetRobinValue,zero_mul,sub_zero] using hEq

theorem filledNativeCorrectionC2Jet_neumann {d δ : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (hα1 : (α : ℝ)≤1) (hδ : 0≤δ) (hδ1 : δ≤1)
    (C : ℝ) (U : FilledC2HolderJet (filledDoublingA d) α)
    (hRobin : ∀ θ, filledWeightedEndRobin (filledDoublingC d) δ C U θ=0) :
    ∀ θ, filledJetRobinValue 0 (filledNativeCorrectionC2Jet hd0 hd hα1 hδ hδ1 C U) θ=0 := by
  intro θ
  rw [filledNativeCorrectionC2Jet_robin hd0 hd hα1 hδ hδ1 C U θ,hRobin θ]

end Steklov.Realization.Analytic
