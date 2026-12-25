module

public import SteklovLean.Realization.Analytic.HalfCutEndpointCorrectionTrace
public import SteklovLean.Realization.Analytic.OtherCutConormalEstimate

@[expose] public section

/-! Separated receiving boundary half-cuts, including both endpoints.
The bound retains the actual correction norm; no small-data bound is claimed. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set

theorem halfCut_correction_radial_differentiable {d δ S : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (hα1 : (α : ℝ)≤1) (hδ : 0≤δ) (hδ1 : δ≤1)
    (t1 : Ici (filledDoublingA d)) (ht1 : t1.val=filledDoublingA d) (θ1 : ℝ)
    (C : ℝ) (U : FilledC2HolderJet (filledDoublingA d) α) (hS : 0<S)
    (θ : AddCircle (2*Real.pi)) (hcos : 0≤circleCosine (2*Real.pi) 1 θ) :
    DifferentiableAt ℝ (filledNativeCorrectionRadialTrace hd hα1 hδ hδ1 t1 θ1 C U θ) S := by
  by_cases hz : circleCosine (2*Real.pi) 1 θ=0
  · exact (filledNativeCorrectionRadialTrace_boundary_hasDerivAt hd0 hd hα1 hδ hδ1 t1 ht1 θ1 C U θ hz).differentiableAt
  · apply differentiableAt_filledNativeCorrectionRadialTrace hd0 hd hα1 hδ hδ1 t1 θ1 C U θ
    have hc : 0<circleCosine (2*Real.pi) 1 θ := lt_of_le_of_ne hcos (Ne.symm hz)
    change filledDoublingA d<t1.val+(S*1*circleCosine (2*Real.pi) 1 θ)/filledDoublingScale d t1.val
    rw [ht1]
    have hp : 0<(S*1*circleCosine (2*Real.pi) 1 θ)/filledDoublingScale d (filledDoublingA d) :=
      div_pos (by positivity) (filledDoublingScale_pos_all hd0 hd _)
    linarith

theorem otherHalfCut_homogeneous_conormal_identity {d δ R S : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (hα1 : (α : ℝ)≤1) (hδ : 0≤δ) (hδ1 : δ≤1)
    (t0 t1 : Ici (filledDoublingA d)) (ht1 : t1.val=filledDoublingA d) (θ0 θ1 : ℝ) (f : CircleC2Jet α)
    (C : ℝ) (U : FilledC2HolderJet (filledDoublingA d) α) (hS : 0<S)
    (θ : AddCircle (2*Real.pi))
    (hsep : 2+filledDoublingScale d t0.val*(S/filledDoublingScale d t1.val)<
      filledDoublingScale d t0.val*dist (t1.val,(θ1 : AddCircle (2*Real.pi)))
        (t0.val,(θ0 : AddCircle (2*Real.pi))))
    (hcos : 0≤circleCosine (2*Real.pi) 1 θ) :
    filledPhysicalCutScaledConormalTrace d (filledDoublingScale d t1.val) (t1.val,θ1) θ S
      (filledPeriodizedHomogeneousSeed hd hα1 hδ hδ1 t0 θ0 R f C U)=
      (filledDoublingScale d t1.val/
        filledDoublingScale d (filledPhysicalRadialCurve (filledDoublingScale d t1.val) (t1.val,θ1) θ S).1)*
      S*deriv (filledNativeCorrectionRadialTrace hd hα1 hδ hδ1 t1 θ1 C U θ) S := by
  rw [filledPeriodizedHomogeneousSeed_conormal_of_separation hd0 hd hα1 hδ hδ1 t0 θ0 f C U (t1.val,θ1) θ
    (otherCut_strict_support_separation hd0 hd t0 t1 θ0 θ1 hS.le θ hsep),
    filledPhysicalCutScaledConormalTrace_factor]
  have hdif := halfCut_correction_radial_differentiable hd0 hd hα1 hδ hδ1 t1 ht1 θ1 C U hS θ hcos
  change -(filledDoublingScale d t1.val/
      filledDoublingScale d (filledPhysicalRadialCurve (filledDoublingScale d t1.val) (t1.val,θ1) θ S).1*
      (-S*derivWithin (filledNativeCorrectionRadialTrace hd hα1 hδ hδ1 t1 θ1 C U θ) (Ici S) S))=_
  rw [hdif.derivWithin (uniqueDiffWithinAt_Ici S)]
  ring


end Steklov.Realization.Analytic
