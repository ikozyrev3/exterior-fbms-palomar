module

public import SteklovLean.Realization.Analytic.FilledBoundaryNormalIdentity
public import SteklovLean.Realization.Analytic.FilledSeedExteriorRegularity
public import SteklovLean.Realization.Analytic.OtherHalfCutConormalEstimate
public import SteklovLean.Realization.Analytic.ReceivingNativeHalfJets

@[expose] public section

/-! Exact receiving HALF traces with the nonzero source seed retained.
No support-zero separation is used; the seed is smooth outside its holes. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set

theorem otherHalfCut_homogeneous_conormal_with_seed {d δ R S : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (hα1 : (α : ℝ)≤1) (hδ : 0≤δ) (hδ1 : δ≤1)
    (t0 t1 : Ici (filledDoublingA d)) (ht1 : t1.val=filledDoublingA d) (θ0 θ1 : ℝ)
    (f : CircleC2Jet α) (C : ℝ) (U : FilledC2HolderJet (filledDoublingA d) α)
    (hR : 0<R) (hS : 0<S) (θ : AddCircle (2*Real.pi))
    (hcos : 0≤circleCosine (2*Real.pi) 1 θ)
    (hout : ∀ n : ℤ, R<‖(⟨filledDoublingScale d t0.val*
      ((filledPhysicalRadialCurve (filledDoublingScale d t1.val) (t1.val,θ1) θ S).1-t0.val),
      filledDoublingScale d t0.val*
      ((filledPhysicalRadialCurve (filledDoublingScale d t1.val) (t1.val,θ1) θ S).2-θ0)⟩ : ℂ)+
      (((n : ℝ)*(2*Real.pi*filledDoublingScale d t0.val) : ℝ) : ℂ)*Complex.I‖) :
    filledPhysicalCutScaledConormalTrace d (filledDoublingScale d t1.val) (t1.val,θ1) θ S
      (filledPeriodizedHomogeneousSeed hd hα1 hδ hδ1 t0 θ0 R f C U)=
    filledPhysicalCutScaledConormalTrace d (filledDoublingScale d t1.val) (t1.val,θ1) θ S
      (filledPhysicalPeriodizedSeed t0 θ0 R f)+
    (filledDoublingScale d t1.val/
      filledDoublingScale d (filledPhysicalRadialCurve (filledDoublingScale d t1.val) (t1.val,θ1) θ S).1)*
      S*deriv (filledNativeCorrectionRadialTrace hd hα1 hδ hδ1 t1 θ1 C U θ) S := by
  have hreg := filledPhysicalPeriodizedSeed_contDiffAt_exterior hd0 hd hR t0 θ0 f _ hout
  have hs : DifferentiableAt ℝ (fun r => filledPhysicalPeriodizedSeed t0 θ0 R f
      (filledPhysicalRadialCurve (filledDoublingScale d t1.val) (t1.val,θ1) θ r)) S :=
    (hreg.differentiableAt (by norm_num)).comp S
      (filledPhysicalRadialCurve_hasDerivAt _ _ _ S).differentiableAt
  have hc := halfCut_correction_radial_differentiable hd0 hd hα1 hδ hδ1 t1 ht1 θ1 C U hS θ hcos
  have hdiff := (hs.hasDerivAt.sub hc.hasDerivAt).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici S)
  change derivWithin (fun r => filledPeriodizedHomogeneousSeed hd hα1 hδ hδ1 t0 θ0 R f C U
    (filledPhysicalRadialCurve (filledDoublingScale d t1.val) (t1.val,θ1) θ r)) (Ici S) S=_ at hdiff
  unfold filledPhysicalCutScaledConormalTrace
  rw [hdiff,hs.derivWithin (uniqueDiffWithinAt_Ici S)]
  ring

theorem receivingNativeHalfJets_same_lift_with_seed {d δ R S : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1)
    (hδ : 0≤δ) (hδ1 : δ≤1) (C : ℝ) (U : FilledC2HolderJet (filledDoublingA d) α)
    (hRobin : ∀ θ, filledWeightedEndRobin (filledDoublingC d) δ C U θ=0)
    (t0 t1 : Ici (filledDoublingA d)) (hcentre1 : t1.val=filledDoublingA d) (θ0 θ1 : ℝ)
    (f : CircleC2Jet α) (hR : 0<R) (hS : 0<S) (hS1 : S≤1) (x : NeckHalfAngle)
    (hout : ∀ n : ℤ, R<‖(⟨filledDoublingScale d t0.val*
      ((filledPhysicalRadialCurve (filledDoublingScale d t1.val) (t1.val,θ1) (x.val : AddCircle (2*Real.pi)) S).1-t0.val),
      filledDoublingScale d t0.val*
      ((filledPhysicalRadialCurve (filledDoublingScale d t1.val) (t1.val,θ1) (x.val : AddCircle (2*Real.pi)) S).2-θ0)⟩ : ℂ)+
      (((n : ℝ)*(2*Real.pi*filledDoublingScale d t0.val) : ℝ) : ℂ)*Complex.I‖) :
    let k1 := filledDoublingScale d t1.val
    let hk1 := filledDoublingScale_pos hd0 hd t1.property
    let hklo := le_trans (filledDoublingC_lower hd) (filledDoublingScale_lower hd0 hd t1.property)
    let p := filledPhysicalRadialCurve k1 (t1.val,θ1) (x.val : AddCircle (2*Real.pi)) S
    (filledNativeHalfCutValueErrorJet hd0 hd hα hα1 hδ hδ1 C U hRobin hk1 hklo hS.le hS1 θ1).val.1 x+
      filledPhysicalPeriodizedSeed t0 θ0 R f p=
      filledPeriodizedHomogeneousSeed hd hα1 hδ hδ1 t0 θ0 R f C U p ∧
    (receivingNativeHalfConormalJet hd0 hd hα hα1 hδ hδ1 C U hRobin t1 θ1 hS.le hS1).val.1 x+
      filledPhysicalCutScaledConormalTrace d k1 (t1.val,θ1) (x.val : AddCircle (2*Real.pi)) S
        (filledPhysicalPeriodizedSeed t0 θ0 R f)=
      filledPhysicalCutScaledConormalTrace d k1 (t1.val,θ1) (x.val : AddCircle (2*Real.pi)) S
        (filledPeriodizedHomogeneousSeed hd hα1 hδ hδ1 t0 θ0 R f C U) := by
  intro k1 hk1 hklo p
  have hcos : 0≤circleCosine (2*Real.pi) 1 (x.val : AddCircle (2*Real.pi)) := by
    rw [circleFirstCosine_real]
    exact Real.cos_nonneg_of_mem_Icc x.property
  constructor
  · have hv := filledNativeHalfCutValueErrorJet_reading hd0 hd hα hα1 hδ hδ1 C U hRobin hk1 hklo hS.le hS1 θ1 x
    have he : filledPhysicalRadialCurve k1 (filledDoublingA d,θ1) (x.val : AddCircle (2*Real.pi)) S=p :=
      congrArg (fun base : ℝ×ℝ => filledPhysicalRadialCurve k1 base (x.val : AddCircle (2*Real.pi)) S)
        (Prod.ext hcentre1.symm rfl)
    rw [he] at hv
    rw [hv]
    unfold filledPeriodizedHomogeneousSeed
    ring
  · rw [receivingNativeHalfConormalJet_factor,
      filledNativeBoundaryCircleNormalJet_actual_deriv hd0 hd hα hα1 hδ hδ1 C U hRobin
        t1 hcentre1 θ1 hS hS1 (x.val : AddCircle (2*Real.pi)) hcos,
      otherHalfCut_homogeneous_conormal_with_seed hd0 hd hα1 hδ hδ1 t0 t1 hcentre1 θ0 θ1 f C U hR hS
        (x.val : AddCircle (2*Real.pi)) hcos hout]
    ring


end Steklov.Realization.Analytic
