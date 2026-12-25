module

public import SteklovLean.Realization.Analytic.FilledBoundaryNormalIdentity
public import SteklovLean.Realization.Analytic.OtherHalfCutConormalEstimate
public import SteklovLean.Realization.Analytic.ReceivingNativeHalfJets

@[expose] public section

/-! Receiving half-circle correction jets read the SAME complete lift
under explicit support separation, INCLUDING BOTH circle/straight corners. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_b7e81f22_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem receivingNativeHalfValueJet_quotient_reading {d δ S : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1)
    (hδ : 0≤δ) (hδ1 : δ≤1) (C : ℝ) (U : FilledC2HolderJet (filledDoublingA d) α)
    (hRobin : ∀ θ, filledWeightedEndRobin (filledDoublingC d) δ C U θ=0)
    (t1 : Ici (filledDoublingA d)) (hcentre1 : t1.val=filledDoublingA d) (θ1 : ℝ)
    (hS : 0≤S) (hS1 : S≤1) (x : NeckHalfAngle) :
    let k1 := filledDoublingScale d t1.val
    let hk1 := filledDoublingScale_pos hd0 hd t1.property
    let hklo := le_trans (filledDoublingC_lower hd) (filledDoublingScale_lower hd0 hd t1.property)
    let hend := holePolarPoint_half_mem_end hk1 hS (t1.val,θ1) hcentre1 x
    let p := filledDoublingPhysicalEndCylinderMap d k1 (t1.val,θ1)
      ⟨holePolarPoint S 1 (x.val : AddCircle (2*Real.pi)),hend⟩
    (filledNativeHalfCutValueErrorJet hd0 hd hα hα1 hδ hδ1 C U hRobin hk1 hklo hS hS1 θ1).val.1 x=
      -filledNativeQuotientCorrection hd hα1 hδ hδ1 C U p := by
  intro k1 hk1 hklo hend p
  have hr := filledNativeQuotientCorrection_real hd0 hd hα1 hδ hδ1 C U p.1
    (filledPhysicalRadialCurve k1 (t1.val,θ1) (x.val : AddCircle (2*Real.pi)) S).2
  change filledNativeQuotientCorrection hd hα1 hδ hδ1 C U p=
    filledNativeOmegaCorrection hd hα1 hδ hδ1 C U
      (filledPhysicalRadialCurve k1 (t1.val,θ1) (x.val : AddCircle (2*Real.pi)) S) at hr
  have hcurve : filledPhysicalRadialCurve k1 (t1.val,θ1) (x.val : AddCircle (2*Real.pi)) S=
      filledPhysicalRadialCurve k1 (filledDoublingA d,θ1) (x.val : AddCircle (2*Real.pi)) S :=
    congrArg (fun base : ℝ×ℝ => filledPhysicalRadialCurve k1 base (x.val : AddCircle (2*Real.pi)) S)
      (Prod.ext hcentre1 rfl)
  have he := hr.trans (congrArg (filledNativeOmegaCorrection hd hα1 hδ hδ1 C U) hcurve)
  exact (filledNativeHalfCutValueErrorJet_reading hd0 hd hα hα1 hδ hδ1 C U hRobin hk1 hklo hS hS1 θ1 x).trans
    (congrArg (fun v : ℝ => -v) he).symm

theorem receivingNativeHalfJets_same_lift_of_separation {d δ R S : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1)
    (hδ : 0≤δ) (hδ1 : δ≤1) (C : ℝ) (U : FilledC2HolderJet (filledDoublingA d) α)
    (hRobin : ∀ θ, filledWeightedEndRobin (filledDoublingC d) δ C U θ=0)
    (t0 t1 : Ici (filledDoublingA d)) (hcentre1 : t1.val=filledDoublingA d) (θ0 θ1 : ℝ)
    (f : CircleC2Jet α) (hS : 0<S) (hS1 : S≤1)
    (hsep : 2+filledDoublingScale d t0.val*(S/filledDoublingScale d t1.val)<
      filledDoublingScale d t0.val*dist (t1.val,(θ1 : AddCircle (2*Real.pi))) (t0.val,(θ0 : AddCircle (2*Real.pi)))) :
    let k1 := filledDoublingScale d t1.val
    let hk1 := filledDoublingScale_pos hd0 hd t1.property
    let hklo := le_trans (filledDoublingC_lower hd) (filledDoublingScale_lower hd0 hd t1.property)
    ∀ x : NeckHalfAngle,
      let hend := holePolarPoint_half_mem_end hk1 hS.le (t1.val,θ1) hcentre1 x
      let p := filledDoublingPhysicalEndCylinderMap d k1 (t1.val,θ1) ⟨holePolarPoint S 1 (x.val : AddCircle (2*Real.pi)),hend⟩
      ((filledNativeHalfCutValueErrorJet hd0 hd hα hα1 hδ hδ1 C U hRobin hk1 hklo hS.le hS1 θ1).val.1 x=
        filledHomogeneousQuotient hd hα1 hδ hδ1 t0 θ0 R f C U p) ∧
      ((receivingNativeHalfConormalJet hd0 hd hα hα1 hδ hδ1 C U hRobin t1 θ1 hS.le hS1).val.1 x=
        filledPhysicalCutScaledConormalTrace d k1 (t1.val,θ1) (x.val : AddCircle (2*Real.pi)) S
          (filledPeriodizedHomogeneousSeed hd hα1 hδ hδ1 t0 θ0 R f C U)) := by
  intro k1 hk1 hklo x hend p
  have hcos : 0≤circleCosine (2*Real.pi) 1 (x.val : AddCircle (2*Real.pi)) := by
    rw [circleFirstCosine_real]
    exact Real.cos_nonneg_of_mem_Icc x.property
  have hp : 2≤filledDoublingScale d t0.val*dist (p.1.val,p.2) (t0.val,(θ0 : AddCircle (2*Real.pi))) :=
    (otherCut_strict_support_separation hd0 hd t0 t1 θ0 θ1 hS.le (x.val : AddCircle (2*Real.pi)) hsep).le
  constructor
  · exact (receivingNativeHalfValueJet_quotient_reading hd0 hd hα hα1 hδ hδ1 C U hRobin t1 hcentre1 θ1 hS.le hS1 x).trans
      (filledHomogeneousQuotient_value_of_separation hd0 hd hα1 hδ hδ1 t0 θ0 f C U p hp).symm
  · rw [receivingNativeHalfConormalJet_factor,
      filledNativeBoundaryCircleNormalJet_actual_deriv hd0 hd hα hα1 hδ hδ1 C U hRobin
        t1 hcentre1 θ1 hS hS1 (x.val : AddCircle (2*Real.pi)) hcos]
    simpa only [mul_assoc] using
      (otherHalfCut_homogeneous_conormal_identity hd0 hd hα1 hδ hδ1 t0 t1 hcentre1 θ0 θ1 f C U hS
        (x.val : AddCircle (2*Real.pi)) hsep hcos).symm

end Steklov.Realization.Analytic
