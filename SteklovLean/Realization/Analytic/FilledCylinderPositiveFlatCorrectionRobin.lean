module

public import SteklovLean.Realization.Analytic.FilledCylinderPositiveFlatCorrection
public import SteklovLean.Realization.Analytic.FilledCylinderPositiveModeRobin
public import SteklovLean.Realization.Analytic.WholeCylinderFlatRobinData

@[expose] public section

/-! Actual positive-c Robin data and closed boundary regularity of the
same flat correction; no modal or regularity conclusion is an input. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Set Holder Neck MeasureTheory
local instance localInstance_6a9cd711_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem filledCylinderHigherFlatDifferenceFirst_boundary_positive
    {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α)
    (sine : Bool) (k : ℕ) :
    filledCylinderHigherFlatDifferenceFirst_positive hα hα1 hc hcritical ha hδ hδ1 f sine k a=
      -((k+2 : ℕ) : ℝ)*filledCylinderFlatCorrectionAmplitude_positive hα hα1 hc hcritical ha hδ hδ1 f sine k := by
  let A := filledCylinderFlatCorrectionAmplitude_positive hα hα1 hc hcritical ha hδ hδ1 f sine k
  have he := (((hasDerivAt_id a).sub_const a).const_mul (-((k+2 : ℕ) : ℝ))).exp.const_mul A
  have he' : HasDerivAt (fun t => A*Real.exp (-((k+2 : ℕ) : ℝ)*(t-a)))
      (-((k+2 : ℕ) : ℝ)*A) a := by
    simpa only [id_eq,sub_self,mul_zero,Real.exp_zero,mul_one,one_mul,mul_comm] using! he
  have hdec : HasDerivWithinAt
      (filledCylinderHigherFlatDifference_positive hα hα1 hc hcritical ha hδ hδ1 f sine k)
      (-((k+2 : ℕ) : ℝ)*A) (Ici a) a := by
    apply he'.hasDerivWithinAt.congr
    · intro t ht
      exact filledCylinderHigherFlatDifference_eq_decay_positive hα hα1 hc hcritical ha hδ hδ1 f sine k ht
    · exact filledCylinderHigherFlatDifference_eq_decay_positive hα hα1 hc hcritical ha hδ hδ1 f sine k le_rfl
  have hfirst := hasDerivWithinAt_filledCylinderHigherFlatDifference_positive hα hα1 hc hcritical ha hδ hδ1 f sine k le_rfl
  exact (hfirst.derivWithin (uniqueDiffWithinAt_Ici a)).symm.trans
    (hdec.derivWithin (uniqueDiffWithinAt_Ici a))

theorem filledCylinderFlatCorrectionAmplitude_robin_identity_positive
    {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (hw : zeroField a=c)
    (f : FilledCylinderSource a α) (sine : Bool) (k : ℕ) :
    (((k+2 : ℕ) : ℝ)+c)*filledCylinderFlatCorrectionAmplitude_positive hα hα1 hc hcritical ha hδ hδ1 f sine k=
      2*wholeLineFlatGreenFirst ((k+2 : ℕ) : ℝ)
        (globalSourceMomentBounded (filledCylinderHigherFlatGlobalSource_positive hα hα1 hc hcritical ha hδ hδ1 f)
          sine ((k+2 : ℕ) : ℤ)) a-
      c*filledCylinderHigherFlatParticular_positive hα hα1 hc hcritical ha hδ hδ1 f sine k a := by
  have hfirst := filledCylinderHigherFlatDifferenceFirst_boundary_positive hα hα1 hc hcritical ha hδ hδ1 f sine k
  have hweighted := filledCylinderWeightedModeDerivative_boundary_positive hα hc hcritical hδ hδ1 hw f sine (k+2) (by omega)
  have hmode : filledCylinderHigherModeDerivative hα c d δ f sine (k+2) a=
      c*filledCylinderHigherMode hα c d δ f sine (k+2) a := by
    unfold filledCylinderWeightedModeDerivative at hweighted
    have hpos := Real.exp_pos (δ*a)
    nlinarith only [hweighted,hpos]
  unfold filledCylinderHigherFlatDifferenceFirst_positive filledCylinderFlatCorrectionAmplitude_positive filledCylinderHigherFlatDifference_positive at hfirst
  unfold filledCylinderFlatCorrectionAmplitude_positive filledCylinderHigherFlatDifference_positive
  rw [hmode] at hfirst
  nlinarith only [hfirst]

theorem filledCylinderFlatCorrectionAmplitude_eq_robin_moment_positive
    {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (hw : zeroField a=c)
    (f : FilledCylinderSource a α) (sine : Bool) (k : ℕ) :
    filledCylinderFlatCorrectionAmplitude_positive hα hα1.le hc hcritical ha hδ hδ1 f sine k=
      2*continuousAngularMomentCLM sine ((k+2 : ℕ) : ℤ)
        (sourceToContinuousCLM α (wholeCylinderFlatRobinData hα hα1
          (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1 f)
          (fun t => filledCylinderHigherFlatGlobalSource_moment_low_positive hα hα1.le hc hcritical ha hδ hδ1 f false 0 (by omega) t)
          c a).val.1)/(((k+2 : ℕ) : ℝ)+c) := by
  rw [wholeCylinderFlatRobinData_moment hα hα1 _ _ c a sine (k+1)]
  have hk : (0 : ℝ)<((k+2 : ℕ) : ℝ) := by positivity
  have hden : ((k+2 : ℕ) : ℝ)+c≠0 := ne_of_gt (by linarith)
  apply (eq_div_iff hden).mpr
  have h := filledCylinderFlatCorrectionAmplitude_robin_identity_positive hα hα1.le hc hcritical ha hδ hδ1 hw f sine k
  unfold filledCylinderHigherFlatParticular_positive at h
  convert h using 1 <;> ring


end Steklov.Realization.Analytic
