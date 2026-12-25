module

public import SteklovLean.Realization.Analytic.FilledCylinderFlatCorrection
public import SteklovLean.Realization.Analytic.FilledCylinderHigherRobin
public import SteklovLean.Realization.Analytic.WholeCylinderFlatRobinData

@[expose] public section

/-! Exact Robin resolvent identity for the actual boundary correction
coefficients, derived from genuine closed-end derivatives and decay. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_f1cf192a_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

theorem filledCylinderHigherFlatDifferenceFirst_boundary
    {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α)
    (sine : Bool) (k : ℕ) :
    filledCylinderHigherFlatDifferenceFirst hα hα1 hc hd ha hδ hδ1 f sine k a=
      -((k+2 : ℕ) : ℝ)*filledCylinderFlatCorrectionAmplitude hα hα1 hc hd ha hδ hδ1 f sine k := by
  let A := filledCylinderFlatCorrectionAmplitude hα hα1 hc hd ha hδ hδ1 f sine k
  have he := (((hasDerivAt_id a).sub_const a).const_mul (-((k+2 : ℕ) : ℝ))).exp.const_mul A
  have he' : HasDerivAt (fun t => A*Real.exp (-((k+2 : ℕ) : ℝ)*(t-a)))
      (-((k+2 : ℕ) : ℝ)*A) a := by
    simpa only [id_eq,sub_self,mul_zero,Real.exp_zero,mul_one,one_mul,mul_comm] using! he
  have hdec : HasDerivWithinAt
      (filledCylinderHigherFlatDifference hα hα1 hc hd ha hδ hδ1 f sine k)
      (-((k+2 : ℕ) : ℝ)*A) (Ici a) a := by
    apply he'.hasDerivWithinAt.congr
    · intro t ht
      exact filledCylinderHigherFlatDifference_eq_decay hα hα1 hc hd ha hδ hδ1 f sine k ht
    · exact filledCylinderHigherFlatDifference_eq_decay hα hα1 hc hd ha hδ hδ1 f sine k le_rfl
  have hfirst := hasDerivWithinAt_filledCylinderHigherFlatDifference hα hα1 hc hd ha hδ hδ1 f sine k le_rfl
  exact (hfirst.derivWithin (uniqueDiffWithinAt_Ici a)).symm.trans
    (hdec.derivWithin (uniqueDiffWithinAt_Ici a))

theorem filledCylinderFlatCorrectionAmplitude_robin_identity
    {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (hw : zeroField a=c) (hcritical : d=1-2*c^2)
    (f : FilledCylinderSource a α) (sine : Bool) (k : ℕ) :
    (((k+2 : ℕ) : ℝ)+c)*filledCylinderFlatCorrectionAmplitude hα hα1 hc hd ha hδ hδ1 f sine k=
      2*wholeLineFlatGreenFirst ((k+2 : ℕ) : ℝ)
        (globalSourceMomentBounded (filledCylinderHigherFlatGlobalSource hα hα1 hc hd ha hδ hδ1 f)
          sine ((k+2 : ℕ) : ℤ)) a-
      c*filledCylinderHigherFlatParticular hα hα1 hc hd ha hδ hδ1 f sine k a := by
  have hfirst := filledCylinderHigherFlatDifferenceFirst_boundary hα hα1 hc hd ha hδ hδ1 f sine k
  have hweighted := filledCylinderWeightedModeDerivative_boundary hα hc hd hδ hδ1 hw hcritical f sine (k+2) (by omega)
  have hmode : filledCylinderHigherModeDerivative hα c d δ f sine (k+2) a=
      c*filledCylinderHigherMode hα c d δ f sine (k+2) a := by
    unfold filledCylinderWeightedModeDerivative at hweighted
    have hpos := Real.exp_pos (δ*a)
    nlinarith only [hweighted,hpos]
  unfold filledCylinderHigherFlatDifferenceFirst filledCylinderFlatCorrectionAmplitude filledCylinderHigherFlatDifference at hfirst
  unfold filledCylinderFlatCorrectionAmplitude filledCylinderHigherFlatDifference
  rw [hmode] at hfirst
  nlinarith only [hfirst]

theorem filledCylinderFlatCorrectionAmplitude_eq_robin_moment
    {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (hw : zeroField a=c) (hcritical : d=1-2*c^2)
    (f : FilledCylinderSource a α) (sine : Bool) (k : ℕ) :
    filledCylinderFlatCorrectionAmplitude hα hα1.le hc hd ha hδ hδ1 f sine k=
      2*continuousAngularMomentCLM sine ((k+2 : ℕ) : ℤ)
        (sourceToContinuousCLM α (wholeCylinderFlatRobinData hα hα1
          (filledCylinderHigherFlatGlobalSource hα hα1.le hc hd ha hδ hδ1 f)
          (fun t => filledCylinderHigherFlatGlobalSource_moment_low hα hα1.le hc hd ha hδ hδ1 f false 0 (by omega) t)
          c a).val.1)/(((k+2 : ℕ) : ℝ)+c) := by
  rw [wholeCylinderFlatRobinData_moment hα hα1 _ _ c a sine (k+1)]
  have hk : (0 : ℝ)<((k+2 : ℕ) : ℝ) := by positivity
  have hden : ((k+2 : ℕ) : ℝ)+c≠0 := ne_of_gt (by linarith)
  apply (eq_div_iff hden).mpr
  have h := filledCylinderFlatCorrectionAmplitude_robin_identity hα hα1.le hc hd ha hδ hδ1 hw hcritical f sine k
  unfold filledCylinderHigherFlatParticular at h
  convert h using 1 <;> ring

end Steklov.Realization.Analytic
