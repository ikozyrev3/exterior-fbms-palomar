module

public import SteklovLean.Realization.Analytic.FilledCylinderHigherPositiveFlatMoments
public import SteklovLean.Realization.Analytic.HalfLineFlatHomogeneous

@[expose] public section

/-! Actual flat source and comparison for every positive c.
The original Green field is retained throughout the construction. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Set Holder Neck MeasureTheory
local instance localInstance_26d13f0f_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def filledCylinderHigherFlatParticular_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α)
    (sine : Bool) (k : ℕ) (t : ℝ) : ℝ :=
  2*wholeLineFlatGreen ((k+2 : ℕ) : ℝ)
    (globalSourceMomentBounded (filledCylinderHigherFlatGlobalSource_positive hα hα1 hc hcritical ha hδ hδ1 f)
      sine ((k+2 : ℕ) : ℤ)) t

def filledCylinderHigherFlatDifference_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α)
    (sine : Bool) (k : ℕ) (t : ℝ) : ℝ :=
  filledCylinderHigherMode hα c d δ f sine (k+2) t-
    filledCylinderHigherFlatParticular_positive hα hα1 hc hcritical ha hδ hδ1 f sine k t

def filledCylinderHigherFlatDifferenceFirst_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α)
    (sine : Bool) (k : ℕ) (t : ℝ) : ℝ :=
  filledCylinderHigherModeDerivative hα c d δ f sine (k+2) t-
    2*wholeLineFlatGreenFirst ((k+2 : ℕ) : ℝ)
      (globalSourceMomentBounded (filledCylinderHigherFlatGlobalSource_positive hα hα1 hc hcritical ha hδ hδ1 f)
        sine ((k+2 : ℕ) : ℤ)) t

theorem hasDerivWithinAt_filledCylinderHigherFlatDifference_positive {a c d δ t : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α)
    (sine : Bool) (k : ℕ) (ht : a≤t) :
    HasDerivWithinAt (filledCylinderHigherFlatDifference_positive hα hα1 hc hcritical ha hδ hδ1 f sine k)
      (filledCylinderHigherFlatDifferenceFirst_positive hα hα1 hc hcritical ha hδ hδ1 f sine k t) (Ici a) t :=
  (hasDerivWithinAt_filledCylinderHigherMode_positive hα hc hcritical hδ hδ1 f sine (k+2) (by omega) ht).sub
    (((hasDerivAt_wholeLineFlatGreen (by positivity : 0<((k+2 : ℕ) : ℝ)) _ t).const_mul 2).hasDerivWithinAt)

theorem hasDerivWithinAt_filledCylinderHigherFlatDifferenceFirst_positive {a c d δ t : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α)
    (sine : Bool) (k : ℕ) (ht : a≤t) :
    HasDerivWithinAt (filledCylinderHigherFlatDifferenceFirst_positive hα hα1 hc hcritical ha hδ hδ1 f sine k)
      (((k+2 : ℕ) : ℝ)^2*filledCylinderHigherFlatDifference_positive hα hα1 hc hcritical ha hδ hδ1 f sine k t) (Ici a) t := by
  have h := (hasDerivWithinAt_filledCylinderHigherModeDerivative_positive hα hc hcritical hδ hδ1 f sine (k+2) (by omega) ht).sub
    (((hasDerivAt_wholeLineFlatGreenFirst (by positivity : 0<((k+2 : ℕ) : ℝ))
      (globalSourceMomentBounded (filledCylinderHigherFlatGlobalSource_positive hα hα1 hc hcritical ha hδ hδ1 f)
        sine ((k+2 : ℕ) : ℤ)) t).const_mul 2).hasDerivWithinAt)
  apply h.congr_deriv
  have hm := filledCylinderHigherFlatGlobalSource_moment_higher_positive hα hα1 hc hcritical ha hδ hδ1 f sine k (⟨t,ht⟩ : Ici a)
  unfold filledCylinderHigherFlatDifference_positive filledCylinderHigherFlatParticular_positive
  dsimp only at hm
  nlinarith only [hm]

theorem filledCylinderHigherFlatDifference_bound_positive {a c d δ t : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α)
    (sine : Bool) (k : ℕ) (ht : a≤t) :
    |filledCylinderHigherFlatDifference_positive hα hα1 hc hcritical ha hδ hδ1 f sine k t|≤
      (32*‖f‖+2*‖filledCylinderHigherFlatGlobalSource_positive hα hα1 hc hcritical ha hδ hδ1 f‖)/((k+2 : ℕ) : ℝ)^2 := by
  have hm := filledCylinderHigherMode_coarse_weighted_bound_positive hα hc hcritical hδ hδ1 f sine (k+2) (by omega) ht
  have he : 1≤Real.exp (δ*t) := Real.one_le_exp_iff.mpr (mul_nonneg hδ (ha.trans ht))
  have hu : |filledCylinderHigherMode hα c d δ f sine (k+2) t|≤32*‖f‖/((k+2 : ℕ) : ℝ)^2 := by
    nlinarith only [hm,mul_le_mul_of_nonneg_right he (abs_nonneg (filledCylinderHigherMode hα c d δ f sine (k+2) t))]
  have hg := abs_globalMoment_wholeLineFlatGreen_le
    (filledCylinderHigherFlatGlobalSource_positive hα hα1 hc hcritical ha hδ hδ1 f)
    sine ((k+2 : ℕ) : ℤ) (by positivity : 0<((k+2 : ℕ) : ℝ)) t
  unfold filledCylinderHigherFlatDifference_positive filledCylinderHigherFlatParticular_positive
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ)<2)]
  exact (add_le_add hu (mul_le_mul_of_nonneg_left hg (by norm_num : (0 : ℝ)≤2))).trans_eq (by ring)

theorem filledCylinderHigherFlatDifference_eq_decay_positive {a c d δ t : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α)
    (sine : Bool) (k : ℕ) (ht : a≤t) :
    filledCylinderHigherFlatDifference_positive hα hα1 hc hcritical ha hδ hδ1 f sine k t=
      filledCylinderHigherFlatDifference_positive hα hα1 hc hcritical ha hδ hδ1 f sine k a*
        Real.exp (-((k+2 : ℕ) : ℝ)*(t-a)) :=
  bounded_halfLine_flat_homogeneous (by positivity : 0<((k+2 : ℕ) : ℝ))
    (fun x hx => hasDerivWithinAt_filledCylinderHigherFlatDifference_positive hα hα1 hc hcritical ha hδ hδ1 f sine k hx)
    (fun x hx => hasDerivWithinAt_filledCylinderHigherFlatDifferenceFirst_positive hα hα1 hc hcritical ha hδ hδ1 f sine k hx)
    (fun _ _ => rfl)
    (fun x hx => filledCylinderHigherFlatDifference_bound_positive hα hα1 hc hcritical ha hδ hδ1 f sine k hx) t ht

theorem filledCylinderHigherMode_eq_flatParticular_add_decay_positive {a c d δ t : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α)
    (sine : Bool) (k : ℕ) (ht : a≤t) :
    filledCylinderHigherMode hα c d δ f sine (k+2) t=
      filledCylinderHigherFlatParticular_positive hα hα1 hc hcritical ha hδ hδ1 f sine k t+
      (filledCylinderHigherMode hα c d δ f sine (k+2) a-
        filledCylinderHigherFlatParticular_positive hα hα1 hc hcritical ha hδ hδ1 f sine k a)*
          Real.exp (-((k+2 : ℕ) : ℝ)*(t-a)) := by
  have h := filledCylinderHigherFlatDifference_eq_decay_positive hα hα1 hc hcritical ha hδ hδ1 f sine k ht
  unfold filledCylinderHigherFlatDifference_positive at h
  linarith only [h]

theorem filledCylinderHigherFlatDifference_boundary_bound_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α)
    (sine : Bool) (k : ℕ) :
    |filledCylinderHigherFlatDifference_positive hα hα1 hc hcritical ha hδ hδ1 f sine k a|≤
      ((144+64*filledCylinderHigherHolderConstant α)*‖f‖)/((k+2 : ℕ) : ℝ)^2 := by
  apply (filledCylinderHigherFlatDifference_bound_positive hα hα1 hc hcritical ha hδ hδ1 f sine k le_rfl).trans
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have h := norm_filledCylinderHigherFlatGlobalSource_le_positive hα hα1 hc hcritical ha hδ hδ1 f
  nlinarith only [h]


end Steklov.Realization.Analytic
