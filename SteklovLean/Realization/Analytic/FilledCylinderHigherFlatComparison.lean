module

public import SteklovLean.Realization.Analytic.FilledCylinderHigherFlatMoments
public import SteklovLean.Realization.Analytic.HalfLineFlatHomogeneous

@[expose] public section

/-! The actual higher Green modes differ from the normalized whole-line
flat particular solution by their genuine decaying boundary correction. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Set Holder Neck

def filledCylinderHigherFlatParticular {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α)
    (sine : Bool) (k : ℕ) (t : ℝ) : ℝ :=
  2*wholeLineFlatGreen ((k+2 : ℕ) : ℝ)
    (globalSourceMomentBounded (filledCylinderHigherFlatGlobalSource hα hα1 hc hd ha hδ hδ1 f)
      sine ((k+2 : ℕ) : ℤ)) t

def filledCylinderHigherFlatDifference {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α)
    (sine : Bool) (k : ℕ) (t : ℝ) : ℝ :=
  filledCylinderHigherMode hα c d δ f sine (k+2) t-
    filledCylinderHigherFlatParticular hα hα1 hc hd ha hδ hδ1 f sine k t

def filledCylinderHigherFlatDifferenceFirst {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α)
    (sine : Bool) (k : ℕ) (t : ℝ) : ℝ :=
  filledCylinderHigherModeDerivative hα c d δ f sine (k+2) t-
    2*wholeLineFlatGreenFirst ((k+2 : ℕ) : ℝ)
      (globalSourceMomentBounded (filledCylinderHigherFlatGlobalSource hα hα1 hc hd ha hδ hδ1 f)
        sine ((k+2 : ℕ) : ℤ)) t

theorem hasDerivWithinAt_filledCylinderHigherFlatDifference {a c d δ t : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α)
    (sine : Bool) (k : ℕ) (ht : a≤t) :
    HasDerivWithinAt (filledCylinderHigherFlatDifference hα hα1 hc hd ha hδ hδ1 f sine k)
      (filledCylinderHigherFlatDifferenceFirst hα hα1 hc hd ha hδ hδ1 f sine k t) (Ici a) t :=
  (hasDerivWithinAt_filledCylinderHigherMode hα hc hd hδ hδ1 f sine (k+2) (by omega) ht).sub
    (((hasDerivAt_wholeLineFlatGreen (by positivity : 0<((k+2 : ℕ) : ℝ)) _ t).const_mul 2).hasDerivWithinAt)

theorem hasDerivWithinAt_filledCylinderHigherFlatDifferenceFirst {a c d δ t : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α)
    (sine : Bool) (k : ℕ) (ht : a≤t) :
    HasDerivWithinAt (filledCylinderHigherFlatDifferenceFirst hα hα1 hc hd ha hδ hδ1 f sine k)
      (((k+2 : ℕ) : ℝ)^2*filledCylinderHigherFlatDifference hα hα1 hc hd ha hδ hδ1 f sine k t) (Ici a) t := by
  have h := (hasDerivWithinAt_filledCylinderHigherModeDerivative hα hc hd hδ hδ1 f sine (k+2) (by omega) ht).sub
    (((hasDerivAt_wholeLineFlatGreenFirst (by positivity : 0<((k+2 : ℕ) : ℝ))
      (globalSourceMomentBounded (filledCylinderHigherFlatGlobalSource hα hα1 hc hd ha hδ hδ1 f)
        sine ((k+2 : ℕ) : ℤ)) t).const_mul 2).hasDerivWithinAt)
  apply h.congr_deriv
  have hm := filledCylinderHigherFlatGlobalSource_moment_higher hα hα1 hc hd ha hδ hδ1 f sine k (⟨t,ht⟩ : Ici a)
  unfold filledCylinderHigherFlatDifference filledCylinderHigherFlatParticular
  dsimp only at hm
  nlinarith only [hm]

theorem filledCylinderHigherFlatDifference_bound {a c d δ t : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α)
    (sine : Bool) (k : ℕ) (ht : a≤t) :
    |filledCylinderHigherFlatDifference hα hα1 hc hd ha hδ hδ1 f sine k t|≤
      (32*‖f‖+2*‖filledCylinderHigherFlatGlobalSource hα hα1 hc hd ha hδ hδ1 f‖)/((k+2 : ℕ) : ℝ)^2 := by
  have hm := filledCylinderHigherMode_coarse_weighted_bound hα hc hd hδ hδ1 f sine (k+2) (by omega) ht
  have he : 1≤Real.exp (δ*t) := Real.one_le_exp_iff.mpr (mul_nonneg hδ (ha.trans ht))
  have hu : |filledCylinderHigherMode hα c d δ f sine (k+2) t|≤32*‖f‖/((k+2 : ℕ) : ℝ)^2 := by
    nlinarith only [hm,mul_le_mul_of_nonneg_right he (abs_nonneg (filledCylinderHigherMode hα c d δ f sine (k+2) t))]
  have hg := abs_globalMoment_wholeLineFlatGreen_le
    (filledCylinderHigherFlatGlobalSource hα hα1 hc hd ha hδ hδ1 f)
    sine ((k+2 : ℕ) : ℤ) (by positivity : 0<((k+2 : ℕ) : ℝ)) t
  unfold filledCylinderHigherFlatDifference filledCylinderHigherFlatParticular
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ)<2)]
  exact (add_le_add hu (mul_le_mul_of_nonneg_left hg (by norm_num : (0 : ℝ)≤2))).trans_eq (by ring)

theorem filledCylinderHigherFlatDifference_eq_decay {a c d δ t : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α)
    (sine : Bool) (k : ℕ) (ht : a≤t) :
    filledCylinderHigherFlatDifference hα hα1 hc hd ha hδ hδ1 f sine k t=
      filledCylinderHigherFlatDifference hα hα1 hc hd ha hδ hδ1 f sine k a*
        Real.exp (-((k+2 : ℕ) : ℝ)*(t-a)) :=
  bounded_halfLine_flat_homogeneous (by positivity : 0<((k+2 : ℕ) : ℝ))
    (fun x hx => hasDerivWithinAt_filledCylinderHigherFlatDifference hα hα1 hc hd ha hδ hδ1 f sine k hx)
    (fun x hx => hasDerivWithinAt_filledCylinderHigherFlatDifferenceFirst hα hα1 hc hd ha hδ hδ1 f sine k hx)
    (fun _ _ => rfl)
    (fun x hx => filledCylinderHigherFlatDifference_bound hα hα1 hc hd ha hδ hδ1 f sine k hx) t ht

theorem filledCylinderHigherMode_eq_flatParticular_add_decay {a c d δ t : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α)
    (sine : Bool) (k : ℕ) (ht : a≤t) :
    filledCylinderHigherMode hα c d δ f sine (k+2) t=
      filledCylinderHigherFlatParticular hα hα1 hc hd ha hδ hδ1 f sine k t+
      (filledCylinderHigherMode hα c d δ f sine (k+2) a-
        filledCylinderHigherFlatParticular hα hα1 hc hd ha hδ hδ1 f sine k a)*
          Real.exp (-((k+2 : ℕ) : ℝ)*(t-a)) := by
  have h := filledCylinderHigherFlatDifference_eq_decay hα hα1 hc hd ha hδ hδ1 f sine k ht
  unfold filledCylinderHigherFlatDifference at h
  linarith only [h]

theorem filledCylinderHigherFlatDifference_boundary_bound {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α)
    (sine : Bool) (k : ℕ) :
    |filledCylinderHigherFlatDifference hα hα1 hc hd ha hδ hδ1 f sine k a|≤
      ((144+64*filledCylinderHigherHolderConstant α)*‖f‖)/((k+2 : ℕ) : ℝ)^2 := by
  apply (filledCylinderHigherFlatDifference_bound hα hα1 hc hd ha hδ hδ1 f sine k le_rfl).trans
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have h := norm_filledCylinderHigherFlatGlobalSource_le hα hα1 hc hd ha hδ hδ1 f
  nlinarith only [h]


end Steklov.Realization.Analytic
