module

public import SteklovLean.Realization.Analytic.FilledCylinderPositiveFlatCorrection

@[expose] public section

/-! Exact positive-c flat reconstruction of the original Green field. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Set Holder Neck MeasureTheory
local instance localInstance_bf43933f_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def filledCylinderFlatParticularTerm_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) (k : ℕ) (p : FilledCylinder a) : ℝ :=
  filledCylinderHigherFlatParticular_positive hα hα1 hc hcritical ha hδ hδ1 f false k p.1.val*circleCosine (2*Real.pi) ((k+2 : ℕ) : ℤ) p.2+
  filledCylinderHigherFlatParticular_positive hα hα1 hc hcritical ha hδ hδ1 f true k p.1.val*circleSine (2*Real.pi) ((k+2 : ℕ) : ℤ) p.2

theorem filledCylinderHigherFlatParticular_bound_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) (sine : Bool) (k : ℕ) (t : ℝ) :
    |filledCylinderHigherFlatParticular_positive hα hα1 hc hcritical ha hδ hδ1 f sine k t|≤
      2*‖filledCylinderHigherFlatGlobalSource_positive hα hα1 hc hcritical ha hδ hδ1 f‖/((k+2 : ℕ) : ℝ)^2 := by
  unfold filledCylinderHigherFlatParticular_positive
  rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ)<2)]
  exact (mul_le_mul_of_nonneg_left (abs_globalMoment_wholeLineFlatGreen_le
    (filledCylinderHigherFlatGlobalSource_positive hα hα1 hc hcritical ha hδ hδ1 f) sine ((k+2 : ℕ) : ℤ)
    (by positivity : 0<((k+2 : ℕ) : ℝ)) t) (by norm_num : (0 : ℝ)≤2)).trans_eq (by ring)

theorem filledCylinderFlatParticularTerm_bound_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) (k : ℕ) (p : FilledCylinder a) :
    ‖filledCylinderFlatParticularTerm_positive hα hα1 hc hcritical ha hδ hδ1 f k p‖≤
      (4*‖filledCylinderHigherFlatGlobalSource_positive hα hα1 hc hcritical ha hδ hδ1 f‖)*(1/((k+2 : ℕ) : ℝ)^2) := by
  have hc0 := mul_le_mul_of_nonneg_left (abs_circleCosine_le_one (2*Real.pi) ((k+2 : ℕ) : ℤ) p.2)
    (abs_nonneg (filledCylinderHigherFlatParticular_positive hα hα1 hc hcritical ha hδ hδ1 f false k p.1.val))
  have hs0 := mul_le_mul_of_nonneg_left (abs_circleSine_le_one (2*Real.pi) ((k+2 : ℕ) : ℤ) p.2)
    (abs_nonneg (filledCylinderHigherFlatParticular_positive hα hα1 hc hcritical ha hδ hδ1 f true k p.1.val))
  rw [Real.norm_eq_abs,filledCylinderFlatParticularTerm_positive]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  have h0 := filledCylinderHigherFlatParticular_bound_positive hα hα1 hc hcritical ha hδ hδ1 f false k p.1.val
  have h1 := filledCylinderHigherFlatParticular_bound_positive hα hα1 hc hcritical ha hδ hδ1 f true k p.1.val
  have hb := add_le_add (hc0.trans (by simpa only [mul_one] using h0)) (hs0.trans (by simpa only [mul_one] using h1))
  exact hb.trans_eq (by ring)

def filledCylinderFlatParticularSum_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) (p : FilledCylinder a) : ℝ :=
  ∑' k, filledCylinderFlatParticularTerm_positive hα hα1 hc hcritical ha hδ hδ1 f k p

theorem summable_filledCylinderFlatParticularTerm_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) (p : FilledCylinder a) :
    Summable (fun k => filledCylinderFlatParticularTerm_positive hα hα1 hc hcritical ha hδ hδ1 f k p) := by
  have hs : Summable (fun k : ℕ => 1/((k+2 : ℕ) : ℝ)^2) :=
    (summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num))
  exact (hs.mul_left (4*‖filledCylinderHigherFlatGlobalSource_positive hα hα1 hc hcritical ha hδ hδ1 f‖)).of_norm_bounded
    (fun k => filledCylinderFlatParticularTerm_bound_positive hα hα1 hc hcritical ha hδ hδ1 f k p)

theorem filledCylinderHigherWeightedTerm_flat_decomposition_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) (k : ℕ) (p : FilledCylinder a) :
    Real.exp (-δ*p.1.val)*filledCylinderHigherWeightedTerm hα c d δ f k p=
      filledCylinderFlatParticularTerm_positive hα hα1 hc hcritical ha hδ hδ1 f k p+
      filledCylinderFlatCorrectionTerm_positive hα hα1 hc hcritical ha hδ hδ1 f k p := by
  have he : Real.exp (-δ*p.1.val)*Real.exp (δ*p.1.val)=1 := by
    rw [← Real.exp_add,show -δ*p.1.val+δ*p.1.val=0 by ring,Real.exp_zero]
  unfold filledCylinderHigherWeightedTerm
  rw [← mul_assoc,he,one_mul,
    filledCylinderHigherMode_eq_flatParticular_add_decay_positive hα hα1 hc hcritical ha hδ hδ1 f false k p.1.property,
    filledCylinderHigherMode_eq_flatParticular_add_decay_positive hα hα1 hc hcritical ha hδ hδ1 f true k p.1.property]
  unfold filledCylinderFlatParticularTerm_positive filledCylinderFlatCorrectionTerm_positive
    filledCylinderFlatCorrectionAmplitude_positive filledCylinderHigherFlatDifference_positive
  ring

theorem filledCylinderHigher_flat_reconstruction_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) (p : FilledCylinder a) :
    Real.exp (-δ*p.1.val)*filledCylinderHigherWeightedSum hα c d δ f p=
      filledCylinderFlatParticularSum_positive hα hα1 hc hcritical ha hδ hδ1 f p+
      filledCylinderFlatCorrection_positive hα hα1 hc hcritical ha hδ hδ1 f p := by
  have hsC := ((summable_filledCylinderFlatCorrectionAmplitude_positive hα hα1 hc hcritical ha hδ hδ1 f false).add
    (summable_filledCylinderFlatCorrectionAmplitude_positive hα hα1 hc hcritical ha hδ hδ1 f true)).of_norm_bounded
      (fun k => filledCylinderFlatCorrectionTerm_bound_positive hα hα1 hc hcritical ha hδ hδ1 f k p)
  unfold filledCylinderHigherWeightedSum filledCylinderFlatParticularSum_positive filledCylinderFlatCorrection_positive
  rw [← tsum_mul_left]
  simp_rw [filledCylinderHigherWeightedTerm_flat_decomposition_positive hα hα1 hc hcritical ha hδ hδ1 f]
  exact (summable_filledCylinderFlatParticularTerm_positive hα hα1 hc hcritical ha hδ hδ1 f p).tsum_add hsC


end Steklov.Realization.Analytic
