module

public import SteklovLean.Realization.Analytic.FilledCylinderFlatCorrection

@[expose] public section

/-! Exact uniformly convergent whole-line flat-particular plus decaying
boundary-correction decomposition of the actual higher cylinder field. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Set Holder Neck
local instance localInstance_2041ae61_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def filledCylinderFlatParticularTerm {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) (k : ℕ) (p : FilledCylinder a) : ℝ :=
  filledCylinderHigherFlatParticular hα hα1 hc hd ha hδ hδ1 f false k p.1.val*circleCosine (2*Real.pi) ((k+2 : ℕ) : ℤ) p.2+
  filledCylinderHigherFlatParticular hα hα1 hc hd ha hδ hδ1 f true k p.1.val*circleSine (2*Real.pi) ((k+2 : ℕ) : ℤ) p.2

theorem filledCylinderHigherFlatParticular_bound {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) (sine : Bool) (k : ℕ) (t : ℝ) :
    |filledCylinderHigherFlatParticular hα hα1 hc hd ha hδ hδ1 f sine k t|≤
      2*‖filledCylinderHigherFlatGlobalSource hα hα1 hc hd ha hδ hδ1 f‖/((k+2 : ℕ) : ℝ)^2 := by
  unfold filledCylinderHigherFlatParticular
  rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ)<2)]
  exact (mul_le_mul_of_nonneg_left (abs_globalMoment_wholeLineFlatGreen_le
    (filledCylinderHigherFlatGlobalSource hα hα1 hc hd ha hδ hδ1 f) sine ((k+2 : ℕ) : ℤ)
    (by positivity : 0<((k+2 : ℕ) : ℝ)) t) (by norm_num : (0 : ℝ)≤2)).trans_eq (by ring)

theorem filledCylinderFlatParticularTerm_bound {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) (k : ℕ) (p : FilledCylinder a) :
    ‖filledCylinderFlatParticularTerm hα hα1 hc hd ha hδ hδ1 f k p‖≤
      (4*‖filledCylinderHigherFlatGlobalSource hα hα1 hc hd ha hδ hδ1 f‖)*(1/((k+2 : ℕ) : ℝ)^2) := by
  have hc0 := mul_le_mul_of_nonneg_left (abs_circleCosine_le_one (2*Real.pi) ((k+2 : ℕ) : ℤ) p.2)
    (abs_nonneg (filledCylinderHigherFlatParticular hα hα1 hc hd ha hδ hδ1 f false k p.1.val))
  have hs0 := mul_le_mul_of_nonneg_left (abs_circleSine_le_one (2*Real.pi) ((k+2 : ℕ) : ℤ) p.2)
    (abs_nonneg (filledCylinderHigherFlatParticular hα hα1 hc hd ha hδ hδ1 f true k p.1.val))
  rw [Real.norm_eq_abs,filledCylinderFlatParticularTerm]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  have h0 := filledCylinderHigherFlatParticular_bound hα hα1 hc hd ha hδ hδ1 f false k p.1.val
  have h1 := filledCylinderHigherFlatParticular_bound hα hα1 hc hd ha hδ hδ1 f true k p.1.val
  have hb := add_le_add (hc0.trans (by simpa only [mul_one] using h0)) (hs0.trans (by simpa only [mul_one] using h1))
  exact hb.trans_eq (by ring)

def filledCylinderFlatParticularSum {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) (p : FilledCylinder a) : ℝ :=
  ∑' k, filledCylinderFlatParticularTerm hα hα1 hc hd ha hδ hδ1 f k p

theorem summable_filledCylinderFlatParticularTerm {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) (p : FilledCylinder a) :
    Summable (fun k => filledCylinderFlatParticularTerm hα hα1 hc hd ha hδ hδ1 f k p) := by
  have hs : Summable (fun k : ℕ => 1/((k+2 : ℕ) : ℝ)^2) :=
    (summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num))
  exact (hs.mul_left (4*‖filledCylinderHigherFlatGlobalSource hα hα1 hc hd ha hδ hδ1 f‖)).of_norm_bounded
    (fun k => filledCylinderFlatParticularTerm_bound hα hα1 hc hd ha hδ hδ1 f k p)

theorem filledCylinderHigherWeightedTerm_flat_decomposition {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) (k : ℕ) (p : FilledCylinder a) :
    Real.exp (-δ*p.1.val)*filledCylinderHigherWeightedTerm hα c d δ f k p=
      filledCylinderFlatParticularTerm hα hα1 hc hd ha hδ hδ1 f k p+
      filledCylinderFlatCorrectionTerm hα hα1 hc hd ha hδ hδ1 f k p := by
  have he : Real.exp (-δ*p.1.val)*Real.exp (δ*p.1.val)=1 := by
    rw [← Real.exp_add,show -δ*p.1.val+δ*p.1.val=0 by ring,Real.exp_zero]
  unfold filledCylinderHigherWeightedTerm
  rw [← mul_assoc,he,one_mul,
    filledCylinderHigherMode_eq_flatParticular_add_decay hα hα1 hc hd ha hδ hδ1 f false k p.1.property,
    filledCylinderHigherMode_eq_flatParticular_add_decay hα hα1 hc hd ha hδ hδ1 f true k p.1.property]
  unfold filledCylinderFlatParticularTerm filledCylinderFlatCorrectionTerm
    filledCylinderFlatCorrectionAmplitude filledCylinderHigherFlatDifference
  ring

theorem filledCylinderHigher_flat_reconstruction {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) (p : FilledCylinder a) :
    Real.exp (-δ*p.1.val)*filledCylinderHigherWeightedSum hα c d δ f p=
      filledCylinderFlatParticularSum hα hα1 hc hd ha hδ hδ1 f p+
      filledCylinderFlatCorrection hα hα1 hc hd ha hδ hδ1 f p := by
  have hsC := ((summable_filledCylinderFlatCorrectionAmplitude hα hα1 hc hd ha hδ hδ1 f false).add
    (summable_filledCylinderFlatCorrectionAmplitude hα hα1 hc hd ha hδ hδ1 f true)).of_norm_bounded
      (fun k => filledCylinderFlatCorrectionTerm_bound hα hα1 hc hd ha hδ hδ1 f k p)
  unfold filledCylinderHigherWeightedSum filledCylinderFlatParticularSum filledCylinderFlatCorrection
  rw [← tsum_mul_left]
  simp_rw [filledCylinderHigherWeightedTerm_flat_decomposition hα hα1 hc hd ha hδ hδ1 f]
  exact (summable_filledCylinderFlatParticularTerm hα hα1 hc hd ha hδ hδ1 f p).tsum_add hsC


end Steklov.Realization.Analytic
