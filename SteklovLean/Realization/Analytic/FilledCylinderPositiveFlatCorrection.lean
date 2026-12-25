module

public import SteklovLean.Realization.Analytic.FilledCylinderHigherPositiveFlatComparison
public import SteklovLean.Realization.Analytic.HalfCylinderHarmonicSeries

@[expose] public section

/-! Exact positive-c flat reconstruction of the original Green field. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Set Holder Neck MeasureTheory
local instance localInstance_00870619_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def filledCylinderFlatCorrectionAmplitude_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) (sine : Bool) (k : ℕ) : ℝ :=
  filledCylinderHigherFlatDifference_positive hα hα1 hc hcritical ha hδ hδ1 f sine k a

theorem summable_filledCylinderFlatCorrectionAmplitude_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) (sine : Bool) :
    Summable (fun k => |filledCylinderFlatCorrectionAmplitude_positive hα hα1 hc hcritical ha hδ hδ1 f sine k|) := by
  have hs : Summable (fun k : ℕ => 1/((k+2 : ℕ) : ℝ)^2) :=
    (summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num))
  apply Summable.of_nonneg_of_le (fun _ => abs_nonneg _) _
    (hs.mul_left ((144+64*filledCylinderHigherHolderConstant α)*‖f‖))
  intro k
  simpa only [filledCylinderFlatCorrectionAmplitude_positive,div_eq_mul_inv,one_mul] using
    filledCylinderHigherFlatDifference_boundary_bound_positive hα hα1 hc hcritical ha hδ hδ1 f sine k

def filledCylinderFlatCorrectionTerm_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) (k : ℕ) (p : FilledCylinder a) : ℝ :=
  Real.exp (-((k+2 : ℕ) : ℝ)*(p.1.val-a))*
    (filledCylinderFlatCorrectionAmplitude_positive hα hα1 hc hcritical ha hδ hδ1 f false k*circleCosine (2*Real.pi) ((k+2 : ℕ) : ℤ) p.2+
     filledCylinderFlatCorrectionAmplitude_positive hα hα1 hc hcritical ha hδ hδ1 f true k*circleSine (2*Real.pi) ((k+2 : ℕ) : ℤ) p.2)

theorem filledCylinderFlatCorrectionTerm_bound_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) (k : ℕ) (p : FilledCylinder a) :
    ‖filledCylinderFlatCorrectionTerm_positive hα hα1 hc hcritical ha hδ hδ1 f k p‖≤
      |filledCylinderFlatCorrectionAmplitude_positive hα hα1 hc hcritical ha hδ hδ1 f false k|+
      |filledCylinderFlatCorrectionAmplitude_positive hα hα1 hc hcritical ha hδ hδ1 f true k| := by
  have he : Real.exp (-((k+2 : ℕ) : ℝ)*(p.1.val-a))≤1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sub_nonneg.mpr p.1.property))
  have hc0 := mul_le_mul_of_nonneg_left (abs_circleCosine_le_one (2*Real.pi) ((k+2 : ℕ) : ℤ) p.2)
    (abs_nonneg (filledCylinderFlatCorrectionAmplitude_positive hα hα1 hc hcritical ha hδ hδ1 f false k))
  have hs0 := mul_le_mul_of_nonneg_left (abs_circleSine_le_one (2*Real.pi) ((k+2 : ℕ) : ℤ) p.2)
    (abs_nonneg (filledCylinderFlatCorrectionAmplitude_positive hα hα1 hc hcritical ha hδ hδ1 f true k))
  rw [Real.norm_eq_abs,filledCylinderFlatCorrectionTerm_positive,abs_mul,abs_of_pos (Real.exp_pos _)]
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) (Real.exp_pos _).le).trans
  simp only [abs_mul]
  have hb := add_le_add hc0 hs0
  simp only [mul_one] at hb
  apply (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans
  have hh := mul_le_mul_of_nonneg_right he
    (add_nonneg (abs_nonneg (filledCylinderFlatCorrectionAmplitude_positive hα hα1 hc hcritical ha hδ hδ1 f false k))
      (abs_nonneg (filledCylinderFlatCorrectionAmplitude_positive hα hα1 hc hcritical ha hδ hδ1 f true k)))
  simpa only [one_mul] using hh

def filledCylinderFlatCorrection_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) (p : FilledCylinder a) : ℝ :=
  ∑' k, filledCylinderFlatCorrectionTerm_positive hα hα1 hc hcritical ha hδ hδ1 f k p


def filledCylinderFlatCorrectionLift_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) : ℝ × ℝ → ℝ :=
  halfCylinderHarmonicLift a (filledCylinderFlatCorrectionAmplitude_positive hα hα1 hc hcritical ha hδ hδ1 f false)
    (filledCylinderFlatCorrectionAmplitude_positive hα hα1 hc hcritical ha hδ hδ1 f true)

theorem filledCylinderFlatCorrectionLift_on_end_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) (t : Ici a) (θ : ℝ) :
    filledCylinderFlatCorrectionLift_positive hα hα1 hc hcritical ha hδ hδ1 f (t.val,θ)=
      filledCylinderFlatCorrection_positive hα hα1 hc hcritical ha hδ hδ1 f (t,(θ : AddCircle (2*Real.pi))) :=
  halfCylinderHarmonicLift_eq_series a _ _
    ((summable_filledCylinderFlatCorrectionAmplitude_positive hα hα1 hc hcritical ha hδ hδ1 f false).add
      (summable_filledCylinderFlatCorrectionAmplitude_positive hα hα1 hc hcritical ha hδ hδ1 f true)) _ t.property

theorem contDiffOn_filledCylinderFlatCorrectionLift_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) :
    ContDiffOn ℝ ∞ (filledCylinderFlatCorrectionLift_positive hα hα1 hc hcritical ha hδ hδ1 f) (Ioi a ×ˢ (univ : Set ℝ)) :=
  contDiffOn_halfCylinderHarmonicLift a _ _
    ((summable_filledCylinderFlatCorrectionAmplitude_positive hα hα1 hc hcritical ha hδ hδ1 f false).add
      (summable_filledCylinderFlatCorrectionAmplitude_positive hα hα1 hc hcritical ha hδ hδ1 f true))


end Steklov.Realization.Analytic
