module

public import SteklovLean.Realization.Analytic.FilledCylinderHigherFlatComparison
public import SteklovLean.Realization.Analytic.HalfCylinderHarmonicSeries

@[expose] public section

/-! The actual decaying boundary correction is a continuous closed-end sum
with a genuinely smooth joint real lift at every interior point. -/
noncomputable section
open scoped NNReal ContDiff
namespace Steklov.Realization.Analytic
open Set Holder Neck
local instance localInstance_b4d8e5f5_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def filledCylinderFlatCorrectionAmplitude {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) (sine : Bool) (k : ℕ) : ℝ :=
  filledCylinderHigherFlatDifference hα hα1 hc hd ha hδ hδ1 f sine k a

theorem summable_filledCylinderFlatCorrectionAmplitude {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) (sine : Bool) :
    Summable (fun k => |filledCylinderFlatCorrectionAmplitude hα hα1 hc hd ha hδ hδ1 f sine k|) := by
  have hs : Summable (fun k : ℕ => 1/((k+2 : ℕ) : ℝ)^2) :=
    (summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num))
  apply Summable.of_nonneg_of_le (fun _ => abs_nonneg _) _
    (hs.mul_left ((144+64*filledCylinderHigherHolderConstant α)*‖f‖))
  intro k
  simpa only [filledCylinderFlatCorrectionAmplitude,div_eq_mul_inv,one_mul] using
    filledCylinderHigherFlatDifference_boundary_bound hα hα1 hc hd ha hδ hδ1 f sine k

def filledCylinderFlatCorrectionTerm {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) (k : ℕ) (p : FilledCylinder a) : ℝ :=
  Real.exp (-((k+2 : ℕ) : ℝ)*(p.1.val-a))*
    (filledCylinderFlatCorrectionAmplitude hα hα1 hc hd ha hδ hδ1 f false k*circleCosine (2*Real.pi) ((k+2 : ℕ) : ℤ) p.2+
     filledCylinderFlatCorrectionAmplitude hα hα1 hc hd ha hδ hδ1 f true k*circleSine (2*Real.pi) ((k+2 : ℕ) : ℤ) p.2)

theorem filledCylinderFlatCorrectionTerm_bound {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) (k : ℕ) (p : FilledCylinder a) :
    ‖filledCylinderFlatCorrectionTerm hα hα1 hc hd ha hδ hδ1 f k p‖≤
      |filledCylinderFlatCorrectionAmplitude hα hα1 hc hd ha hδ hδ1 f false k|+
      |filledCylinderFlatCorrectionAmplitude hα hα1 hc hd ha hδ hδ1 f true k| := by
  have he : Real.exp (-((k+2 : ℕ) : ℝ)*(p.1.val-a))≤1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sub_nonneg.mpr p.1.property))
  have hc0 := mul_le_mul_of_nonneg_left (abs_circleCosine_le_one (2*Real.pi) ((k+2 : ℕ) : ℤ) p.2)
    (abs_nonneg (filledCylinderFlatCorrectionAmplitude hα hα1 hc hd ha hδ hδ1 f false k))
  have hs0 := mul_le_mul_of_nonneg_left (abs_circleSine_le_one (2*Real.pi) ((k+2 : ℕ) : ℤ) p.2)
    (abs_nonneg (filledCylinderFlatCorrectionAmplitude hα hα1 hc hd ha hδ hδ1 f true k))
  rw [Real.norm_eq_abs,filledCylinderFlatCorrectionTerm,abs_mul,abs_of_pos (Real.exp_pos _)]
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) (Real.exp_pos _).le).trans
  simp only [abs_mul]
  have hb := add_le_add hc0 hs0
  simp only [mul_one] at hb
  apply (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans
  have hh := mul_le_mul_of_nonneg_right he
    (add_nonneg (abs_nonneg (filledCylinderFlatCorrectionAmplitude hα hα1 hc hd ha hδ hδ1 f false k))
      (abs_nonneg (filledCylinderFlatCorrectionAmplitude hα hα1 hc hd ha hδ hδ1 f true k)))
  simpa only [one_mul] using hh

def filledCylinderFlatCorrection {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) (p : FilledCylinder a) : ℝ :=
  ∑' k, filledCylinderFlatCorrectionTerm hα hα1 hc hd ha hδ hδ1 f k p


def filledCylinderFlatCorrectionLift {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) : ℝ × ℝ → ℝ :=
  halfCylinderHarmonicLift a (filledCylinderFlatCorrectionAmplitude hα hα1 hc hd ha hδ hδ1 f false)
    (filledCylinderFlatCorrectionAmplitude hα hα1 hc hd ha hδ hδ1 f true)

theorem filledCylinderFlatCorrectionLift_on_end {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) (t : Ici a) (θ : ℝ) :
    filledCylinderFlatCorrectionLift hα hα1 hc hd ha hδ hδ1 f (t.val,θ)=
      filledCylinderFlatCorrection hα hα1 hc hd ha hδ hδ1 f (t,(θ : AddCircle (2*Real.pi))) :=
  halfCylinderHarmonicLift_eq_series a _ _
    ((summable_filledCylinderFlatCorrectionAmplitude hα hα1 hc hd ha hδ hδ1 f false).add
      (summable_filledCylinderFlatCorrectionAmplitude hα hα1 hc hd ha hδ hδ1 f true)) _ t.property

theorem contDiffOn_filledCylinderFlatCorrectionLift {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) :
    ContDiffOn ℝ ∞ (filledCylinderFlatCorrectionLift hα hα1 hc hd ha hδ hδ1 f) (Ioi a ×ˢ (univ : Set ℝ)) :=
  contDiffOn_halfCylinderHarmonicLift a _ _
    ((summable_filledCylinderFlatCorrectionAmplitude hα hα1 hc hd ha hδ hδ1 f false).add
      (summable_filledCylinderFlatCorrectionAmplitude hα hα1 hc hd ha hδ hδ1 f true))

end Steklov.Realization.Analytic
