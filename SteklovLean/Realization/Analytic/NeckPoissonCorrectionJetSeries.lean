module

public import SteklovLean.Realization.Analytic.Holder.CircleC2Coefficients
public import SteklovLean.Realization.Analytic.NeckPoissonCorrectionJet

@[expose] public section

/-! # Full correction jets sum in the actual joint Hölder product norm -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder
local instance localInstance_698623aa_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def rightPoissonCorrectionJetTerm {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (S : ℝ) (f : CircleC2Jet α) (sine : Bool) (k : ℕ) : NeckC2HolderAmbient S α :=
  circleC2RealCoefficient f sine (k+2) • rightPoissonCorrectionJetMode hα1 S (by omega : 2 ≤ k+2) sine

theorem norm_rightPoissonCorrectionJetTerm_le {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (S : ℝ) (f : CircleC2Jet α) (sine : Bool) (k : ℕ) :
    ‖rightPoissonCorrectionJetTerm hα1 S f sine k‖ ≤
      (36*Real.pi^(α : ℝ)*‖f‖)/((k+2 : ℕ) : ℝ)^2 := by
  have hW := circleSecondHolder_weighted_coefficient_decay f.val.1 f.val.2.1 f.val.2.2
    (circleC2Jet_first_hasDerivAt f) (circleC2Jet_second_hasDerivAt f) sine (k+2) (by omega)
  have hf := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (circleC2Jet_second_norm_le f) (by positivity : 0 ≤ Real.pi^(α : ℝ)))
    (sq_nonneg ((k+2 : ℕ) : ℝ))
  change ((k+2 : ℕ) : ℝ)^(α : ℝ)*|circleC2RealCoefficient f sine (k+2)| ≤ _ at hW
  unfold rightPoissonCorrectionJetTerm
  rw [norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ |circleC2RealCoefficient f sine (k+2)| * (36*((k+2 : ℕ) : ℝ)^(α : ℝ)) :=
      mul_le_mul_of_nonneg_left (norm_rightPoissonCorrectionJetMode_le hα1 S (by omega) sine) (abs_nonneg _)
    _ = 36 * (((k+2 : ℕ) : ℝ)^(α : ℝ)*|circleC2RealCoefficient f sine (k+2)|) := by ring
    _ ≤ 36*((‖f‖*Real.pi^(α : ℝ))/((k+2 : ℕ) : ℝ)^2) :=
      mul_le_mul_of_nonneg_left (hW.trans hf) (by norm_num)
    _ = _ := by ring


def poissonCorrectionJetBound (α : ℝ≥0) : ℝ :=
  (36*Real.pi^(α : ℝ))*(∑' k : ℕ, 1/((k+2 : ℕ) : ℝ)^2)

theorem poissonCorrectionJetBound_nonneg (α : ℝ≥0) : 0 ≤ poissonCorrectionJetBound α := by
  unfold poissonCorrectionJetBound
  positivity


end Steklov.Realization.Analytic.Neck
