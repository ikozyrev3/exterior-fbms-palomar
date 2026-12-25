module

public import SteklovLean.Realization.Analytic.FilledCylinderHigherHolder
public import SteklovLean.Realization.Analytic.FilledCylinderHigherPositiveLipschitz

@[expose] public section

/-! Actual all-positive-c higher Green synthesis; criticality is explicit.
All unchanged functions retain their original definitions. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Set Holder Neck
local instance localInstance_a8ba5a36_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def filledCylinderHigherWeightedSource_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) : FilledCylinderSource a α :=
  boundedLipschitzHolderSource hα1
    ⟨filledCylinderHigherWeightedSum hα c d δ f,continuous_filledCylinderHigherWeightedSum_positive hα hc hcritical hδ hδ1 f⟩
    (∑' n, filledCylinderHigherMajorant f n) (2*∑' n, filledCylinderDerivativeMajorant f n)
    (filledCylinderHigherWeightedSum_bound_positive hα hc hcritical hδ hδ1 f)
    (mul_nonneg (by norm_num) (tsum_nonneg (fun n => by unfold filledCylinderDerivativeMajorant; positivity)))
    (filledCylinderHigherWeightedSum_lipschitz_positive hα hc hcritical hδ hδ1 f)


theorem norm_filledCylinderHigherWeightedSource_le_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) :
    ‖filledCylinderHigherWeightedSource_positive hα hα1 hc hcritical hδ hδ1 f‖≤filledCylinderHigherHolderConstant α*‖f‖ := by
  have hM : 0≤∑' n, filledCylinderHigherMajorant f n :=
    tsum_nonneg (fun n => by unfold filledCylinderHigherMajorant; positivity)
  have hD : 0≤2*∑' n, filledCylinderDerivativeMajorant f n :=
    mul_nonneg (by norm_num) (tsum_nonneg (fun n => by unfold filledCylinderDerivativeMajorant; positivity))
  apply (norm_boundedLipschitzHolderSource_le hα1 _ _ _ hM
    (filledCylinderHigherWeightedSum_bound_positive hα hc hcritical hδ hδ1 f) hD
    (filledCylinderHigherWeightedSum_lipschitz_positive hα hc hcritical hδ hδ1 f)).trans
  rw [filledCylinderHigherMajorant_sum,filledCylinderDerivativeMajorant_sum]
  apply max_le
  · have h := mul_le_mul_of_nonneg_right (le_max_left
      (128*∑' n : ℕ, 1/((n+2 : ℕ) : ℝ)^2)
      (260*Real.pi^(α : ℝ)*∑' n : ℕ, 1/((n+2 : ℕ) : ℝ)^(1+(α : ℝ)))) (norm_nonneg f)
    unfold filledCylinderHigherHolderConstant
    nlinarith only [h]
  · have h := mul_le_mul_of_nonneg_right (le_max_right
      (128*∑' n : ℕ, 1/((n+2 : ℕ) : ℝ)^2)
      (260*Real.pi^(α : ℝ)*∑' n : ℕ, 1/((n+2 : ℕ) : ℝ)^(1+(α : ℝ)))) (norm_nonneg f)
    unfold filledCylinderHigherHolderConstant
    nlinarith only [h]


end Steklov.Realization.Analytic
