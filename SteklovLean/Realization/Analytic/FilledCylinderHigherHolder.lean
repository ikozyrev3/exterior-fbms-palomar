module

public import SteklovLean.Realization.Analytic.FilledCylinderCandidateDecay
public import SteklovLean.Realization.Analytic.FilledCylinderHigherLipschitz
public import SteklovLean.Realization.Analytic.Holder.BoundedLipschitzLift

@[expose] public section

/-! The actual weighted higher solution as a bounded same-exponent Holder
source on the entire closed end. No compactness or second derivative is used. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Set Holder Neck

def filledCylinderHigherHolderConstant (α : ℝ≥0) : ℝ :=
  max (128*∑' n : ℕ, 1/((n+2 : ℕ) : ℝ)^2)
    (260*Real.pi^(α : ℝ)*∑' n : ℕ, 1/((n+2 : ℕ) : ℝ)^(1+(α : ℝ)))

theorem filledCylinderHigherHolderConstant_nonneg (α : ℝ≥0) :
    0≤filledCylinderHigherHolderConstant α := by
  apply le_trans _ (le_max_left _ _)
  positivity

theorem filledCylinderDerivativeMajorant_sum {a : ℝ} {α : ℝ≥0} (f : FilledCylinderSource a α) :
    (∑' n, filledCylinderDerivativeMajorant f n)=
      (130*Real.pi^(α : ℝ)*∑' n : ℕ, 1/((n+2 : ℕ) : ℝ)^(1+(α : ℝ)))*‖f‖ := by
  have he (n : ℕ) : filledCylinderDerivativeMajorant f n=
      (130*‖f‖*Real.pi^(α : ℝ))*(1/((n+2 : ℕ) : ℝ)^(1+(α : ℝ))) := by
    unfold filledCylinderDerivativeMajorant
    rw [Real.div_rpow Real.pi_pos.le (by positivity),Real.rpow_add (by positivity),Real.rpow_one]
    field_simp
  simp_rw [he]
  rw [tsum_mul_left]
  ring

def filledCylinderHigherWeightedSource {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 1/2≤c) (hd : d≤1/2)
    (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) : FilledCylinderSource a α :=
  boundedLipschitzHolderSource hα1
    ⟨filledCylinderHigherWeightedSum hα c d δ f,continuous_filledCylinderHigherWeightedSum hα hc hd hδ hδ1 f⟩
    (∑' n, filledCylinderHigherMajorant f n) (2*∑' n, filledCylinderDerivativeMajorant f n)
    (filledCylinderHigherWeightedSum_bound hα hc hd hδ hδ1 f)
    (mul_nonneg (by norm_num) (tsum_nonneg (fun n => by unfold filledCylinderDerivativeMajorant; positivity)))
    (filledCylinderHigherWeightedSum_lipschitz hα hc hd hδ hδ1 f)


theorem norm_filledCylinderHigherWeightedSource_le {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 1/2≤c) (hd : d≤1/2)
    (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) :
    ‖filledCylinderHigherWeightedSource hα hα1 hc hd hδ hδ1 f‖≤filledCylinderHigherHolderConstant α*‖f‖ := by
  have hM : 0≤∑' n, filledCylinderHigherMajorant f n :=
    tsum_nonneg (fun n => by unfold filledCylinderHigherMajorant; positivity)
  have hD : 0≤2*∑' n, filledCylinderDerivativeMajorant f n :=
    mul_nonneg (by norm_num) (tsum_nonneg (fun n => by unfold filledCylinderDerivativeMajorant; positivity))
  apply (norm_boundedLipschitzHolderSource_le hα1 _ _ _ hM
    (filledCylinderHigherWeightedSum_bound hα hc hd hδ hδ1 f) hD
    (filledCylinderHigherWeightedSum_lipschitz hα hc hd hδ hδ1 f)).trans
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
