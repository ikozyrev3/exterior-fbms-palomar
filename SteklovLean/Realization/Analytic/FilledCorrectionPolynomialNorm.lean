module

public import SteklovLean.Realization.Analytic.FilledCylinderCompleteInverse
public import SteklovLean.Realization.Analytic.FilledForcingPolynomialNorm

@[expose] public section

/-! Complete correction norm with explicit polynomial loss, retaining the
same actual source, PDE, Robin trace and end normalization. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set

def filledCorrectionPolynomialConstant (α : ℝ≥0) (δ L : ℝ) : ℝ :=
  4*filledCylinderCompleteC2Constant α δ*filledForcingPolynomialConstant L

theorem filledCorrectionPolynomialConstant_nonneg (α : ℝ≥0) {δ : ℝ}
    (hδ : 0<δ) (hδ1 : δ<1) (L : ℝ) : 0≤filledCorrectionPolynomialConstant α δ L := by
  unfold filledCorrectionPolynomialConstant
  positivity [filledCylinderCompleteC2Constant_nonneg α hδ hδ1,
    (filledForcingPolynomialConstant_pos L).le]

theorem filledCylinderSource_classical_norm_le_twice {a : ℝ} {α : ℝ≥0}
    (G : FilledCylinderSource a α) : ‖values G‖+(nnHolderNorm α (values G) : ℝ)≤2*‖G‖ := by
  rw [← norm_quotient_eq_nnHolderNorm,norm_source_eq]
  nlinarith [le_max_left ‖values G‖ ‖quotient G‖,le_max_right ‖values G‖ ‖quotient G‖]

theorem filledPeriodizedCorrection_polynomial_norm_bound {d δ R L C : ℝ} {α : ℝ≥0}
    (hd0 : FilledPole d) (hd : d≤1/2) (hδ : 0<δ) (hδ1 : δ<1) (hα1 : (α : ℝ)≤1)
    (t0 : Ici (filledDoublingA d)) (ht : t0.val≤filledDoublingT d+L)
    (θ0 : ℝ) (hR : 0<R) (hR1 : R≤1)
    (q : Source ℂ α) (hq : ∀ z, 4≤‖z‖ → values q z=0)
    (G : FilledCylinderSource (filledDoublingA d) α)
    (hG : ∀ p, values G p=Real.exp (δ*p.1.val)*filledNativeToCylinderFactor d p.1.val*
      filledPhysicalPeriodizedForcing t0 θ0 q p)
    (U : FilledC2HolderJet (filledDoublingA d) α)
    (hU : |C|+‖U‖≤filledCylinderCompleteC2Constant α δ*(1+|d|⁻¹)*
      (‖values G‖+(nnHolderNorm α (values G) : ℝ))) :
    |C|+‖U‖≤filledCorrectionPolynomialConstant α δ L*(1/|d|)^41*
      sourceScaledHolderNorm R q/R^(α : ℝ) := by
  have hGnorm := filledPeriodizedCylinderForcing_polynomial_norm_bound hd0 hd hδ.le hδ1.le hα1
    t0 ht θ0 hR hR1 q hq G hG
  have hsum := (filledCylinderSource_classical_norm_le_twice G).trans
    (mul_le_mul_of_nonneg_left hGnorm (by norm_num : (0 : ℝ)≤2))
  have hD : 1+|d|⁻¹≤2*(1/|d|) := by
    have h := hd0.one_le_inv' hd
    rw [one_div]
    linarith
  have hJ := filledCylinderCompleteC2Constant_nonneg α hδ hδ1
  have hS : 0≤sourceScaledHolderNorm R q := by rw [sourceScaledHolderNorm_eq]; positivity
  have hN : 0≤2*(filledForcingPolynomialConstant L*(1/|d|)^40*sourceScaledHolderNorm R q/R^(α : ℝ)) := by
    positivity [(filledForcingPolynomialConstant_pos L).le]
  calc
    _ ≤ filledCylinderCompleteC2Constant α δ*(1+|d|⁻¹)*
        (‖values G‖+(nnHolderNorm α (values G) : ℝ)) := hU
    _ ≤ filledCylinderCompleteC2Constant α δ*(2*(1/|d|))*
        (2*(filledForcingPolynomialConstant L*(1/|d|)^40*sourceScaledHolderNorm R q/R^(α : ℝ))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hD hJ) hsum
        (by positivity : (0 : ℝ)≤‖values G‖+(nnHolderNorm α (values G) : ℝ))
        (mul_nonneg hJ (by positivity))
    _ = _ := by unfold filledCorrectionPolynomialConstant; ring


end Steklov.Realization.Analytic
