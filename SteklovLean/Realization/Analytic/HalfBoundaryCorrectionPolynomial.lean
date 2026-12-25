module

public import SteklovLean.Realization.Analytic.FilledCorrectionPolynomialNorm
public import SteklovLean.Realization.Analytic.HalfBoundaryCorrectionCLM

@[expose] public section

/-! The canonical bounded linear correction retains the actual polynomial
d^-41 estimate. No source or solver is chosen anew to obtain the bound. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_bd8a35c4_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩
section
variable {d δ R L : ℝ} {α : ℝ≥0} (hd0 : FilledPole d) (hd : d≤1/2)
    (t : Ici (filledDoublingA d)) (θ0 : ℝ) (hR : 0<R) (hR1 : R≤1)
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hδ : 0<δ) (hδ1 : δ<1)
    (ht : t.val≤filledDoublingT d+L)

include hR hR1 ht

theorem filledPeriodizedCorrectionCLM_polynomial_norm_le (q : CompactFourSource α) :
    let z := filledPeriodizedCorrectionCLM hd0 hd hα hα1 hδ hδ1 t θ0 q
    |z.1|+‖z.2‖≤filledCorrectionPolynomialConstant α δ L*(1/|d|)^41*
      sourceScaledHolderNorm R q.val/R^(α : ℝ) := by
  have hs := filledPeriodizedCorrectionCLM_spec hd0 hd hα hα1 hδ hδ1 t θ0 q
  exact filledPeriodizedCorrection_polynomial_norm_bound hd0 hd hδ hδ1 hα1.le t ht θ0 hR hR1
    q.val q.property (filledPeriodizedForcingCLM hd0.le hd hα1.le t θ0 q)
    (filledPeriodizedForcingCLM_values hd0.le hd hα1.le t θ0 q) _ hs.2.2.2

variable (hcentre : t.val=filledDoublingA d)
local notation "Z" => halfBoundaryCorrectionCLM hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1

theorem halfBoundaryCorrectionCLM_polynomial_norm_le (f : CircleMeanZeroC2Jet α) :
    |(Z f).1|+‖(Z f).2‖≤filledCorrectionPolynomialConstant α δ L*(1/|d|)^41*
      ((holeResidualSharpCompactConstant α/R)*‖f‖)/R^(α : ℝ) := by
  have hS := (halfBoundaryResidualCLM_spec hd0.le hd t θ0 hcentre hR hR1 hα hα1 f).2.2.2.2.2.1
  have hK : 0≤filledCorrectionPolynomialConstant α δ L*(1/|d|)^41 :=
    mul_nonneg (filledCorrectionPolynomialConstant_nonneg α hδ hδ1 L) (by positivity)
  exact (filledPeriodizedCorrectionCLM_polynomial_norm_le hd0 hd t θ0 hR hR1 hα hα1 hδ hδ1 ht
    (halfBoundaryCompactResidualCLM hd0 hd t θ0 hcentre hR hR1 hα hα1 f)).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hS hK) (Real.rpow_nonneg hR.le _))


end
end Steklov.Realization.Analytic
