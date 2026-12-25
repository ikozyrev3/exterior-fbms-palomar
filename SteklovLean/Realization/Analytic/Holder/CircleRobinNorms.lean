module

public import SteklovLean.Realization.Analytic.Holder.CircleRobinHessian

@[expose] public section

/-! Explicit bounded C1,alpha to C2,alpha estimate for the genuine
zero-mean circle Robin resolvent; c is nonnegative and 0<alpha<1. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
open Neck
local instance localInstance_c4a0a013_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

def circleRobinSeriesConstant (α : ℝ≥0) : ℝ :=
  2*Real.pi^(α : ℝ)*(∑' k : ℕ, 1/((k+1 : ℕ) : ℝ)^(1+(α : ℝ)))

def circleRobinC2Constant (α : ℝ≥0) (c : ℝ) : ℝ :=
  max (circleRobinSeriesConstant α)
    (conjugateHolderNormConstant α+|c|+|c^2| *
      (max 1 (Real.pi^(1-(α : ℝ))))*circleRobinSeriesConstant α)

theorem circleRobinSeriesConstant_nonneg (α : ℝ≥0) : 0≤circleRobinSeriesConstant α := by
  unfold circleRobinSeriesConstant
  positivity

theorem tsum_circleRobinSeriesMajorant {α : ℝ≥0} (g : CircleC1Jet α) :
    (∑' k, circleRobinSeriesMajorant g k)=circleRobinSeriesConstant α*‖g.val.2‖ := by
  have he (k : ℕ) : circleRobinSeriesMajorant g k=
      (2*‖g.val.2‖*Real.pi^(α : ℝ))*(1/((k+1 : ℕ) : ℝ)^(1+(α : ℝ))) := by
    unfold circleRobinSeriesMajorant
    rw [Real.div_rpow Real.pi_pos.le (by positivity),Real.rpow_add (by positivity),Real.rpow_one]
    ring
  simp_rw [he]
  rw [tsum_mul_left]
  unfold circleRobinSeriesConstant
  ring

theorem norm_circleRobinSeries_le {α : ℝ≥0} (hα : 0<(α : ℝ)) {c : ℝ} (hc : 0≤c)
    (g : CircleC1Jet α) (first : Bool) :
    ‖circleRobinSeries c g first‖≤circleRobinSeriesConstant α*‖g‖ := by
  have hs := tsum_of_norm_bounded (summable_circleRobinSeriesMajorant hα g).hasSum
    (norm_circleRobinSeriesTerm_le hc g first)
  change ‖circleRobinSeries c g first‖≤_ at hs
  rw [tsum_circleRobinSeriesMajorant] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left (le_max_right ‖g.val.1‖ ‖g.val.2‖)
    (circleRobinSeriesConstant_nonneg α))

theorem norm_circleRobinValueSource_le {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1)
    {c : ℝ} (hc : 0≤c) (g : CircleC1Jet α) :
    ‖circleRobinValueSource hα hα1 hc g‖≤
      (max 1 (Real.pi^(1-(α : ℝ))))*circleRobinSeriesConstant α*‖g‖ := by
  have hK : 0≤circleRobinSeriesConstant α*‖g‖ :=
    mul_nonneg (circleRobinSeriesConstant_nonneg α) (norm_nonneg g)
  apply (norm_circleDerivativeHolderSource_le hα1 _ _ (hasDerivAt_circleRobinSeries hα hc g)).trans
  apply max_le
  · have h := mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) (Real.pi^(1-(α : ℝ)))) hK
    exact (norm_circleRobinSeries_le hα hc g false).trans (by simpa only [one_mul,mul_assoc] using h)
  · have h := mul_le_mul_of_nonneg_left (norm_circleRobinSeries_le hα hc g true)
      (by positivity : 0≤Real.pi^(1-(α : ℝ)))
    have h' := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) (Real.pi^(1-(α : ℝ)))) hK
    exact h.trans (by simpa only [mul_assoc] using h')

theorem norm_circleRobinHessianSource_le {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    {c : ℝ} (hc : 0≤c) (g : CircleC1Jet α) :
    ‖circleRobinHessianSource hα hα1 hc g‖≤
      (conjugateHolderNormConstant α+|c|+|c^2| *
        (max 1 (Real.pi^(1-(α : ℝ))))*circleRobinSeriesConstant α)*‖g‖ := by
  have hD : ‖g.val.2‖≤‖g‖ := le_max_right _ _
  have hV : ‖g.val.1‖≤‖g‖ := le_max_left _ _
  have hconj := (norm_circleConjugateBoundarySource_le hα hα1 g.val.2).trans
    (mul_le_mul_of_nonneg_left hD (conjugateHolderNormConstant_nonneg hα))
  have hR := norm_circleRobinValueSource_le hα hα1.le hc g
  unfold circleRobinHessianSource
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_add_le _ _) le_rfl).trans
  simp only [norm_neg,norm_smul,Real.norm_eq_abs]
  have h := add_le_add (add_le_add hconj (mul_le_mul_of_nonneg_left hV (abs_nonneg c)))
    (mul_le_mul_of_nonneg_left hR (abs_nonneg (c^2)))
  exact h.trans_eq (by ring)

theorem norm_circleRobinC2Jet_le {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    {c : ℝ} (hc : 0≤c) (g : CircleC1Jet α)
    (hg : continuousAngularMomentCLM false 0 (sourceToContinuousCLM α g.val.1)=0) :
    ‖circleRobinC2Jet hα hα1 hc g hg‖≤circleRobinC2Constant α c*‖g‖ := by
  change max ‖circleRobinSeries c g false‖
    (max ‖circleRobinSeries c g true‖ ‖circleRobinHessianSource hα hα1 hc g‖)≤_
  have hfirst := mul_le_mul_of_nonneg_right (le_max_left (circleRobinSeriesConstant α)
    (conjugateHolderNormConstant α+|c|+|c^2| *(max 1 (Real.pi^(1-(α : ℝ))))*circleRobinSeriesConstant α)) (norm_nonneg g)
  have hsecond := mul_le_mul_of_nonneg_right (le_max_right (circleRobinSeriesConstant α)
    (conjugateHolderNormConstant α+|c|+|c^2| *(max 1 (Real.pi^(1-(α : ℝ))))*circleRobinSeriesConstant α)) (norm_nonneg g)
  exact max_le ((norm_circleRobinSeries_le hα hc g false).trans hfirst)
    (max_le ((norm_circleRobinSeries_le hα hc g true).trans hfirst)
      ((norm_circleRobinHessianSource_le hα hα1 hc g).trans hsecond))

end Steklov.Realization.Analytic.Holder
