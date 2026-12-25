module

public import SteklovLean.Realization.Analytic.NeckFirstCauchy

@[expose] public section

/-! # First-mode solutions with prescribed two-end values and zero waist gauge
The even zero-Cauchy source field supplies equal values; the growing odd
homogeneous field supplies opposite values. The denominators are proved
positive for S>1. This is the scalar construction in lem:neckDN, not its full
angular norm estimate or uniqueness statement.
-/

open scoped ContDiff
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Interface

def firstEndCoefficient (χ : ForceProfileCutoff) (S a b : ℝ) : ℝ :=
  ((a + b) / 2) / firstCoreCauchy χ S

def firstEndOddCoefficient (S a b : ℝ) : ℝ := ((b - a) / 2) / firstGrowing S

def firstEndSolution (χ : ForceProfileCutoff) (S a b t : ℝ) : ℝ :=
  firstEndCoefficient χ S a b * firstCoreCauchy χ t + firstEndOddCoefficient S a b * firstGrowing t

def firstEndSolutionDerivative (χ : ForceProfileCutoff) (S a b t : ℝ) : ℝ :=
  firstEndCoefficient χ S a b * firstCauchyDerivative (fullCoreSource χ) t +
    firstEndOddCoefficient S a b * firstGrowingDerivative t

theorem firstGrowing_pos {S : ℝ} (hS : 0 < S) : 0 < firstGrowing S := by
  unfold firstGrowing
  exact add_pos (Real.sinh_pos_iff.mpr hS) (mul_pos hS (firstField_pos S))

theorem hasDerivAt_firstEndSolution (χ : ForceProfileCutoff) (S a b t : ℝ) :
    HasDerivAt (firstEndSolution χ S a b) (firstEndSolutionDerivative χ S a b t) t :=
  ((hasDerivAt_firstCauchy (continuous_fullCoreSource χ) t).const_mul _).add
    ((hasDerivAt_firstGrowing t).const_mul _)

theorem hasDerivAt_firstEndSolutionDerivative (χ : ForceProfileCutoff) (S a b t : ℝ) :
    HasDerivAt (firstEndSolutionDerivative χ S a b)
      (firstEndCoefficient χ S a b * fullCoreSource χ t +
        (1 - 2 * neckPotential t) * firstEndSolution χ S a b t) t := by
  apply (((hasDerivAt_firstCauchyDerivative (continuous_fullCoreSource χ) t).const_mul
    (firstEndCoefficient χ S a b)).add
    ((hasDerivAt_firstGrowingDerivative t).const_mul (firstEndOddCoefficient S a b))).congr_deriv
  dsimp [firstEndSolution, firstCoreCauchy]
  ring


theorem firstEndSolution_c2 (χ : ForceProfileCutoff) (S a b : ℝ) :
    ContDiff ℝ 2 (firstEndSolution χ S a b) := by
  have hf : ContDiff ℝ 2 firstField := Real.contDiff_cosh.inv (fun t => (Real.cosh_pos t).ne')
  have hg : ContDiff ℝ 2 firstGrowing := Real.contDiff_sinh.add (contDiff_id.mul hf)
  exact (contDiff_const.mul (firstCoreCauchy_c2 χ)).add (contDiff_const.mul hg)

theorem firstEndSolution_waist (χ : ForceProfileCutoff) (S a b : ℝ) :
    firstEndSolution χ S a b 0 = 0 := by
  simp only [firstEndSolution, (firstCoreCauchy_waist χ).1, firstGrowing_waist, mul_zero, add_zero]

theorem firstEndSolution_right (χ : ForceProfileCutoff) {S : ℝ} (hS : 1 < S) (a b : ℝ) :
    firstEndSolution χ S a b S = b := by
  have hw := (firstCoreCauchy_pos χ hS).ne'
  have hg := (firstGrowing_pos (show 0 < S by linarith)).ne'
  unfold firstEndSolution firstEndCoefficient firstEndOddCoefficient
  rw [div_mul_cancel₀ _ hw, div_mul_cancel₀ _ hg]
  ring

theorem firstEndSolution_left (χ : ForceProfileCutoff) {S : ℝ} (hS : 1 < S) (a b : ℝ) :
    firstEndSolution χ S a b (-S) = a := by
  have hw := (firstCoreCauchy_pos χ hS).ne'
  have hg := (firstGrowing_pos (show 0 < S by linarith)).ne'
  unfold firstEndSolution
  rw [firstCoreCauchy_even χ S, firstGrowing_neg]
  unfold firstEndCoefficient firstEndOddCoefficient
  rw [div_mul_cancel₀ _ hw, mul_neg, div_mul_cancel₀ _ hg]
  ring


end Steklov.Realization.Analytic.Neck
