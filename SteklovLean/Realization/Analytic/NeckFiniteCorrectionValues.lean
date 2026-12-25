module

public import SteklovLean.Realization.Analytic.NeckFiniteCorrectionOperator

@[expose] public section

/-! # Exact identification of the assembled compatible correction with the finite Jacobi mode formula -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder
local instance localInstance_0b488c6f_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Exact correction before any angular summation, for the original real
frequency finite Jacobi solution. -/
theorem modeDirichlet_weighted_poisson_correction {k S : ℝ} (hk : 2 ≤ k) (hS : 0 < S)
    (a b t : ℝ) :
    modeDirichlet k S a b t =
      (modeFiniteDiagonalWeight k S*b-modeFiniteCrossWeight k S*a)*Real.exp (k*(t-S)) +
      (modeFiniteDiagonalWeight k S*a-modeFiniteCrossWeight k S*b)*Real.exp (-k*(t+S)) +
      ((modeFiniteDiagonalWeight k S*b-modeFiniteCrossWeight k S*a)*modeRightPoissonCorrection k S t +
       (modeFiniteDiagonalWeight k S*a-modeFiniteCrossWeight k S*b)*modeLeftPoissonCorrection k S t) := by
  rw [modeDirichlet_weighted_tail_decomposition hk hS, modeRightTail_poisson_decomposition hk,
    modeLeftTail_poisson_decomposition hk]
  ring

theorem hasSum_finiteDiagonalCorrection_values {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (sine : Bool) (f : CircleC2Jet α) (p : AngularCylinder S) :
    HasSum (fun k : ℕ => modeFiniteDiagonalWeight ((k+2 : ℕ) : ℝ) S*(circleC2RealCoefficient f sine (k+2)*
      (modeRightPoissonCorrection ((k+2 : ℕ) : ℝ) S p.1.val*
        realAngularMode (2 * Real.pi) sine ((k+2 : ℕ) : ℤ) p.2)))
      (values (finiteDiagonalCorrectionCLM hS hα1 sine f).val.1 p) :=
  hasSum_weightedRightCorrection_values _ _ _ _ _ _ _

theorem hasSum_finiteCrossCorrection_values {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (sine : Bool) (f : CircleC2Jet α) (p : AngularCylinder S) :
    HasSum (fun k : ℕ => modeFiniteCrossWeight ((k+2 : ℕ) : ℝ) S*(circleC2RealCoefficient f sine (k+2)*
      (modeRightPoissonCorrection ((k+2 : ℕ) : ℝ) S p.1.val*
        realAngularMode (2 * Real.pi) sine ((k+2 : ℕ) : ℤ) p.2)))
      (values (finiteCrossCorrectionCLM hS hα1 sine f).val.1 p) :=
  hasSum_weightedRightCorrection_values _ _ _ _ _ _ _

/-- The actual assembled compatible value is the original two-end
frequency-weighted correction series, with both signs and both tails. -/
theorem hasSum_finitePoissonCorrection_values {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (sine : Bool) (f g : CircleC2Jet α) (p : AngularCylinder S) :
    HasSum (fun k : ℕ =>
      ((modeFiniteDiagonalWeight ((k+2 : ℕ) : ℝ) S*circleC2RealCoefficient g sine (k+2)-
        modeFiniteCrossWeight ((k+2 : ℕ) : ℝ) S*circleC2RealCoefficient f sine (k+2))*
          modeRightPoissonCorrection ((k+2 : ℕ) : ℝ) S p.1.val +
       (modeFiniteDiagonalWeight ((k+2 : ℕ) : ℝ) S*circleC2RealCoefficient f sine (k+2)-
        modeFiniteCrossWeight ((k+2 : ℕ) : ℝ) S*circleC2RealCoefficient g sine (k+2))*
          modeLeftPoissonCorrection ((k+2 : ℕ) : ℝ) S p.1.val)*
        realAngularMode (2 * Real.pi) sine ((k+2 : ℕ) : ℤ) p.2)
      (values (finitePoissonCorrectionCLM hS hα1 sine (f,g)).val.1 p) := by
  have hR := (hasSum_finiteDiagonalCorrection_values hS hα1 sine g p).sub
    (hasSum_finiteCrossCorrection_values hS hα1 sine f p)
  have hL := (hasSum_finiteDiagonalCorrection_values hS hα1 sine f (neckReflectionPoint S p)).sub
    (hasSum_finiteCrossCorrection_values hS hα1 sine g (neckReflectionPoint S p))
  have hs := hR.add hL
  change HasSum _ ((values (finiteDiagonalCorrectionCLM hS hα1 sine g).val.1 p-
    values (finiteCrossCorrectionCLM hS hα1 sine f).val.1 p)+
    (values (finiteDiagonalCorrectionCLM hS hα1 sine f).val.1 (neckReflectionPoint S p)-
    values (finiteCrossCorrectionCLM hS hα1 sine g).val.1 (neckReflectionPoint S p)))
  apply hs.congr_fun
  intro k
  rw [modeLeftPoissonCorrection_reflection]
  dsimp only [neckReflectionPoint]
  ring

end Steklov.Realization.Analytic.Neck
