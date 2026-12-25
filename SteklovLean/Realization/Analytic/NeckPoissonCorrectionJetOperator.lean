module

public import SteklovLean.Realization.Analytic.NeckContinuousMoments
public import SteklovLean.Realization.Analytic.NeckPoissonCorrectionJetSeries

@[expose] public section

/-! # The full actual correction series is a bounded linear operator on original boundary jets -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder
local instance localInstance_ac8ffc21_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem correctionCoefficient_add {α : ℝ≥0} (f g : CircleC2Jet α) (sine : Bool) (n : ℕ) :
    circleC2RealCoefficient (f+g) sine n = circleC2RealCoefficient f sine n+circleC2RealCoefficient g sine n := by
  change 2*continuousAngularMomentCLM sine (n : ℤ) (f.val.1+g.val.1) =
    2*continuousAngularMomentCLM sine (n : ℤ) f.val.1 + 2*continuousAngularMomentCLM sine (n : ℤ) g.val.1
  rw [map_add]
  ring

theorem correctionCoefficient_smul {α : ℝ≥0} (c : ℝ) (f : CircleC2Jet α) (sine : Bool) (n : ℕ) :
    circleC2RealCoefficient (c • f) sine n = c*circleC2RealCoefficient f sine n := by
  change 2*continuousAngularMomentCLM sine (n : ℤ) (c • f.val.1) =
    c*(2*continuousAngularMomentCLM sine (n : ℤ) f.val.1)
  rw [map_smul]
  change 2*(c*_) = c*(2*_)
  ring

theorem rightPoissonCorrectionJetTerm_add {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (S : ℝ) (f g : CircleC2Jet α) (sine : Bool) (k : ℕ) :
    rightPoissonCorrectionJetTerm hα1 S (f+g) sine k =
      rightPoissonCorrectionJetTerm hα1 S f sine k+rightPoissonCorrectionJetTerm hα1 S g sine k := by
  unfold rightPoissonCorrectionJetTerm
  rw [correctionCoefficient_add, add_smul]

theorem rightPoissonCorrectionJetTerm_smul {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (S : ℝ) (c : ℝ) (f : CircleC2Jet α) (sine : Bool) (k : ℕ) :
    rightPoissonCorrectionJetTerm hα1 S (c • f) sine k = c • rightPoissonCorrectionJetTerm hα1 S f sine k := by
  unfold rightPoissonCorrectionJetTerm
  rw [correctionCoefficient_smul, mul_smul]


end Steklov.Realization.Analytic.Neck
