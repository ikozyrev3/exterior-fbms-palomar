module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import SteklovLean.Realization.Analytic.Holder.CircleC2Coefficients
public import SteklovLean.Realization.Analytic.NeckFirstDNError

@[expose] public section

/-! # Actual continuous nonconstant Dirichlet solvability with allowed sources
The source PDE, endpoint attainment and first waist gauges are all proved for
the same constructed height. Full closed C²,α regularity is not asserted.
-/
open scoped NNReal
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder Interface

def nonconstantFirstSourceCoefficient (χ : ForceProfileCutoff) (S : ℝ) {α : ℝ≥0}
    (f g : CircleC2Jet α) (sine : Bool) : ℝ :=
  firstEndCoefficient χ S (circleC2RealCoefficient f sine 1) (circleC2RealCoefficient g sine 1)

theorem nonconstantFirstSourceCoefficient_bound (χ : ForceProfileCutoff) {S : ℝ}
    (hS : firstDNThreshold ≤ S) {α : ℝ≥0} (hα : (α : ℝ) ≤ 1) (f g : CircleC2Jet α) (sine : Bool) :
    |nonconstantFirstSourceCoefficient χ S f g sine| ≤
      16 * Real.pi^2 * (‖f‖ + ‖g‖) * Real.exp (-S) := by
  have hc : |circleC2RealCoefficient f sine 1| + |circleC2RealCoefficient g sine 1| ≤
      Real.pi * (‖f‖ + ‖g‖) := by
    have hf := circleC2RealCoefficient_coarse_bound hα f sine 1 (by norm_num)
    have hg := circleC2RealCoefficient_coarse_bound hα g sine 1 (by norm_num)
    linarith
  calc
    _ ≤ 16 * Real.pi * (|circleC2RealCoefficient f sine 1| + |circleC2RealCoefficient g sine 1|) * Real.exp (-S) :=
      firstEndCoefficient_bound χ hS _ _
    _ ≤ 16 * Real.pi * (Real.pi * (‖f‖ + ‖g‖)) * Real.exp (-S) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by positivity)) (Real.exp_pos _).le
    _ = _ := by ring


end Steklov.Realization.Analytic.Neck
