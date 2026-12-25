module

public import SteklovLean.Realization.Analytic.Holder.CircleC2Coefficients
public import SteklovLean.Realization.Analytic.NeckFirstAngularError

@[expose] public section

/-! # First-mode trace error from the actual complete boundary jet carrier
Input moments are read from the genuine C²,α jets. The output is the actual
outgoing derivative error of the constructed zero-gauge classical field.
-/
open scoped NNReal
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder Interface

def firstDirichletClassicalField (χ : ForceProfileCutoff) (S : ℝ) {α : ℝ≥0} (f g : CircleC2Jet α) : ClassicalCylinderField :=
  firstAngularClassicalPair χ S (circleC2RealCoefficient f false 1) (circleC2RealCoefficient f true 1)
    (circleC2RealCoefficient g false 1) (circleC2RealCoefficient g true 1)

def firstDirichletErrorJetMap (χ : ForceProfileCutoff) (S : ℝ) {α : ℝ≥0} (hα : (α : ℝ) ≤ 1)
    (f g : CircleC2Jet α) (right : Bool) : CircleC1Jet α :=
  firstAngularTraceErrorJet χ S (circleC2RealCoefficient f false 1) (circleC2RealCoefficient f true 1)
    (circleC2RealCoefficient g false 1) (circleC2RealCoefficient g true 1) right α hα

theorem firstDirichletErrorJetMap_actual_error (χ : ForceProfileCutoff) (S : ℝ) {α : ℝ≥0}
    (hα : (α : ℝ) ≤ 1) (f g : CircleC2Jet α) (right : Bool) (θ : AddCircle (2 * Real.pi)) :
    values (firstDirichletErrorJetMap χ S hα f g right).val.1 θ =
      (if right then (1 : ℝ) else -1) * (firstDirichletClassicalField χ S f g).radial (if right then S else -S, θ) -
      realCirclePair (2 * Real.pi) 1 (circleC2RealCoefficient (if right then g else f) false 1)
        (circleC2RealCoefficient (if right then g else f) true 1) θ := by
  have h := firstAngularTraceErrorJet_is_actual_error χ S (circleC2RealCoefficient f false 1)
    (circleC2RealCoefficient f true 1) (circleC2RealCoefficient g false 1) (circleC2RealCoefficient g true 1)
    right α hα θ
  cases right <;> exact h

theorem firstDirichletErrorJetMap_norm_bound (χ : ForceProfileCutoff) {S : ℝ}
    (hS : firstDNThreshold ≤ S) {α : ℝ≥0} (hα : (α : ℝ) ≤ 1) (f g : CircleC2Jet α) (right : Bool) :
    ‖firstDirichletErrorJetMap χ S hα f g right‖ ≤
      4 * Real.pi * firstAngularErrorWeight S * (‖f‖ + ‖g‖) := by
  have hW : 0 ≤ firstAngularErrorWeight S := by
    have hr := firstGrowingRatio_one_nonneg
    have hS1 := firstDNThreshold_one_le.trans hS
    unfold firstAngularErrorWeight
    positivity
  have hc : |circleC2RealCoefficient f false 1| + |circleC2RealCoefficient f true 1| +
      |circleC2RealCoefficient g false 1| + |circleC2RealCoefficient g true 1| ≤
      2 * Real.pi * (‖f‖ + ‖g‖) := by
    have hfc := circleC2RealCoefficient_coarse_bound hα f false 1 (by norm_num)
    have hfs := circleC2RealCoefficient_coarse_bound hα f true 1 (by norm_num)
    have hgc := circleC2RealCoefficient_coarse_bound hα g false 1 (by norm_num)
    have hgs := circleC2RealCoefficient_coarse_bound hα g true 1 (by norm_num)
    linarith
  calc
    _ ≤ 2 * firstAngularErrorWeight S * (|circleC2RealCoefficient f false 1| + |circleC2RealCoefficient f true 1| +
        |circleC2RealCoefficient g false 1| + |circleC2RealCoefficient g true 1|) :=
      firstAngularTraceErrorJet_exponential_bound χ hS _ _ _ _ right α hα
    _ ≤ 2 * firstAngularErrorWeight S * (2 * Real.pi * (‖f‖ + ‖g‖)) :=
      mul_le_mul_of_nonneg_left hc (mul_nonneg (by norm_num) hW)
    _ = _ := by ring

end Steklov.Realization.Analytic.Neck
