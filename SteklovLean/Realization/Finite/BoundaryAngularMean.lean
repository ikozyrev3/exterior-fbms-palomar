module

public import Mathlib.Analysis.Complex.AbelLimit
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import SteklovLean.Realization.Finite.AnnulusCurvatureIntegral

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory
open scoped Topology
namespace SteklovLean.Realization.Finite
open FraserSargentProperEmbedding (HalfCylinder)


/-- The exact source expression for the above-pole rotational mean has
linear slope w(s) at infinity. -/
theorem interiorPoleMeanExpression_linear_slope (s : ℝ) :
    Tendsto (fun t : ℝ =>
      (radialW t - radialW s + (t - s) * radialW t * radialW s) / t)
      atTop (𝓝 (radialW s)) := by
  have hinv : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hsmall := (radialW_tendsto_one.sub (tendsto_const_nhds (x := radialW s))).mul hinv
  have hmain := (((tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := s)).mul hinv)).mul
    radialW_tendsto_one).mul_const (radialW s)
  have h : Tendsto (fun t : ℝ => (radialW t - radialW s) * t⁻¹ +
      (1 - s * t⁻¹) * radialW t * radialW s) atTop (𝓝 (radialW s)) := by
    simpa only [mul_zero, sub_zero, one_mul, zero_add] using hsmall.add hmain
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  field_simp [ne_of_gt ht]


end SteklovLean.Realization.Finite


