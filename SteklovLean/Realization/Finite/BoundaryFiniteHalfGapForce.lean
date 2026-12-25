module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Topology.MetricSpace.HolderNorm
public import SteklovLean.Realization.Finite.ActualAnnulusChartDifferential

@[expose] public section

noncomputable section
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency true
open Set Filter Function Asymptotics
open scoped Topology
namespace SteklovLean.Realization.Finite

/-- At a marked half-centre the actual sphere-chart denominator has zero
tangential derivative. -/
theorem articleActualAnnulusChart_denom_angle_derivative {c : ℝ} (hc : 0 < c)
    (hc1 : c < 1) (θ : ℝ) :
    HasDerivAt (fun φ : ℝ => sphereChartDenom
      (articleActualAnnulusChart c θ 0 (Real.artanh c) φ)) 0 θ := by
  have hbase : HasFDerivAt sphereChartDenom (sphereChartDenomDerivative 0)
      (articleActualAnnulusChart c θ 0 (Real.artanh c) θ) := by
    rw [articleActualAnnulusChart_center hc hc1]
    have hd : HasFDerivAt sphereChartDenom (sphereChartDenomDerivative 0) 0 := by
      have h := (((hasFDerivAt_const (x := (0 : ExteriorAmbient)) (c := (1 : ℝ))).sub
        sphereChartFirstCoordinateCLM.hasFDerivAt).add
        ((hasStrictFDerivAt_norm_sq (0 : ExteriorAmbient)).hasFDerivAt.const_mul (1/4 : ℝ)))
      apply h.congr_of_eventuallyEq (Filter.Eventually.of_forall ?_) |>.congr_fderiv
      · ext x
        simp [sphereChartDenomDerivative,sphereChartFirstCoordinateCLM]
      · intro X
        simp [sphereChartDenom,sphereChartFirstCoordinateCLM]
        ring
    exact hd
  have hh := hbase.comp_hasDerivAt θ (articleActualAnnulusChart_angle_derivative_zero_slope hc hc1 θ)
  have he : sphereChartDenomDerivative 0 (c • EuclideanSpace.single 1 1) = 0 := by
    simp [sphereChartDenomDerivative,sphereChartFirstCoordinateCLM]
  simpa only [Function.comp_def,he] using hh


end SteklovLean.Realization.Finite


