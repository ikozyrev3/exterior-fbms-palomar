module

public import SteklovLean.Realization.Finite.SphereChartAlgebra

@[expose] public section

/-! The inverse of the literal sphere chart has the matching conformal
differential, derived from the chart's actual right-inverse identity. -/
noncomputable section
open scoped RealInnerProductSpace Topology
namespace SteklovLean.Realization.Finite

/-- At every point away from the inverse chart's south-pole exclusion, the
derivative of the actual inverse chart multiplies inner products by the square
of the chart denominator at the inverse point. -/
theorem sphereChartInverse_fderiv_inner (X v w : ExteriorAmbient)
    (hX : X + sphereChartXAxis ≠ 0) :
    inner ℝ (fderiv ℝ sphereChartInverse X v)
      (fderiv ℝ sphereChartInverse X w) =
      (sphereChartDenom (sphereChartInverse X)) ^ 2 * inner ℝ v w := by
  let Y := sphereChartInverse X
  have hden : sphereChartDenom Y ≠ 0 := by
    rw [sphereChartDenom_sphereChartInverse X hX]
    positivity
  have hChartSmooth : ContDiffAt ℝ ⊤ sphereChart Y :=
    sphereChart_contDiffAt_of_denom_ne Y hden
  have hChartDiff : DifferentiableAt ℝ sphereChart Y :=
    hChartSmooth.differentiableAt (by simp)
  have hChart := hChartDiff.hasFDerivAt
  have hInvSmooth : ContDiffAt ℝ ⊤ sphereChartInverse X :=
    sphereChartInverse_contDiffAt_of_not_southPole X hX
  have hInvDiff : DifferentiableAt ℝ sphereChartInverse X :=
    hInvSmooth.differentiableAt (by simp)
  have hInv := hInvDiff.hasFDerivAt
  have hcomp := hChart.comp X hInv
  have hXnorm : 0 < ‖X + sphereChartXAxis‖ := norm_pos_iff.mpr hX
  have hradius : 0 < ‖X + sphereChartXAxis‖ / 2 := by positivity
  have hright :
      (fun Z => sphereChart (sphereChartInverse Z)) =ᶠ[𝓝 X] id := by
    filter_upwards [Metric.ball_mem_nhds X hradius] with Z hZ
    have hdist : dist Z X < ‖X + sphereChartXAxis‖ / 2 := by
      simpa [Metric.mem_ball] using hZ
    have hZne : Z + sphereChartXAxis ≠ 0 := by
      intro hzero
      have hE0 : sphereChartXAxis = -Z :=
        eq_neg_of_add_eq_zero_right hzero
      have heq : X + sphereChartXAxis = X - Z := by
        simpa [sub_eq_add_neg] using congrArg (fun W : ExteriorAmbient => X + W) hE0
      have hnormeq : ‖X + sphereChartXAxis‖ = ‖Z - X‖ := by
        calc
          ‖X + sphereChartXAxis‖ = ‖X - Z‖ := congrArg norm heq
          _ = ‖Z - X‖ := norm_sub_rev X Z
      have hnormlt : ‖Z - X‖ < ‖X + sphereChartXAxis‖ / 2 := by
        simpa [dist_eq_norm] using hdist
      rw [← hnormeq] at hnormlt
      linarith
    exact sphereChart_rightInverse Z hZne
  have hcompId := hcomp.congr_of_eventuallyEq hright.symm
  have hderiv := hcompId.unique (hasFDerivAt_id X)
  have hleft :
      (fderiv ℝ sphereChart Y).comp
        (fderiv ℝ sphereChartInverse X) =
        ContinuousLinearMap.id ℝ ExteriorAmbient := by
    simpa [Y] using hderiv
  have hleftV : (fderiv ℝ sphereChart Y) (fderiv ℝ sphereChartInverse X v) = v := by
    have h := congrArg (fun L : ExteriorAmbient →L[ℝ] ExteriorAmbient => L v) hleft
    simpa [ContinuousLinearMap.comp_apply] using h
  have hleftW : (fderiv ℝ sphereChart Y) (fderiv ℝ sphereChartInverse X w) = w := by
    have h := congrArg (fun L : ExteriorAmbient →L[ℝ] ExteriorAmbient => L w) hleft
    simpa [ContinuousLinearMap.comp_apply] using h
  have hinner := sphereChart_fderiv_inner Y
    (fderiv ℝ sphereChartInverse X v) (fderiv ℝ sphereChartInverse X w) hden
  rw [hleftV, hleftW] at hinner
  have hresult :
      inner ℝ (fderiv ℝ sphereChartInverse X v)
        (fderiv ℝ sphereChartInverse X w) =
        (sphereChartDenom Y) ^ 2 * inner ℝ v w := by
    rw [hinner]
    field_simp [hden]
  simpa [Y] using hresult

end SteklovLean.Realization.Finite


