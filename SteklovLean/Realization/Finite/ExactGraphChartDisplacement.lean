module

public import SteklovLean.Realization.Finite.SphereChartGraphFrame
public import SteklovLean.Realization.Finite.SphereChartGraphNormal

@[expose] public section

/-! The exact normal flow in the inverse sphere graph chart. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped RealInnerProductSpace
namespace SteklovLean.Realization.Finite
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The inverse chart differential sends the canonical unit normal to
the actual first variation of the source graph coordinates. -/
theorem sphereChartInverse_graphNormal_firstVariation
    (Y : ExteriorAmbient) (g : Plane) (v : ℝ) (hd : 0 < sphereChartDenom Y) :
    (v / (sphereChartDenom Y * Real.sqrt (1 + ‖g‖^2))) •
      (fderiv ℝ sphereChartInverse (sphereChart Y))
        (sphereChartGraphNormal Y sphereChartHorizontalInclusion sphereChartVertical g) =
      sphereChartHorizontalInclusion (articleGraphChangeFirstVariation g v).1 +
        (articleGraphChangeFirstVariation g v).2 • sphereChartVertical := by
  have hnot : sphereChart Y + sphereChartXAxis ≠ 0 := by
    have hh : 0 < ‖sphereChart Y + sphereChartXAxis‖^2 := by
      have h := sphereChart_norm_sq_sub_one Y hd.ne'
      rw [sphereChart_addXAxis_norm_sq]
      rw [sphereChart_axis_coord_simplified Y hd.ne']
      have haxis : ‖sphereChartXAxis‖ = 1 := by simp [sphereChartXAxis]
      have he : ‖sphereChart Y‖^2 = 1 + 2 * Y.ofLp 0 / sphereChartDenom Y := by linarith
      rw [he]
      have he' : 1 + 2 * Y.ofLp 0 / sphereChartDenom Y +
          2 * ((1 - ‖Y‖^2/4) / sphereChartDenom Y) + 1 =
          4 / sphereChartDenom Y := by
        field_simp
        unfold sphereChartDenom
        ring
      rw [he']
      positivity
    intro he
    rw [he, norm_zero] at hh
    norm_num at hh
  have hdiff : DifferentiableAt ℝ sphereChartInverse (sphereChart Y) :=
    (sphereChartInverse_contDiffAt_of_not_southPole _ hnot).differentiableAt (by simp)
  have hc : ContinuousAt sphereChartDenom Y := sphereChartDenom_contDiff.continuous.continuousAt
  have heq : (fun Z => sphereChartInverse (sphereChart Z)) =ᶠ[nhds Y] id := by
    filter_upwards [hc.eventually (isOpen_Ioi.mem_nhds hd)] with Z hZ
    exact sphereChartInverse_leftInverse_of_denom_pos Z hZ
  have hchart := (sphereChart_contDiffAt_of_denom_ne Y hd.ne').differentiableAt (by simp)
  have hcomp := (hdiff.hasFDerivAt.comp Y hchart.hasFDerivAt).congr_of_eventuallyEq heq.symm
  have hid := hcomp.unique (hasFDerivAt_id Y)
  have hleft (w : ExteriorAmbient) :
      (fderiv ℝ sphereChartInverse (sphereChart Y)) ((fderiv ℝ sphereChart Y) w) = w := by
    have hh := congrArg (fun L : ExteriorAmbient →L[ℝ] ExteriorAmbient => L w) hid
    simpa using hh
  rw [← map_smul]
  rw [sphereChartGraphNormal_firstVariation Y _ _ g v hd, hleft]

end SteklovLean.Realization.Finite


