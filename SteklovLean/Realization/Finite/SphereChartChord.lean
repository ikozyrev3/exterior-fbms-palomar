module

public import SteklovLean.Realization.Finite.SphereChartAlgebra

@[expose] public section

noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace SteklovLean.Realization.Finite

theorem sphereChart_marked_chord_scalar (x y z d : ℝ)
    (hd : d = 1-x+(x^2+y^2+z^2)/4) (hD : d ≠ 0) :
    d * (((1-(x^2+y^2+z^2)/4)/d-1)^2+(y/d)^2+(z/d)^2) =
      x^2+y^2+z^2 := by
  field_simp [hD]
  rw [hd]
  ring

/-- Chordal distance from the marked sphere-chart point is exactly the
source Euclidean distance divided by the marked chart factor. -/
theorem sphereChart_marked_chord_distance_sq
    (Y : ExteriorAmbient) (hD : sphereChartDenom Y ≠ 0) :
    sphereChartDenom Y * ‖sphereChart Y - sphereChart 0‖ ^ 2 = ‖Y‖ ^ 2 := by
  have hnorm (X : ExteriorAmbient) := sphereChart_norm_sq_coords X
  have haxis : (sphereChartXAxis : ExteriorAmbient).ofLp 0 = 1 := by
    simp [sphereChartXAxis]
  have hside1 : (sphereChartXAxis : ExteriorAmbient).ofLp 1 = 0 := by
    simp [sphereChartXAxis]
  have hside2 : (sphereChartXAxis : ExteriorAmbient).ofLp 2 = 0 := by
    simp [sphereChartXAxis]
  have hYa := sphereChart_axis_coord_simplified Y hD
  have hY1 := sphereChart_other_coord Y 1 (by decide)
  have hY2 := sphereChart_other_coord Y 2 (by decide)
  rw [sphereChart_zero, hnorm (sphereChart Y - sphereChartXAxis),
    PiLp.sub_apply, PiLp.sub_apply, PiLp.sub_apply]
  rw [hYa, hY1, hY2, haxis, hside1, hside2, hnorm Y]
  simpa [sphereChartDenom] using
    sphereChart_marked_chord_scalar (Y.ofLp 0) (Y.ofLp 1) (Y.ofLp 2)
      (sphereChartDenom Y) (by
        simp only [sphereChartDenom]
        rw [hnorm Y])
      (by simpa [sphereChartDenom] using hD)

end SteklovLean.Realization.Finite


