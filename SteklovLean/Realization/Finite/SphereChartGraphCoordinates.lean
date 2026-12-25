module

public import SteklovLean.Realization.Finite.ArticleGraphChangeCore
public import SteklovLean.Realization.Finite.SphereChartGraphFrame

@[expose] public section

/-! Horizontal and vertical coordinates of the raw sphere-chart graph. -/
noncomputable section
set_option autoImplicit false
open scoped BigOperators
namespace SteklovLean.Realization.Finite
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The actual horizontal coordinate projection of the raw chart. -/
def sphereChartHorizontalProjection : ExteriorAmbient →L[ℝ] Plane where
  toLinearMap :=
    { toFun := fun z => WithLp.toLp 2 ![z 0, z 1]
      map_add' := by
        intro x y
        apply PiLp.ext
        intro i
        fin_cases i <;> simp
      map_smul' := by
        intro a x
        apply PiLp.ext
        intro i
        fin_cases i <;> simp }
  cont := by
    fun_prop

/-- The vertical coordinate projection of the raw chart. -/
def sphereChartVerticalProjection : ExteriorAmbient →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 3 => ℝ) 2

/-- Paired coordinates of a point in the raw chart. -/
def sphereChartGraphCoordinates : ExteriorAmbient →L[ℝ] (Plane × ℝ) :=
  sphereChartHorizontalProjection.prod sphereChartVerticalProjection

theorem sphereChartGraphCoordinates_horizontal (x : Plane) :
    sphereChartGraphCoordinates (sphereChartHorizontalInclusion x) = (x,0) := by
  apply Prod.ext
  · apply PiLp.ext
    intro i
    fin_cases i <;> simp [sphereChartGraphCoordinates, sphereChartHorizontalProjection,
      sphereChartHorizontalInclusion]
  · simp [sphereChartGraphCoordinates, sphereChartVerticalProjection,
      sphereChartHorizontalInclusion]

theorem sphereChartGraphCoordinates_vertical :
    sphereChartGraphCoordinates sphereChartVertical = (0,1) := by
  apply Prod.ext
  · apply PiLp.ext
    intro i
    fin_cases i <;> simp [sphereChartGraphCoordinates, sphereChartHorizontalProjection,
      sphereChartVertical, EuclideanSpace.single, PiLp.single_apply]
  · simp [sphereChartGraphCoordinates, sphereChartVerticalProjection,
      sphereChartVertical, EuclideanSpace.single]

theorem sphereChartGraphCoordinates_firstVariation (g : Plane) (v : ℝ) :
    sphereChartGraphCoordinates
      (sphereChartHorizontalInclusion (articleGraphChangeFirstVariation g v).1 +
        (articleGraphChangeFirstVariation g v).2 • sphereChartVertical) =
      articleGraphChangeFirstVariation g v := by
  rw [map_add, map_smul, sphereChartGraphCoordinates_horizontal, sphereChartGraphCoordinates_vertical]
  apply Prod.ext <;> simp

end SteklovLean.Realization.Finite


