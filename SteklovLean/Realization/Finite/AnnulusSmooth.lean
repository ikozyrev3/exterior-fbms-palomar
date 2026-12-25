module

public import SteklovLean.Realization.Finite.AnnulusCylinder

@[expose] public section

/-! Smoothness and injective actual manifold differential on the article carrier.
The standard boundary chart reads u = t-artanh c, so its ambient reading is
exactly the existing Mazet–Mendes reading. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Manifold
open scoped ContDiff Manifold
namespace SteklovLean.Realization.Finite
open FraserSargentProperEmbedding (HalfCylinder)
open FraserSargentHalfCylinderCharts (boundaryChart exists_boundaryChart)
open MazetMendesParametrization (Ambient)
local notation "Model2" => EuclideanSpace ℝ (Fin 2)

/-- Exact compatibility of standard boundary charts with the radial shift. -/
theorem annulusCylinderShift_chart (c a : ℝ) (p : EuclideanHalfSpace 2) :
    annulusCylinderShift c ((boundaryChart (Real.artanh c) a).symm p) =
      (boundaryChart 0 a).symm p := by
  apply Prod.ext
  · apply Subtype.ext
    change (Real.artanh c + p.1 0) - Real.artanh c = 0 + p.1 0
    ring
  · rfl

theorem annulusCylinderPosition_chart {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (a : ℝ) (p : EuclideanHalfSpace 2) :
    annulusCylinderPosition c ((boundaryChart (Real.artanh c) a).symm p) =
      MazetMendesParametrization.position (Real.arccos c) (p.1 0) (p.1 1) := by
  rw [annulusCylinderPosition_shift hc hc1, annulusCylinderShift_chart,
    MazetMendesHalfCylinder.chart_reading]

theorem annulusCylinderPosition_continuous {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    Continuous (annulusCylinderPosition c) := by
  rw [annulusCylinderPosition_eq_comp hc hc1]
  exact (MazetMendesHalfCylinder.continuous_position _).comp
    (annulusCylinderShift c).continuous

theorem annulusCylinderPosition_ext_reading {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (q : HalfCylinder (Real.artanh c)) (y : Model2) (hy : y ∈ range (𝓡∂ 2)) :
    writtenInExtChartAt (𝓡∂ 2) 𝓘(ℝ, Ambient) q (annulusCylinderPosition c) y =
      MazetMendesParametrization.position (Real.arccos c) (y 0) (y 1) := by
  have hinv : ((𝓡∂ 2).symm y).1 = y := (𝓡∂ 2).right_inv hy
  change annulusCylinderPosition c
    ((boundaryChart (Real.artanh c) (exists_boundaryChart (Real.artanh c) q).choose).symm
      ((𝓡∂ 2).symm y)) = _
  rw [annulusCylinderPosition_chart hc hc1, hinv]


theorem annulusCylinderPosition_mfderiv {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (q : HalfCylinder (Real.artanh c)) :
    mfderiv (𝓡∂ 2) 𝓘(ℝ, Ambient) (annulusCylinderPosition c) q =
      fderiv ℝ (fun y : Model2 => MazetMendesParametrization.position
        (Real.arccos c) (y 0) (y 1)) (extChartAt (𝓡∂ 2) q q) := by
  apply HasMFDerivAt.mfderiv
  refine ⟨(annulusCylinderPosition_continuous hc hc1).continuousAt, ?_⟩
  have hpoint : extChartAt (𝓡∂ 2) q q ∈ range (𝓡∂ 2) :=
    ⟨chartAt (EuclideanHalfSpace 2) q q, rfl⟩
  exact ((MazetMendesHalfCylinder.reading_smooth (Real.arccos c)).contDiffAt.differentiableAt
    (by simp)).hasFDerivAt.hasFDerivWithinAt.congr
    (fun y hy => annulusCylinderPosition_ext_reading hc hc1 q y hy)
    (annulusCylinderPosition_ext_reading hc hc1 q _ hpoint)


end SteklovLean.Realization.Finite


