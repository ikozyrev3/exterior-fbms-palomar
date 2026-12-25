module

public import SteklovLean.Realization.Finite.GraphCutoffL2

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite


def graphWeightedAreaExcess (f η : ℂ → ℝ) (z : ℂ) : ℝ :=
  (η z)^2*(heightGraphAreaDensity f z-1)

theorem graphWeightedAreaExcess_integrable {f η : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) (hη : ContDiff ℝ ∞ η)
    (hc : HasCompactSupport η) (hsupp : tsupport η ⊆ s) :
    Integrable (graphWeightedAreaExcess f η) := by
  have hi := compactTest_mul_integrable
    ((heightGraphAreaDensity_continuousOn hs hf).sub (continuousOn_const (c := (1 : ℝ))))
    (hη.continuous.mul hη.continuous) (hc.mul_right (f' := η))
    ((tsupport_mul_subset_left (f := η) (g := η)).trans hsupp)
  convert! hi using 1
  funext z
  simp [graphWeightedAreaExcess, pow_two, mul_comm]

theorem graphWeightedAreaExcess_le_energy (f η : ℂ → ℝ) (z : ℂ) :
    graphWeightedAreaExcess f η z ≤ heightGraphCutoffEnergy f η z := by
  have hsq := heightGraphAreaDensity_sq f z
  have hp := heightGraphAreaDensity_pos f z
  have hge := heightGraphAreaDensity_ge_one f z
  have hh : heightGraphAreaDensity f z-1 ≤
      ((fderiv ℝ f z 1)^2+(fderiv ℝ f z Complex.I)^2)/heightGraphAreaDensity f z := by
    apply (le_div_iff₀ hp).2
    nlinarith
  have hm := mul_le_mul_of_nonneg_left hh (sq_nonneg (η z))
  simpa only [graphWeightedAreaExcess, heightGraphCutoffEnergy, mul_div_assoc] using! hm

theorem heightGraphCutoffError_le_euclidean (f η : ℂ → ℝ) (c : ℝ) (z : ℂ) :
    heightGraphCutoffError f η c z ≤ graphCutoffEuclideanError (fun w ↦ f w-c) η z := by
  have hh := div_le_self
    (show 0 ≤ (f z-c)^2*((fderiv ℝ η z 1)^2+(fderiv ℝ η z Complex.I)^2) from by positivity)
    (heightGraphAreaDensity_ge_one f z)
  simpa only [heightGraphCutoffError, graphCutoffEuclideanError, graphHorizontalGradient_norm_sq] using! hh

open Bundle Manifold
open scoped Manifold
open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionPullbackMetric
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (F : C2Immersion 3 (M := M) (𝓡∂ 2))


/-- Cutoff area-excess bound whose right side depends on HEIGHT oscillation,
not the unknown height gradient or an ellipticity constant. -/
theorem ArticleExteriorMinimalSurface.graph_height_controlled_area_excess
    (S : ArticleExteriorMinimalSurface F) (G : RegularGraphEndPresentation F.toFun)
    (η : ℂ → ℝ) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (hsupp : tsupport η ⊆ {z : ℂ | G.radius < ‖z‖}) (c : ℝ) :
    (∫ z, graphWeightedAreaExcess G.height η z) ≤
      4*(∫ z, graphCutoffEuclideanError (fun w ↦ G.height w-c) η z) := by
  have hs := isOpen_complexExterior G.radius
  have hA := graphWeightedAreaExcess_integrable hs G.height_smooth hη hc hsupp
  have hE := heightGraphCutoffEnergy_integrable hs G.height_smooth hη hc hsupp
  have hH := heightGraphCutoffError_integrable hs G.height_smooth hη hc hsupp c
  have hR := graphCutoffEuclideanError_integrable hs
    (G.height_smooth.sub (contDiffOn_const (c := c))) hη hc hsupp
  have hi := integral_mono hA hE (graphWeightedAreaExcess_le_energy G.height η)
  have hcacc := S.graph_caccioppoli F G η hη hc hsupp c
  have herr := integral_mono hH hR (heightGraphCutoffError_le_euclidean G.height η c)
  linarith

end SteklovLean.Realization.Finite


