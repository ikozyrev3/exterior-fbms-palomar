module

public import SteklovLean.Realization.Finite.GraphAreaMetricHarmonic
public import SteklovLean.Realization.Finite.GraphLinearizedBilinear
public import SteklovLean.Realization.Finite.GraphStrongLinearization

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff BigOperators
namespace SteklovLean.Realization.Finite

theorem graphAreaMetricFlux_eq_scaled_linearized (f u : ℂ → ℝ) (i : Fin 2) (z : ℂ) :
    graphAreaMetricFlux f u i z = heightGraphAreaDensity f z^2*graphLinearizedFlux f u i z := by
  unfold graphAreaMetricFlux graphLinearizedFlux
  simp_rw [graphAreaMetricMatrix_eq_linearized]
  simp only [Fin.sum_univ_two]
  ring

theorem graphLinearizedFlux_gradient_pair (f u : ℂ → ℝ) (z : ℂ) :
    (∑ i : Fin 2, fderiv ℝ u z (complexCartesianVector i)*graphLinearizedFlux f u i z) =
      heightGraphLinearizedBilinear f z (graphHorizontalGradient u z) (graphHorizontalGradient u z) := by
  rw [heightGraphLinearizedBilinear_eq_matrix]
  simp [Fin.sum_univ_two, graphLinearizedFlux, graphHorizontalGradient, complexCartesianVector]
  <;> ring

theorem graphLinearizedFlux_density_contDiffOn {f : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) (i : Fin 2) :
    ContDiffOn ℝ ∞ (graphLinearizedFlux f (heightGraphAreaDensity f) i) s := by
  have hF := heightGraphFluxComponent_contDiffOn hs hf (complexCartesianVector i)
  have hd1 := (hF.fderiv_of_isOpen hs (m := ∞) (by simp)).clm_apply (contDiffOn_const (c := (1 : ℂ)))
  have hdI := (hF.fderiv_of_isOpen hs (m := ∞) (by simp)).clm_apply (contDiffOn_const (c := Complex.I))
  have hh := ((heightGraphFluxComponent_contDiffOn hs hf (1 : ℂ)).mul hd1).add
    ((heightGraphFluxComponent_contDiffOn hs hf Complex.I).mul hdI)
  exact hh.congr (fun z hz ↦ graph_area_density_linearized_flux hs hf hz i)

/-- Exact passage between the two ORIGINAL density operators. -/
theorem graphAreaMetricDivergence_density_scaled {f : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) {z : ℂ} (hz : z ∈ s) :
    graphAreaMetricDivergence f (heightGraphAreaDensity f) z =
      heightGraphAreaDensity f z^2*graphLinearizedDivergence f (heightGraphAreaDensity f) z +
      2*heightGraphAreaDensity f z*heightGraphLinearizedBilinear f z
        (graphHorizontalGradient (heightGraphAreaDensity f) z)
        (graphHorizontalGradient (heightGraphAreaDensity f) z) := by
  have hW := ((heightGraphAreaDensity_contDiffOn hs hf).contDiffAt (hs.mem_nhds hz)).differentiableAt (by simp)
  have he (i : Fin 2) : fderiv ℝ (graphAreaMetricFlux f (heightGraphAreaDensity f) i) z
      (complexCartesianVector i) =
      heightGraphAreaDensity f z^2*fderiv ℝ (graphLinearizedFlux f (heightGraphAreaDensity f) i) z (complexCartesianVector i) +
      2*heightGraphAreaDensity f z*fderiv ℝ (heightGraphAreaDensity f) z (complexCartesianVector i)*
        graphLinearizedFlux f (heightGraphAreaDensity f) i z := by
    have hQ := ((graphLinearizedFlux_density_contDiffOn hs hf i).contDiffAt
      (hs.mem_nhds hz)).differentiableAt (by simp)
    have hp := (hW.hasFDerivAt.pow 2).mul hQ.hasFDerivAt
    have hv := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L (complexCartesianVector i)) hp.fderiv
    have hfunc : graphAreaMetricFlux f (heightGraphAreaDensity f) i =
        (fun w ↦ heightGraphAreaDensity f w^2*graphLinearizedFlux f (heightGraphAreaDensity f) i w) :=
      funext (fun w ↦ graphAreaMetricFlux_eq_scaled_linearized f _ i w)
    rw [hfunc]
    convert! hv using 1 <;> simp only [add_apply, smul_apply, smul_eq_mul] <;> simp <;> ring
  unfold graphAreaMetricDivergence graphLinearizedDivergence
  simp_rw [he]
  rw [← graphLinearizedFlux_gradient_pair]
  simp only [Fin.sum_univ_two]
  ring


open Bundle Manifold
open scoped Manifold
open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionPullbackMetric
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (F : C2Immersion 3 (M := M) (𝓡∂ 2))

/-- Strong nonlinear density identity in the ACTUAL area-metric operator. -/
theorem ArticleExteriorMinimalSurface.graph_density_area_metric_identity
    (S : ArticleExteriorMinimalSurface F) (G : RegularGraphEndPresentation F.toFun)
    (z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}}) :
    graphAreaMetricDivergence G.height (heightGraphAreaDensity G.height) z.1 =
      heightGraphHessianEnergyNumerator G.height z.1/heightGraphAreaDensity G.height z.1^4 +
      2*heightGraphAreaDensity G.height z.1*heightGraphLinearizedBilinear G.height z.1
        (graphHorizontalGradient (heightGraphAreaDensity G.height) z.1)
        (graphHorizontalGradient (heightGraphAreaDensity G.height) z.1) := by
  rw [graphAreaMetricDivergence_density_scaled (isOpen_complexExterior G.radius) G.height_smooth z.2,
    S.graph_area_density_strong_identity F G z]
  field_simp [ne_of_gt (heightGraphAreaDensity_pos G.height z.1)]
  <;> ring


end SteklovLean.Realization.Finite


