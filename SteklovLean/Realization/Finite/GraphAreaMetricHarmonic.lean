module

public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import SteklovLean.Realization.Finite.GraphDerivativeEquation

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff BigOperators
namespace SteklovLean.Realization.Finite

/-- Genuine area density times the inverse ACTUAL induced Gram matrix. -/
def graphAreaMetricMatrix (f : ℂ → ℝ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j ↦ heightGraphAreaDensity f z * (heightGraphMetricMatrix (fderiv ℝ f z))⁻¹ i j

theorem graphAreaMetricMatrix_eq_principal (f : ℂ → ℝ) (z : ℂ) (i j : Fin 2) :
    graphAreaMetricMatrix f z i j =
      heightGraphPrincipalMatrix (fderiv ℝ f z) i j/heightGraphAreaDensity f z := by
  have hh := heightGraphPrincipalMatrix_eq_det_mul_inverse (fderiv ℝ f z) i j
  rw [heightGraphMetricMatrix_det, ← heightGraphAreaDensity_sq] at hh
  unfold graphAreaMetricMatrix
  rw [hh]
  field_simp [ne_of_gt (heightGraphAreaDensity_pos f z)]

theorem graphAreaMetricMatrix_eq_linearized (f : ℂ → ℝ) (z : ℂ) (i j : Fin 2) :
    graphAreaMetricMatrix f z i j =
      heightGraphAreaDensity f z^2*heightGraphLinearizedMatrix f z i j := by
  rw [graphAreaMetricMatrix_eq_principal]
  unfold heightGraphLinearizedMatrix
  field_simp [ne_of_gt (heightGraphAreaDensity_pos f z)]
  <;> ring

/-- The exact coefficient identity responsible for harmonic coordinates. -/
theorem graphAreaMetricMatrix_eq_density_flux (f : ℂ → ℝ) (z : ℂ) (i j : Fin 2) :
    graphAreaMetricMatrix f z i j = heightGraphAreaDensity f z*(if i=j then 1 else 0)-
      (fderiv ℝ f z (complexCartesianVector j))*heightGraphFluxComponent f (complexCartesianVector i) z := by
  rw [graphAreaMetricMatrix_eq_principal]
  have hn := ne_of_gt (heightGraphAreaDensity_pos f z)
  have hsq := heightGraphAreaDensity_sq f z
  fin_cases i <;> fin_cases j <;>
    simp [heightGraphPrincipalMatrix, heightGraphFluxComponent, complexCartesianVector] <;>
    field_simp [hn] <;> nlinarith [hsq]

theorem heightGraphAreaDensity_contDiffOn {f : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) : ContDiffOn ℝ ∞ (heightGraphAreaDensity f) s := by
  have hD := hf.fderiv_of_isOpen hs (m := ∞) (by simp)
  have ha := hD.clm_apply (contDiffOn_const (c := (1 : ℂ)))
  have hb := hD.clm_apply (contDiffOn_const (c := Complex.I))
  exact (((contDiffOn_const.add (ha.pow 2)).add (hb.pow 2)).sqrt (by
    intro z _
    change 1+(fderiv ℝ f z 1)^2+(fderiv ℝ f z Complex.I)^2 ≠ 0
    positivity))

theorem graphAreaMetricMatrix_contDiffOn {f : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) (i j : Fin 2) :
    ContDiffOn ℝ ∞ (fun z ↦ graphAreaMetricMatrix f z i j) s := by
  have he : (fun z ↦ graphAreaMetricMatrix f z i j) =
      fun z ↦ heightGraphAreaDensity f z*(if i=j then 1 else 0)-
        (fderiv ℝ f z (complexCartesianVector j))*heightGraphFluxComponent f (complexCartesianVector i) z :=
    funext (fun z ↦ graphAreaMetricMatrix_eq_density_flux f z i j)
  rw [he]
  exact ((heightGraphAreaDensity_contDiffOn hs hf).mul contDiffOn_const).sub
    (((hf.fderiv_of_isOpen hs (m := ∞) (by simp)).clm_apply contDiffOn_const).mul
      (heightGraphFluxComponent_contDiffOn hs hf _))

theorem graphAreaMetricMatrix_fderiv {f : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) {z : ℂ} (hz : z ∈ s)
    (i j : Fin 2) (v : ℂ) :
    fderiv ℝ (fun w ↦ graphAreaMetricMatrix f w i j) z v =
      fderiv ℝ (heightGraphAreaDensity f) z v*(if i=j then 1 else 0)-
      fderiv ℝ (fderiv ℝ f) z v (complexCartesianVector j)*
        heightGraphFluxComponent f (complexCartesianVector i) z-
      (fderiv ℝ f z (complexCartesianVector j))*
        fderiv ℝ (heightGraphFluxComponent f (complexCartesianVector i)) z v := by
  have hW := ((heightGraphAreaDensity_contDiffOn hs hf).contDiffAt (hs.mem_nhds hz)).differentiableAt (by simp)
  have hu := ((((hf.fderiv_of_isOpen hs (m := ∞) (by simp)).clm_apply
    (contDiffOn_const (c := complexCartesianVector j))).contDiffAt (hs.mem_nhds hz))).differentiableAt (by simp)
  have hF := ((heightGraphFluxComponent_contDiffOn hs hf (complexCartesianVector i)).contDiffAt
    (hs.mem_nhds hz)).differentiableAt (by simp)
  have hh := (hW.hasFDerivAt.mul_const (if i=j then (1 : ℝ) else 0)).sub
    (hu.hasFDerivAt.mul hF.hasFDerivAt)
  have he := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L v) hh.fderiv
  have heq : (fun w ↦ graphAreaMetricMatrix f w i j) =
      fun w ↦ heightGraphAreaDensity f w*(if i=j then 1 else 0)-
        (fderiv ℝ f w (complexCartesianVector j))*heightGraphFluxComponent f (complexCartesianVector i) w :=
    funext (fun w ↦ graphAreaMetricMatrix_eq_density_flux f w i j)
  rw [heq]
  convert! he using 1 <;> simp only [sub_apply, add_apply, smul_apply, smul_eq_mul] <;>
    rw [heightHessian_slice_eq hs hf hz] <;> ring

theorem graphAreaMetricMatrix_column_divergence {f : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) {z : ℂ} (hz : z ∈ s) (j : Fin 2) :
    (∑ i : Fin 2, fderiv ℝ (fun w ↦ graphAreaMetricMatrix f w i j) z (complexCartesianVector i)) =
      -(fderiv ℝ f z (complexCartesianVector j))*heightGraphFluxDivergence f z := by
  have hsym := ((hf.contDiffAt (hs.mem_nhds hz)).isSymmSndFDerivAt (by simp)).eq Complex.I 1
  simp_rw [graphAreaMetricMatrix_fderiv hs hf hz]
  fin_cases j <;> simp [Fin.sum_univ_two, complexCartesianVector, heightGraphFluxDivergence,
    heightGraphAreaDensity_fderiv hs hf hz, heightGraphFluxComponent] <;> rw [hsym] <;> ring

def graphAreaMetricFlux (f u : ℂ → ℝ) (i : Fin 2) (z : ℂ) : ℝ :=
  ∑ j : Fin 2, graphAreaMetricMatrix f z i j*fderiv ℝ u z (complexCartesianVector j)

def graphAreaMetricDivergence (f u : ℂ → ℝ) (z : ℂ) : ℝ :=
  ∑ i : Fin 2, fderiv ℝ (graphAreaMetricFlux f u i) z (complexCartesianVector i)

theorem graphAreaMetricFlux_height (f : ℂ → ℝ) (i : Fin 2) (z : ℂ) :
    graphAreaMetricFlux f f i z = heightGraphFluxComponent f (complexCartesianVector i) z := by
  unfold graphAreaMetricFlux
  simp_rw [graphAreaMetricMatrix_eq_principal]
  fin_cases i <;> simp [Fin.sum_univ_two, complexCartesianVector,
    heightGraphPrincipalMatrix, heightGraphFluxComponent] <;> ring


/-- Full divergence expansion; no zero-column or harmonicity condition is
silently inserted into the generic formula. -/
theorem graphAreaMetricDivergence_trace_drift {f u : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) (hu : ContDiffOn ℝ ∞ u s)
    {z : ℂ} (hz : z ∈ s) :
    graphAreaMetricDivergence f u z =
      (∑ i : Fin 2, ∑ j : Fin 2, graphAreaMetricMatrix f z i j *
        fderiv ℝ (fderiv ℝ u) z (complexCartesianVector i) (complexCartesianVector j)) +
      (∑ j : Fin 2, (∑ i : Fin 2, fderiv ℝ (fun w ↦ graphAreaMetricMatrix f w i j) z
        (complexCartesianVector i))*fderiv ℝ u z (complexCartesianVector j)) := by
  have hB (i j : Fin 2) := ((graphAreaMetricMatrix_contDiffOn hs hf i j).contDiffAt
    (hs.mem_nhds hz)).differentiableAt (by simp)
  have hU (j : Fin 2) := ((((hu.fderiv_of_isOpen hs (m := ∞) (by simp)).clm_apply
    (contDiffOn_const (c := complexCartesianVector j))).contDiffAt (hs.mem_nhds hz))).differentiableAt (by simp)
  have he (i : Fin 2) : fderiv ℝ (graphAreaMetricFlux f u i) z (complexCartesianVector i) =
      ∑ j : Fin 2, (fderiv ℝ (fun w ↦ graphAreaMetricMatrix f w i j) z (complexCartesianVector i)*
        fderiv ℝ u z (complexCartesianVector j) + graphAreaMetricMatrix f z i j *
        fderiv ℝ (fderiv ℝ u) z (complexCartesianVector i) (complexCartesianVector j)) := by
    have hp := ((hB i 0).hasFDerivAt.mul (hU 0).hasFDerivAt).add
      ((hB i 1).hasFDerivAt.mul (hU 1).hasFDerivAt)
    have hv := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L (complexCartesianVector i)) hp.fderiv
    unfold graphAreaMetricFlux
    simp only [Fin.sum_univ_two]
    convert! hv using 1 <;> simp only [add_apply, smul_apply, smul_eq_mul] <;>
      rw [heightHessian_slice_eq hs hu hz, heightHessian_slice_eq hs hu hz] <;> ring
  unfold graphAreaMetricDivergence
  simp_rw [he]
  simp only [Fin.sum_univ_two]
  ring

open Bundle Manifold
open scoped Manifold
open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionPullbackMetric
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (F : C2Immersion 3 (M := M) (𝓡∂ 2))

/-- Actual inverse-metric area coefficients have zero column divergence,
derived from the ORIGINAL source minimality. -/
theorem ArticleExteriorMinimalSurface.graph_area_metric_columns_zero
    (S : ArticleExteriorMinimalSurface F) (G : RegularGraphEndPresentation F.toFun)
    (z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}}) (j : Fin 2) :
    (∑ i : Fin 2, fderiv ℝ (fun w ↦ graphAreaMetricMatrix G.height w i j) z.1 (complexCartesianVector i)) = 0 := by
  rw [graphAreaMetricMatrix_column_divergence (isOpen_complexExterior G.radius) G.height_smooth z.2,
    S.graph_flux_divergence_zero F G z]
  ring

/-- Original height is harmonic for the ACTUAL graph area-metric operator. -/
theorem ArticleExteriorMinimalSurface.graph_height_area_metric_harmonic
    (S : ArticleExteriorMinimalSurface F) (G : RegularGraphEndPresentation F.toFun)
    (z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}}) :
    graphAreaMetricDivergence G.height G.height z.1 = 0 := by
  have he (i : Fin 2) : graphAreaMetricFlux G.height G.height i =
      heightGraphFluxComponent G.height (complexCartesianVector i) := funext (graphAreaMetricFlux_height _ i)
  unfold graphAreaMetricDivergence
  simp_rw [he]
  have hz := S.graph_flux_divergence_zero F G z
  simpa [Fin.sum_univ_two, complexCartesianVector, heightGraphFluxDivergence] using! hz


/-- The original operator has no coordinate drift, DERIVED from actual
source minimality, so it is exactly inverse-metric Hessian contraction. -/
theorem ArticleExteriorMinimalSurface.graph_area_metric_divergence_eq_trace
    (S : ArticleExteriorMinimalSurface F) (G : RegularGraphEndPresentation F.toFun)
    (u : ℂ → ℝ) (hu : ContDiffOn ℝ ∞ u {w : ℂ | G.radius < ‖w‖})
    (z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}}) :
    graphAreaMetricDivergence G.height u z.1 =
      ∑ i : Fin 2, ∑ j : Fin 2, graphAreaMetricMatrix G.height z.1 i j *
        fderiv ℝ (fderiv ℝ u) z.1 (complexCartesianVector i) (complexCartesianVector j) := by
  rw [graphAreaMetricDivergence_trace_drift (isOpen_complexExterior G.radius) G.height_smooth hu z.2]
  simp_rw [S.graph_area_metric_columns_zero F G z]
  simp

end SteklovLean.Realization.Finite


