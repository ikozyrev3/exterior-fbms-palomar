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

def graphLinearizedFlux (f u : ℂ → ℝ) (i : Fin 2) (z : ℂ) : ℝ :=
  ∑ j : Fin 2, heightGraphLinearizedMatrix f z i j * fderiv ℝ u z (complexCartesianVector j)

def graphLinearizedDivergence (f u : ℂ → ℝ) (z : ℂ) : ℝ :=
  ∑ i : Fin 2, fderiv ℝ (graphLinearizedFlux f u i) z (complexCartesianVector i)

theorem graph_directional_fderiv_commute {g : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hg : ContDiffOn ℝ ∞ g s) {z : ℂ} (hz : z ∈ s) (u v : ℂ) :
    fderiv ℝ (fun w ↦ fderiv ℝ g w u) z v =
      fderiv ℝ (fun w ↦ fderiv ℝ g w v) z u := by
  rw [heightHessian_slice_eq hs hg hz, heightHessian_slice_eq hs hg hz]
  exact ((hg.contDiffAt (hs.mem_nhds hz)).isSymmSndFDerivAt (by simp)).eq v u

theorem graphFluxDivergence_fderiv {f : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) {z : ℂ} (hz : z ∈ s) (v : ℂ) :
    fderiv ℝ (heightGraphFluxDivergence f) z v =
      ∑ i : Fin 2, fderiv ℝ (fun w ↦
        fderiv ℝ (heightGraphFluxComponent f (complexCartesianVector i)) w v) z
          (complexCartesianVector i) := by
  have h1 := heightGraphFluxComponent_contDiffOn hs hf (1 : ℂ)
  have hI := heightGraphFluxComponent_contDiffOn hs hf Complex.I
  have hd1 := (((h1.fderiv_of_isOpen hs (m := ∞) (by simp)).clm_apply
    (contDiffOn_const (c := (1 : ℂ)))).contDiffAt (hs.mem_nhds hz)).differentiableAt (by simp)
  have hdI := (((hI.fderiv_of_isOpen hs (m := ∞) (by simp)).clm_apply
    (contDiffOn_const (c := Complex.I))).contDiffAt (hs.mem_nhds hz)).differentiableAt (by simp)
  unfold heightGraphFluxDivergence
  rw [fderiv_fun_add hd1 hdI]
  simp only [add_apply, Fin.sum_univ_two, complexCartesianVector, Fin.isValue, ↓reduceIte]
  rw [graph_directional_fderiv_commute hs h1 hz 1 v,
    graph_directional_fderiv_commute hs hI hz Complex.I v]
  simp

/-- Actual chain rule for the density under the differentiated-flux matrix. -/
theorem graph_area_density_linearized_flux {f : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) {z : ℂ} (hz : z ∈ s) (i : Fin 2) :
    graphLinearizedFlux f (heightGraphAreaDensity f) i z =
      heightGraphFluxComponent f 1 z * fderiv ℝ (heightGraphFluxComponent f (complexCartesianVector i)) z 1 +
      heightGraphFluxComponent f Complex.I z *
        fderiv ℝ (heightGraphFluxComponent f (complexCartesianVector i)) z Complex.I := by
  have hsym := ((hf.contDiffAt (hs.mem_nhds hz)).isSymmSndFDerivAt (by simp)).eq Complex.I 1
  unfold graphLinearizedFlux
  simp_rw [heightGraphAreaDensity_fderiv hs hf hz]
  fin_cases i <;>
    simp [Fin.sum_univ_two, complexCartesianVector, heightGraphLinearizedMatrix,
      heightGraphPrincipalMatrix, heightGraphFluxComponent,
      heightGraphFlux_fderiv_one hs hf hz, heightGraphFlux_fderiv_I hs hf hz] <;>
    rw [hsym] <;> ring

/-- Strong density chain rule with the original differentiated equation
terms kept explicit until actual minimality is invoked. -/
theorem graph_area_density_divergence_formula {f : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) {z : ℂ} (hz : z ∈ s) :
    graphLinearizedDivergence f (heightGraphAreaDensity f) z =
      (∑ i : Fin 2, ∑ j : Fin 2,
        fderiv ℝ (heightGraphFluxComponent f (complexCartesianVector j)) z (complexCartesianVector i) *
        fderiv ℝ (heightGraphFluxComponent f (complexCartesianVector i)) z (complexCartesianVector j)) +
      heightGraphFluxComponent f 1 z*fderiv ℝ (heightGraphFluxDivergence f) z 1 +
      heightGraphFluxComponent f Complex.I z*fderiv ℝ (heightGraphFluxDivergence f) z Complex.I := by
  have hF (i : Fin 2) := heightGraphFluxComponent_contDiffOn hs hf (complexCartesianVector i)
  have hD (i : Fin 2) (u : ℂ) : DifferentiableAt ℝ (fun w ↦
      fderiv ℝ (heightGraphFluxComponent f (complexCartesianVector i)) w u) z :=
    ((((hF i).fderiv_of_isOpen hs (m := ∞) (by simp)).clm_apply
      (contDiffOn_const (c := u))).contDiffAt (hs.mem_nhds hz)).differentiableAt (by simp)
  have h1 := ((heightGraphFluxComponent_contDiffOn hs hf (1 : ℂ)).contDiffAt
    (hs.mem_nhds hz)).differentiableAt (by simp)
  have hI := ((heightGraphFluxComponent_contDiffOn hs hf Complex.I).contDiffAt
    (hs.mem_nhds hz)).differentiableAt (by simp)
  have hg (i : Fin 2) : graphLinearizedFlux f (heightGraphAreaDensity f) i =ᶠ[𝓝 z]
      (fun w ↦ heightGraphFluxComponent f 1 w *
        fderiv ℝ (heightGraphFluxComponent f (complexCartesianVector i)) w 1 +
        heightGraphFluxComponent f Complex.I w *
        fderiv ℝ (heightGraphFluxComponent f (complexCartesianVector i)) w Complex.I) := by
    filter_upwards [hs.mem_nhds hz] with w hw
    exact graph_area_density_linearized_flux hs hf hw i
  have he (i : Fin 2) : fderiv ℝ (graphLinearizedFlux f (heightGraphAreaDensity f) i) z
      (complexCartesianVector i) =
      fderiv ℝ (heightGraphFluxComponent f 1) z (complexCartesianVector i) *
        fderiv ℝ (heightGraphFluxComponent f (complexCartesianVector i)) z 1 +
      heightGraphFluxComponent f 1 z *
        fderiv ℝ (fun w ↦ fderiv ℝ (heightGraphFluxComponent f (complexCartesianVector i)) w 1) z (complexCartesianVector i) +
      fderiv ℝ (heightGraphFluxComponent f Complex.I) z (complexCartesianVector i) *
        fderiv ℝ (heightGraphFluxComponent f (complexCartesianVector i)) z Complex.I +
      heightGraphFluxComponent f Complex.I z *
        fderiv ℝ (fun w ↦ fderiv ℝ (heightGraphFluxComponent f (complexCartesianVector i)) w Complex.I) z (complexCartesianVector i) := by
    rw [(hg i).fderiv_eq (𝕜 := ℝ)]
    have hp := (h1.hasFDerivAt.mul (hD i 1).hasFDerivAt).add
      (hI.hasFDerivAt.mul (hD i Complex.I).hasFDerivAt)
    have hv := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L (complexCartesianVector i)) hp.fderiv
    convert! hv using 1 <;> simp only [add_apply, smul_apply, smul_eq_mul] <;> ring
  unfold graphLinearizedDivergence
  simp_rw [he, graphFluxDivergence_fderiv hs hf hz]
  simp [Fin.sum_univ_two, complexCartesianVector]
  <;> ring

def heightGraphHessianEnergyNumerator (f : ℂ → ℝ) (z : ℂ) : ℝ :=
  let a := fderiv ℝ f z 1
  let b := fderiv ℝ f z Complex.I
  let x := fderiv ℝ (fderiv ℝ f) z 1 1
  let y := fderiv ℝ (fderiv ℝ f) z 1 Complex.I
  let t := fderiv ℝ (fderiv ℝ f) z Complex.I Complex.I
  x^2+2*y^2+t^2+2*(b*x-a*y)^2+2*(b*y-a*t)^2+(b^2*x-2*a*b*y+a^2*t)^2

theorem heightGraphHessianEnergyNumerator_nonneg (f : ℂ → ℝ) (z : ℂ) :
    0 ≤ heightGraphHessianEnergyNumerator f z := by
  dsimp [heightGraphHessianEnergyNumerator]
  positivity

/-- The actual differentiated-flux trace is an explicit positive sum of
squares of ORIGINAL height Hessian coefficients. -/
theorem graph_flux_derivative_trace_eq_energy {f : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) {z : ℂ} (hz : z ∈ s) :
    (∑ i : Fin 2, ∑ j : Fin 2,
      fderiv ℝ (heightGraphFluxComponent f (complexCartesianVector j)) z (complexCartesianVector i) *
      fderiv ℝ (heightGraphFluxComponent f (complexCartesianVector i)) z (complexCartesianVector j)) =
      heightGraphHessianEnergyNumerator f z / heightGraphAreaDensity f z^6 := by
  have hsym := ((hf.contDiffAt (hs.mem_nhds hz)).isSymmSndFDerivAt (by simp)).eq Complex.I 1
  have hn := ne_of_gt (heightGraphAreaDensity_pos f z)
  simp [Fin.sum_univ_two, complexCartesianVector,
    heightGraphFlux_fderiv_one hs hf hz, heightGraphFlux_fderiv_I hs hf hz]
  rw [hsym]
  dsimp [heightGraphHessianEnergyNumerator]
  field_simp [hn]
  <;> ring

open Bundle Manifold
open scoped Manifold
open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionPullbackMetric
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (F : C2Immersion 3 (M := M) (𝓡∂ 2))

/-- Differentiate the ORIGINAL zero-divergence equation on its actual open germ. -/
theorem ArticleExteriorMinimalSurface.graph_flux_divergence_fderiv_zero
    (S : ArticleExteriorMinimalSurface F) (G : RegularGraphEndPresentation F.toFun)
    (z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}}) (v : ℂ) :
    fderiv ℝ (heightGraphFluxDivergence G.height) z.1 v = 0 := by
  have he : heightGraphFluxDivergence G.height =ᶠ[𝓝 z.1] (fun _ ↦ (0 : ℝ)) := by
    filter_upwards [(isOpen_complexExterior G.radius).mem_nhds z.2] with w hw
    exact S.graph_flux_divergence_zero F G ⟨w, hw⟩
  rw [he.fderiv_eq (𝕜 := ℝ)]
  simp


/-- Original minimality gives the precise strong density equation. -/
theorem ArticleExteriorMinimalSurface.graph_area_density_strong_identity
    (S : ArticleExteriorMinimalSurface F) (G : RegularGraphEndPresentation F.toFun)
    (z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}}) :
    graphLinearizedDivergence G.height (heightGraphAreaDensity G.height) z.1 =
      heightGraphHessianEnergyNumerator G.height z.1/heightGraphAreaDensity G.height z.1^6 := by
  rw [graph_area_density_divergence_formula (isOpen_complexExterior G.radius) G.height_smooth z.2,
    graph_flux_derivative_trace_eq_energy (isOpen_complexExterior G.radius) G.height_smooth z.2,
    S.graph_flux_divergence_fderiv_zero F G z 1,
    S.graph_flux_divergence_fderiv_zero F G z Complex.I]
  ring


end SteklovLean.Realization.Finite


