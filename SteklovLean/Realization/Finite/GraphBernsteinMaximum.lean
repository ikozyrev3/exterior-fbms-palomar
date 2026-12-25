module

public import Mathlib.Analysis.Calculus.DerivativeTest
public import SteklovLean.Realization.Finite.GraphDensityJacobi

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff BigOperators
namespace SteklovLean.Realization.Finite

def graphAreaMetricPair (f u v : ℂ → ℝ) (z : ℂ) : ℝ :=
  ∑ i : Fin 2, fderiv ℝ u z (complexCartesianVector i)*graphAreaMetricFlux f v i z

theorem graphAreaMetricPair_eq_linearized (f u v : ℂ → ℝ) (z : ℂ) :
    graphAreaMetricPair f u v z = heightGraphAreaDensity f z^2 *
      heightGraphLinearizedBilinear f z (graphHorizontalGradient u z) (graphHorizontalGradient v z) := by
  rw [heightGraphLinearizedBilinear_eq_matrix]
  unfold graphAreaMetricPair graphAreaMetricFlux
  simp_rw [graphAreaMetricMatrix_eq_linearized]
  simp [Fin.sum_univ_two, graphHorizontalGradient, complexCartesianVector]
  <;> ring

theorem graphAreaMetricPair_symm (f u v : ℂ → ℝ) (z : ℂ) :
    graphAreaMetricPair f u v z = graphAreaMetricPair f v u z := by
  rw [graphAreaMetricPair_eq_linearized, graphAreaMetricPair_eq_linearized,
    heightGraphLinearizedBilinear_symm]

theorem graphAreaMetricFlux_contDiffOn {f u : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) (hu : ContDiffOn ℝ ∞ u s) (i : Fin 2) :
    ContDiffOn ℝ ∞ (graphAreaMetricFlux f u i) s := by
  have hD (j : Fin 2) := (hu.fderiv_of_isOpen hs (m := ∞) (by simp)).clm_apply
    (contDiffOn_const (c := complexCartesianVector j))
  unfold graphAreaMetricFlux
  simp only [Fin.sum_univ_two]
  exact ((graphAreaMetricMatrix_contDiffOn hs hf i 0).mul (hD 0)).add
    ((graphAreaMetricMatrix_contDiffOn hs hf i 1).mul (hD 1))

theorem graphAreaMetricFlux_product {f u v : ℂ → ℝ} {z : ℂ}
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) (i : Fin 2) :
    graphAreaMetricFlux f (fun w ↦ u w*v w) i z =
      u z*graphAreaMetricFlux f v i z+v z*graphAreaMetricFlux f u i z := by
  unfold graphAreaMetricFlux
  rw [fderiv_fun_mul hu hv]
  simp only [add_apply, smul_apply, smul_eq_mul, Fin.sum_univ_two]
  ring

theorem graphAreaMetricDivergence_product {f u v : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) (hu : ContDiffOn ℝ ∞ u s)
    (hv : ContDiffOn ℝ ∞ v s) {z : ℂ} (hz : z ∈ s) :
    graphAreaMetricDivergence f (fun w ↦ u w*v w) z =
      u z*graphAreaMetricDivergence f v z+v z*graphAreaMetricDivergence f u z+
        2*graphAreaMetricPair f u v z := by
  have hud := (hu.contDiffAt (hs.mem_nhds hz)).differentiableAt (by simp)
  have hvd := (hv.contDiffAt (hs.mem_nhds hz)).differentiableAt (by simp)
  have he (i : Fin 2) : graphAreaMetricFlux f (fun w ↦ u w*v w) i =ᶠ[𝓝 z]
      (fun w ↦ u w*graphAreaMetricFlux f v i w+v w*graphAreaMetricFlux f u i w) := by
    filter_upwards [hs.mem_nhds hz] with w hw
    exact graphAreaMetricFlux_product
      ((hu.contDiffAt (hs.mem_nhds hw)).differentiableAt (by simp))
      ((hv.contDiffAt (hs.mem_nhds hw)).differentiableAt (by simp)) i
  have hval (i : Fin 2) : fderiv ℝ (graphAreaMetricFlux f (fun w ↦ u w*v w) i) z (complexCartesianVector i) =
      u z*fderiv ℝ (graphAreaMetricFlux f v i) z (complexCartesianVector i)+
      v z*fderiv ℝ (graphAreaMetricFlux f u i) z (complexCartesianVector i)+
      fderiv ℝ u z (complexCartesianVector i)*graphAreaMetricFlux f v i z+
      fderiv ℝ v z (complexCartesianVector i)*graphAreaMetricFlux f u i z := by
    have hFu := ((graphAreaMetricFlux_contDiffOn hs hf hu i).contDiffAt (hs.mem_nhds hz)).differentiableAt (by simp)
    have hFv := ((graphAreaMetricFlux_contDiffOn hs hf hv i).contDiffAt (hs.mem_nhds hz)).differentiableAt (by simp)
    have hp := (hud.hasFDerivAt.mul hFv.hasFDerivAt).add (hvd.hasFDerivAt.mul hFu.hasFDerivAt)
    have hh := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L (complexCartesianVector i)) hp.fderiv
    rw [(he i).fderiv_eq (𝕜 := ℝ)]
    convert! hh using 1 <;> simp only [add_apply, smul_apply, smul_eq_mul] <;> ring
  have hsym := graphAreaMetricPair_symm f u v z
  unfold graphAreaMetricDivergence
  simp_rw [hval]
  unfold graphAreaMetricPair at hsym ⊢
  simp only [Fin.sum_univ_two] at hsym ⊢
  linarith

/-- Criticality of the actual product determines the actual derivative of eta. -/
theorem graph_density_product_critical_pair {f η : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) (hη : ContDiffOn ℝ ∞ η s)
    {z : ℂ} (hz : z ∈ s)
    (hcrit : fderiv ℝ (fun w ↦ η w*heightGraphAreaDensity f w) z = 0) :
    graphAreaMetricPair f η (heightGraphAreaDensity f) z =
      -η z/heightGraphAreaDensity f z*graphAreaMetricPair f (heightGraphAreaDensity f) (heightGraphAreaDensity f) z := by
  have hηd := (hη.contDiffAt (hs.mem_nhds hz)).differentiableAt (by simp)
  have hWd := heightGraphAreaDensity_differentiableAt hs hf hz
  have hh := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L) hcrit
  rw [fderiv_fun_mul hηd hWd] at hh
  have he (v : ℂ) : fderiv ℝ η z v = -η z/heightGraphAreaDensity f z*fderiv ℝ (heightGraphAreaDensity f) z v := by
    have hv := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L v) hh
    simp only [add_apply, smul_apply, smul_eq_mul, zero_apply] at hv
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff (ne_of_gt (heightGraphAreaDensity_pos f z))).mpr
    nlinarith
  unfold graphAreaMetricPair
  simp_rw [he]
  simp only [Fin.sum_univ_two]
  ring

/-- At a local maximum the actual second derivative on the real line is
nonpositive; local constancy handles the non-strict extremum case. -/
theorem localMax_second_deriv_nonpos {g : ℝ → ℝ} {t : ℝ}
    (hg : ContinuousAt g t) (hmax : IsLocalMax g t) : deriv (deriv g) t ≤ 0 := by
  by_contra hn
  have hp : 0 < deriv (deriv g) t := lt_of_not_ge hn
  have hmin := isLocalMin_of_deriv_deriv_pos hp hmax.deriv_eq_zero hg
  have he : g =ᶠ[𝓝 t] (fun _ ↦ g t) := by
    filter_upwards [hmax, hmin] with x hx hy
    exact le_antisymm hx hy
  have hd := he.deriv.deriv_eq
  rw [show deriv (fun _ : ℝ ↦ g t) = (fun _ ↦ (0 : ℝ)) by funext x; simp] at hd
  simp only [deriv_const] at hd
  linarith

theorem localMax_hessian_nonpos {u : ℂ → ℝ} {z : ℂ}
    (hu : ContDiffAt ℝ 2 u z) (hmax : IsLocalMax u z) (v : ℂ) :
    fderiv ℝ (fderiv ℝ u) z v v ≤ 0 := by
  let g : ℝ → ℂ := fun t ↦ z+t • v
  have hg : ContDiffAt ℝ 2 g 0 := contDiffAt_const.add (contDiffAt_id.smul_const v)
  have h0 : g 0 = z := by simp [g]
  have hd (t : ℝ) : fderiv ℝ g t 1 = v := by
    have hh := (((hasDerivAt_id t).smul_const v).const_add z).hasFDerivAt.fderiv
    simpa [g] using! congrArg (fun L : ℝ →L[ℝ] ℂ ↦ L 1) hh
  have he : (fun t : ℝ ↦ fderiv ℝ g t 1) = (fun _ ↦ v) := funext hd
  have hc := secondDerivative_comp_at (f := u) (g := g) (x := (0 : ℝ))
    (by simpa only [h0] using! hu) hg 1 1
  rw [he] at hc
  simp only [fderiv_const, zero_apply, map_zero, zero_add, hd, h0] at hc
  have he0 : fderiv ℝ (fun _ : ℝ ↦ v) 0 = 0 := (hasFDerivAt_const v (0 : ℝ)).fderiv
  rw [he0] at hc
  simp only [zero_apply, map_zero, zero_add] at hc
  change deriv (deriv (u ∘ g)) 0 = _ at hc
  have hmx : IsLocalMax (u ∘ g) 0 :=
    (show IsLocalMax u (g 0) by simpa only [h0] using hmax).comp_continuous hg.continuousAt
  have hcont : ContinuousAt (u ∘ g) 0 :=
    (show ContinuousAt u (g 0) by simpa only [h0] using hu.continuousAt).comp hg.continuousAt
  have hh := localMax_second_deriv_nonpos hcont hmx
  rwa [hc] at hh

theorem complex_bilinear_diagonal_coordinates (H : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (v : ℂ) :
    H v v = v.re^2*H 1 1+v.re*v.im*(H 1 Complex.I+H Complex.I 1)+v.im^2*H Complex.I Complex.I := by
  have hv : v = v.re • (1 : ℂ)+v.im • Complex.I := by apply Complex.ext <;> simp
  calc
    _ = H (v.re • (1 : ℂ)+v.im • Complex.I) (v.re • (1 : ℂ)+v.im • Complex.I) := by rw [← hv]
    _ = _ := by
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
      ring

/-- The genuine positive trace is a sum of three actual directional Hessians. -/
theorem graphAreaMetric_hessian_trace_decomposition (f : ℂ → ℝ) (z : ℂ)
    (H : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) :
    (∑ i : Fin 2, ∑ j : Fin 2, graphAreaMetricMatrix f z i j *
      H (complexCartesianVector i) (complexCartesianVector j)) =
    (H 1 1+H Complex.I Complex.I+
      H (⟨fderiv ℝ f z Complex.I, -fderiv ℝ f z 1⟩ : ℂ)
        (⟨fderiv ℝ f z Complex.I, -fderiv ℝ f z 1⟩ : ℂ))/heightGraphAreaDensity f z := by
  rw [complex_bilinear_diagonal_coordinates H (⟨fderiv ℝ f z Complex.I, -fderiv ℝ f z 1⟩ : ℂ)]
  simp_rw [graphAreaMetricMatrix_eq_principal]
  simp [Fin.sum_univ_two, heightGraphPrincipalMatrix, complexCartesianVector]
  <;> ring

open Bundle Manifold
open scoped Manifold
open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionPullbackMetric
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (F : C2Immersion 3 (M := M) (𝓡∂ 2))

/-- Exact Bernstein cancellation at an ACTUAL critical point of eta*W. -/
theorem ArticleExteriorMinimalSurface.graph_density_critical_identity
    (S : ArticleExteriorMinimalSurface F) (G : RegularGraphEndPresentation F.toFun)
    (η : ℂ → ℝ) (hη : ContDiffOn ℝ ∞ η {w : ℂ | G.radius < ‖w‖})
    (z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}})
    (hcrit : fderiv ℝ (fun w ↦ η w*heightGraphAreaDensity G.height w) z.1 = 0) :
    graphAreaMetricDivergence G.height (fun w ↦ η w*heightGraphAreaDensity G.height w) z.1 =
      heightGraphAreaDensity G.height z.1*graphAreaMetricDivergence G.height η z.1+
      η z.1*heightGraphHessianEnergyNumerator G.height z.1/heightGraphAreaDensity G.height z.1^4 := by
  have hs := isOpen_complexExterior G.radius
  rw [graphAreaMetricDivergence_product hs G.height_smooth hη
    (heightGraphAreaDensity_contDiffOn hs G.height_smooth) z.2,
    S.graph_density_area_metric_identity F G z,
    graph_density_product_critical_pair hs G.height_smooth hη z.2 hcrit,
    graphAreaMetricPair_eq_linearized]
  field_simp [ne_of_gt (heightGraphAreaDensity_pos G.height z.1)]
  <;> ring

/-- A local maximum has nonpositive ACTUAL area-metric operator value. -/
theorem ArticleExteriorMinimalSurface.graph_area_metric_nonpos_at_localMax
    (S : ArticleExteriorMinimalSurface F) (G : RegularGraphEndPresentation F.toFun)
    (u : ℂ → ℝ) (hu : ContDiffOn ℝ ∞ u {w : ℂ | G.radius < ‖w‖})
    (z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}}) (hmax : IsLocalMax u z.1) :
    graphAreaMetricDivergence G.height u z.1 ≤ 0 := by
  have hu2 : ContDiffAt ℝ 2 u z.1 :=
    (hu.contDiffAt ((isOpen_complexExterior G.radius).mem_nhds z.2)).of_le (by simp)
  rw [S.graph_area_metric_divergence_eq_trace F G u hu z, graphAreaMetric_hessian_trace_decomposition]
  apply div_nonpos_of_nonpos_of_nonneg _ (le_of_lt (heightGraphAreaDensity_pos _ _))
  have h1 := localMax_hessian_nonpos hu2 hmax (1 : ℂ)
  have hI := localMax_hessian_nonpos hu2 hmax Complex.I
  have hk := localMax_hessian_nonpos hu2 hmax
    (⟨fderiv ℝ G.height z.1 Complex.I, -fderiv ℝ G.height z.1 1⟩ : ℂ)
  linarith

/-- Actual Bernstein maximum criterion: at a nonnegative weighted-density
local maximum, the cutoff's genuine area-metric operator is nonpositive. -/
theorem ArticleExteriorMinimalSurface.graph_density_localMax_criterion
    (S : ArticleExteriorMinimalSurface F) (G : RegularGraphEndPresentation F.toFun)
    (η : ℂ → ℝ) (hη : ContDiffOn ℝ ∞ η {w : ℂ | G.radius < ‖w‖})
    (z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}}) (hηz : 0 ≤ η z.1)
    (hmax : IsLocalMax (fun w ↦ η w*heightGraphAreaDensity G.height w) z.1) :
    graphAreaMetricDivergence G.height η z.1 ≤ 0 := by
  have hprod := hη.mul (heightGraphAreaDensity_contDiffOn (isOpen_complexExterior G.radius) G.height_smooth)
  have hm := S.graph_area_metric_nonpos_at_localMax F G _ hprod z hmax
  rw [S.graph_density_critical_identity F G η hη z hmax.fderiv_eq_zero] at hm
  have hrem : 0 ≤ η z.1*heightGraphHessianEnergyNumerator G.height z.1/heightGraphAreaDensity G.height z.1^4 :=
    div_nonneg (mul_nonneg hηz (heightGraphHessianEnergyNumerator_nonneg _ _))
      (le_of_lt (pow_pos (heightGraphAreaDensity_pos _ _) 4))
  by_contra hn
  have hp := mul_pos (heightGraphAreaDensity_pos G.height z.1) (lt_of_not_ge hn)
  linarith

end SteklovLean.Realization.Finite


