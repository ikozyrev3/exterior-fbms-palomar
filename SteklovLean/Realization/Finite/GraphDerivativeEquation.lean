module

public import SteklovLean.Realization.Finite.GraphEquationEllipticity
public import SteklovLean.Realization.Finite.GraphEquationWeakForm

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- Actual derivative of the flux, retaining its true density factor. -/
def heightGraphLinearizedMatrix (f : ℂ → ℝ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j ↦ heightGraphPrincipalMatrix (fderiv ℝ f z) i j / heightGraphAreaDensity f z ^ 3

theorem heightGraphFlux_fderiv_one {f : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) {z : ℂ} (hz : z ∈ s) (v : ℂ) :
    fderiv ℝ (heightGraphFluxComponent f 1) z v =
      ((1+(fderiv ℝ f z Complex.I)^2)*fderiv ℝ (fderiv ℝ f) z v 1 -
        (fderiv ℝ f z 1)*(fderiv ℝ f z Complex.I)*fderiv ℝ (fderiv ℝ f) z v Complex.I) /
          heightGraphAreaDensity f z ^ 3 := by
  rw [heightGraphFluxComponent_fderiv hs hf hz]
  have hn := ne_of_gt (heightGraphAreaDensity_pos f z)
  field_simp [hn]
  rw [heightGraphAreaDensity_sq]
  ring

theorem heightGraphFlux_fderiv_I {f : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) {z : ℂ} (hz : z ∈ s) (v : ℂ) :
    fderiv ℝ (heightGraphFluxComponent f Complex.I) z v =
      (-(fderiv ℝ f z 1)*(fderiv ℝ f z Complex.I)*fderiv ℝ (fderiv ℝ f) z v 1 +
        (1+(fderiv ℝ f z 1)^2)*fderiv ℝ (fderiv ℝ f) z v Complex.I) /
          heightGraphAreaDensity f z ^ 3 := by
  rw [heightGraphFluxComponent_fderiv hs hf hz]
  have hn := ne_of_gt (heightGraphAreaDensity_pos f z)
  field_simp [hn]
  rw [heightGraphAreaDensity_sq]
  ring

/-- Differentiate the actual weak equation by integration by parts;
no differentiability of an integral in a moving domain is assumed. -/
theorem graphFlux_directional_integrationByParts {f ψ : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (hsupp : tsupport ψ ⊆ s) (u v : ℂ) :
    (∫ z, fderiv ℝ (heightGraphFluxComponent f u) z v * fderiv ℝ ψ z u) =
      -(∫ z, heightGraphFluxComponent f u z *
        fderiv ℝ (fun w ↦ fderiv ℝ ψ w v) z u) := by
  have htest := (hψ.fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiff_const (c := u))
  have hh := compactTest_integrationByParts hs
    (heightGraphFluxComponent_contDiffOn hs hf u) htest
    (hc.fderiv_apply ℝ u) ((tsupport_fderiv_apply_subset ℝ u).trans hsupp) v
  have he : ∀ z, fderiv ℝ (fun w ↦ fderiv ℝ ψ w u) z v =
      fderiv ℝ (fun w ↦ fderiv ℝ ψ w v) z u := by
    intro z
    rw [heightHessian_slice_eq isOpen_univ hψ.contDiffOn (mem_univ z),
      heightHessian_slice_eq isOpen_univ hψ.contDiffOn (mem_univ z)]
    exact (hψ.contDiffAt.isSymmSndFDerivAt (by simp)).eq v u
  simp_rw [he] at hh
  linarith

/-- Exact coefficients acting on the gradient of the original directional
height derivative; mixed derivative symmetry is proved from smoothness. -/
theorem heightGraphFlux_fderiv_eq_linearized {f : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) {z : ℂ} (hz : z ∈ s)
    (i : Fin 2) (v : ℂ) :
    fderiv ℝ (heightGraphFluxComponent f (complexCartesianVector i)) z v =
      ∑ j : Fin 2, heightGraphLinearizedMatrix f z i j *
        fderiv ℝ (fun w ↦ fderiv ℝ f w v) z (complexCartesianVector j) := by
  have hc : ∀ u, fderiv ℝ (fun w ↦ fderiv ℝ f w v) z u =
      fderiv ℝ (fderiv ℝ f) z v u := by
    intro u
    rw [heightHessian_slice_eq hs hf hz]
    exact ((hf.contDiffAt (hs.mem_nhds hz)).isSymmSndFDerivAt (by simp)).eq u v
  fin_cases i <;>
    simp [heightGraphLinearizedMatrix, heightGraphPrincipalMatrix, complexCartesianVector,
      Fin.sum_univ_two, hc, heightGraphFlux_fderiv_one hs hf hz,
      heightGraphFlux_fderiv_I hs hf hz] <;> ring

def heightGraphLinearizedQuadratic (f : ℂ → ℝ) (z v : ℂ) : ℝ :=
  heightGraphPrincipalQuadratic (fderiv ℝ f z) v / heightGraphAreaDensity f z ^ 3

theorem heightGraphLinearizedQuadratic_lower (f : ℂ → ℝ) (z v : ℂ) :
    (v.re^2+v.im^2) / heightGraphAreaDensity f z ^ 3 ≤
      heightGraphLinearizedQuadratic f z v := by
  exact div_le_div_of_nonneg_right (heightGraphPrincipalQuadratic_lower _ _)
    (le_of_lt (pow_pos (heightGraphAreaDensity_pos f z) 3))

theorem heightGraphLinearizedQuadratic_upper (f : ℂ → ℝ) (z v : ℂ) :
    heightGraphLinearizedQuadratic f z v ≤ (v.re^2+v.im^2) / heightGraphAreaDensity f z := by
  have hh := div_le_div_of_nonneg_right (heightGraphPrincipalQuadratic_upper (fderiv ℝ f z) v)
    (le_of_lt (pow_pos (heightGraphAreaDensity_pos f z) 3))
  change heightGraphLinearizedQuadratic f z v ≤ _ at hh
  rw [← heightGraphAreaDensity_sq] at hh
  have hn := ne_of_gt (heightGraphAreaDensity_pos f z)
  convert! hh using 1
  field_simp [hn]
  <;> ring


open Bundle Manifold
open scoped Manifold
open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionPullbackMetric
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (F : C2Immersion 3 (M := M) (𝓡∂ 2))

/-- Original flux derivatives satisfy the actual linearized weak equation. -/
theorem ArticleExteriorMinimalSurface.graph_derivative_weak_equation
    (S : ArticleExteriorMinimalSurface F) (G : RegularGraphEndPresentation F.toFun)
    (ψ : ℂ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hsupp : tsupport ψ ⊆ {z : ℂ | G.radius < ‖z‖}) (v : ℂ) :
    (∫ z, fderiv ℝ (heightGraphFluxComponent G.height 1) z v * fderiv ℝ ψ z 1 +
      fderiv ℝ (heightGraphFluxComponent G.height Complex.I) z v *
        fderiv ℝ ψ z Complex.I) = 0 := by
  have hs := isOpen_complexExterior G.radius
  have hi : ∀ u : ℂ, Integrable (fun z ↦
      fderiv ℝ (heightGraphFluxComponent G.height u) z v * fderiv ℝ ψ z u) := by
    intro u
    exact compactTest_mul_integrable
      ((((heightGraphFluxComponent_contDiffOn hs G.height_smooth u).fderiv_of_isOpen
        hs (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn)
      (((hψ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous)
      (hc.fderiv_apply ℝ u) ((tsupport_fderiv_apply_subset ℝ u).trans hsupp)
  have htest := (hψ.fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiff_const (c := v))
  have hh := S.graph_weak_equation F G (fun z ↦ fderiv ℝ ψ z v) htest
    (hc.fderiv_apply ℝ v) ((tsupport_fderiv_apply_subset ℝ v).trans hsupp)
  rw [integral_add (hi 1) (hi Complex.I),
    graphFlux_directional_integrationByParts hs G.height_smooth hψ hc hsupp 1 v,
    graphFlux_directional_integrationByParts hs G.height_smooth hψ hc hsupp Complex.I v]
  rw [integral_add
    (heightGraphFlux_test_integrable hs G.height_smooth htest (hc.fderiv_apply ℝ v)
      ((tsupport_fderiv_apply_subset ℝ v).trans hsupp) 1 1)
    (heightGraphFlux_test_integrable hs G.height_smooth htest (hc.fderiv_apply ℝ v)
      ((tsupport_fderiv_apply_subset ℝ v).trans hsupp) Complex.I Complex.I)] at hh
  linarith

/-- Every original directional height derivative solves a linear elliptic
weak equation with the ACTUAL differentiated-flux coefficients. -/
theorem ArticleExteriorMinimalSurface.graph_linearized_weak_equation
    (S : ArticleExteriorMinimalSurface F) (G : RegularGraphEndPresentation F.toFun)
    (ψ : ℂ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hsupp : tsupport ψ ⊆ {z : ℂ | G.radius < ‖z‖}) (v : ℂ) :
    (∫ z, ∑ i : Fin 2,
      (∑ j : Fin 2, heightGraphLinearizedMatrix G.height z i j *
        fderiv ℝ (fun w ↦ fderiv ℝ G.height w v) z (complexCartesianVector j)) *
          fderiv ℝ ψ z (complexCartesianVector i)) = 0 := by
  have hh := S.graph_derivative_weak_equation F G ψ hψ hc hsupp v
  convert hh using 1
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro z
  dsimp only
  by_cases hz : z ∈ tsupport ψ
  · have he := heightGraphFlux_fderiv_eq_linearized (isOpen_complexExterior G.radius)
      G.height_smooth (hsupp hz)
    simp_rw [← he]
    simp [Fin.sum_univ_two, complexCartesianVector]
  · rw [fderiv_of_notMem_tsupport ℝ hz]
    simp

end SteklovLean.Realization.Finite


