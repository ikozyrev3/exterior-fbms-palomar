module

public import SteklovLean.Realization.Finite.GraphMetricNormalization

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- True area density of the original height graph. -/
def heightGraphAreaDensity (f : ℂ → ℝ) (z : ℂ) : ℝ :=
  Real.sqrt (1+(fderiv ℝ f z 1)^2+(fderiv ℝ f z Complex.I)^2)

theorem heightGraphAreaDensity_pos (f : ℂ → ℝ) (z : ℂ) :
    0 < heightGraphAreaDensity f z := by
  unfold heightGraphAreaDensity
  exact Real.sqrt_pos.2 (by positivity)

theorem heightGraphAreaDensity_sq (f : ℂ → ℝ) (z : ℂ) :
    heightGraphAreaDensity f z ^ 2 =
      1+(fderiv ℝ f z 1)^2+(fderiv ℝ f z Complex.I)^2 := by
  exact Real.sq_sqrt (by positivity)

theorem heightGraphAreaDensity_eq_normal_norm (f : ℂ → ℝ) (z : ℂ) :
    heightGraphAreaDensity f z = ‖heightGraphNormal (fderiv ℝ f z)‖ := by
  have h := heightGraphNormal_norm_sq (fderiv ℝ f z)
  have hh := heightGraphAreaDensity_sq f z
  have hp := heightGraphAreaDensity_pos f z
  nlinarith [norm_nonneg (heightGraphNormal (fderiv ℝ f z))]

/-- Flux components are derivatives of the SAME original height. -/
def heightGraphFluxComponent (f : ℂ → ℝ) (u z : ℂ) : ℝ :=
  fderiv ℝ f z u / heightGraphAreaDensity f z

theorem heightGraphAreaDensity_fderiv {f : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) {z : ℂ} (hz : z ∈ s) (v : ℂ) :
    fderiv ℝ (heightGraphAreaDensity f) z v =
      ((fderiv ℝ f z 1)*fderiv ℝ (fderiv ℝ f) z v 1 +
       (fderiv ℝ f z Complex.I)*fderiv ℝ (fderiv ℝ f) z v Complex.I) /
        heightGraphAreaDensity f z := by
  have hD := ((hf.contDiffAt (hs.mem_nhds hz)).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have ha := (hD.hasFDerivAt.clm_apply (hasFDerivAt_const (1 : ℂ) z))
  have hb := (hD.hasFDerivAt.clm_apply (hasFDerivAt_const Complex.I z))
  have hq := ((hasFDerivAt_const (1 : ℝ) z).add (ha.pow 2)).add (hb.pow 2)
  have hn : 1+(fderiv ℝ f z 1)^2+(fderiv ℝ f z Complex.I)^2 ≠ 0 := by positivity
  have hW := hq.sqrt hn
  have he := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L v) hW.fderiv
  simp only [smul_apply, add_apply, zero_apply, ContinuousLinearMap.comp_apply,
    smul_eq_mul, zero_add] at he
  change fderiv ℝ (heightGraphAreaDensity f) z v = _ at he
  rw [he]
  simp [heightGraphAreaDensity, ContinuousLinearMap.flip_apply]
  <;> ring

theorem heightGraphAreaDensity_differentiableAt {f : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) {z : ℂ} (hz : z ∈ s) :
    DifferentiableAt ℝ (heightGraphAreaDensity f) z := by
  have hD := ((hf.contDiffAt (hs.mem_nhds hz)).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have ha := hD.clm_apply (differentiableAt_const (1 : ℂ))
  have hb := hD.clm_apply (differentiableAt_const Complex.I)
  exact (((differentiableAt_const (1 : ℝ)).add (ha.pow 2)).add (hb.pow 2)).sqrt
    (by change 1+(fderiv ℝ f z 1)^2+(fderiv ℝ f z Complex.I)^2 ≠ 0; positivity)

theorem heightGraphFluxComponent_fderiv {f : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) {z : ℂ} (hz : z ∈ s) (u v : ℂ) :
    fderiv ℝ (heightGraphFluxComponent f u) z v =
      fderiv ℝ (fderiv ℝ f) z v u / heightGraphAreaDensity f z -
      (fderiv ℝ f z u) *
        ((fderiv ℝ f z 1)*fderiv ℝ (fderiv ℝ f) z v 1 +
         (fderiv ℝ f z Complex.I)*fderiv ℝ (fderiv ℝ f) z v Complex.I) /
        heightGraphAreaDensity f z ^ 3 := by
  have hD := ((hf.contDiffAt (hs.mem_nhds hz)).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have ha := hD.clm_apply (differentiableAt_const u)
  have hW := heightGraphAreaDensity_differentiableAt hs hf hz
  have hn := ne_of_gt (heightGraphAreaDensity_pos f z)
  have hh := ha.hasFDerivAt.mul
    ((hasDerivAt_inv hn).comp_hasFDerivAt z hW.hasFDerivAt)
  have he := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L v) hh.fderiv
  change fderiv ℝ (heightGraphFluxComponent f u) z v = _ at he
  simp only [smul_apply, add_apply, smul_eq_mul] at he
  rw [he, heightHessian_slice_eq hs hf hz, heightGraphAreaDensity_fderiv hs hf hz]
  simp only [Function.comp_apply]
  field_simp [hn]
  <;> ring

/-- Classical divergence in the original horizontal Cartesian coordinates. -/
def heightGraphFluxDivergence (f : ℂ → ℝ) (z : ℂ) : ℝ :=
  fderiv ℝ (heightGraphFluxComponent f 1) z 1 +
    fderiv ℝ (heightGraphFluxComponent f Complex.I) z Complex.I

theorem heightGraphFluxDivergence_formula {f : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) {z : ℂ} (hz : z ∈ s) :
    heightGraphFluxDivergence f z =
      heightGraphMinimalNumerator f z / heightGraphAreaDensity f z ^ 3 := by
  have hsym := ((hf.contDiffAt (hs.mem_nhds hz)).isSymmSndFDerivAt (by simp)).eq Complex.I 1
  have hn := ne_of_gt (heightGraphAreaDensity_pos f z)
  have hsq := heightGraphAreaDensity_sq f z
  unfold heightGraphFluxDivergence
  rw [heightGraphFluxComponent_fderiv hs hf hz, heightGraphFluxComponent_fderiv hs hf hz, hsym]
  unfold heightGraphMinimalNumerator
  field_simp [hn]
  rw [hsq]
  ring

theorem heightGraphFluxDivergence_eq_meanCurvature {f : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) {z : ℂ} (hz : z ∈ s) :
    heightGraphFluxDivergence f z = heightGraphMeanCurvatureTrace f z := by
  rw [heightGraphFluxDivergence_formula hs hf hz,
    heightGraphMeanCurvatureTrace_formula hs hf hz,
    heightGraphAreaDensity_eq_normal_norm]

open Bundle Manifold
open scoped Manifold
open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionPullbackMetric
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (F : C2Immersion 3 (M := M) (𝓡∂ 2))

/-- Divergent form for the ORIGINAL height, derived from ORIGINAL minimality. -/
theorem ArticleExteriorMinimalSurface.graph_flux_divergence_zero
    (S : ArticleExteriorMinimalSurface F) (G : RegularGraphEndPresentation F.toFun)
    (z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}}) :
    heightGraphFluxDivergence G.height z.1 = 0 := by
  rw [heightGraphFluxDivergence_eq_meanCurvature (isOpen_complexExterior G.radius)
    G.height_smooth z.2]
  exact S.graph_trace_zero F G z

end SteklovLean.Realization.Finite


