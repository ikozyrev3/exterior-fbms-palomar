module

public import SteklovLean.Realization.Finite.GraphBernsteinMaximum

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff BigOperators
namespace SteklovLean.Realization.Finite

def graphBernsteinPhase (f : ℂ → ℝ) (p : ℂ) (R H : ℝ) (z : ℂ) : ℝ :=
  1-(R^2)⁻¹*‖z-p‖^2+(2*H)⁻¹*(f z-(f p+H))

theorem graphBernsteinPhase_contDiffOn {f : ℂ → ℝ} {s : Set ℂ}
    (hf : ContDiffOn ℝ ∞ f s) (p : ℂ) (R H : ℝ) :
    ContDiffOn ℝ ∞ (graphBernsteinPhase f p R H) s := by
  have hq : ContDiff ℝ ∞ (fun z : ℂ ↦ ‖z-p‖^2) :=
    (contDiff_id.sub (contDiff_const (c := p))).norm_sq ℝ
  exact (contDiffOn_const.sub ((contDiffOn_const (c := (R^2)⁻¹)).mul hq.contDiffOn)).add
    ((contDiffOn_const (c := (2*H)⁻¹)).mul (hf.sub (contDiffOn_const (c := f p+H))))

theorem graphBernsteinPhase_center (f : ℂ → ℝ) (p : ℂ) (R : ℝ) {H : ℝ} (hH : 0 < H) :
    graphBernsteinPhase f p R H p = 1/2 := by
  simp [graphBernsteinPhase]
  field_simp
  <;> ring

theorem graphBernsteinPhase_le_one (f : ℂ → ℝ) (p z : ℂ) (R H : ℝ)
    (hH : 0 < H) (hh : f z-f p ≤ H) : graphBernsteinPhase f p R H z ≤ 1 := by
  have hr : 0 ≤ (R^2)⁻¹*‖z-p‖^2 := by positivity
  have hc : (2*H)⁻¹*(f z-(f p+H)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  unfold graphBernsteinPhase
  linarith

theorem graphBernsteinPhase_boundary (f : ℂ → ℝ) (p z : ℂ) {R H : ℝ}
    (hR : 0 < R) (hH : 0 < H) (hz : ‖z-p‖ = R) (hh : f z-f p ≤ H) :
    graphBernsteinPhase f p R H z ≤ 0 := by
  have hc : (2*H)⁻¹*(f z-(f p+H)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  unfold graphBernsteinPhase
  rw [hz, inv_mul_cancel₀ (pow_ne_zero 2 hR.ne')]
  linarith

theorem graphBernsteinPhase_fderiv {f : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) {z : ℂ} (hz : z ∈ s)
    (p v : ℂ) (R H : ℝ) :
    fderiv ℝ (graphBernsteinPhase f p R H) z v =
      (-2/R^2)*inner ℝ (z-p) v+fderiv ℝ f z v/(2*H) := by
  have hq := (hasStrictFDerivAt_norm_sq (z-p)).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const p)
  have hd := ((hf.contDiffAt (hs.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have hh := ((hasFDerivAt_const (1 : ℝ) z).sub (hq.const_mul ((R^2)⁻¹))).add
    ((hd.sub_const (f p+H)).const_mul ((2*H)⁻¹))
  have hv := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L v) hh.fderiv
  change fderiv ℝ (graphBernsteinPhase f p R H) z v = _ at hv
  rw [hv]
  simp [smul_apply, two_smul]
  <;> ring

theorem graphBernsteinPhase_hessian {f : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) {z : ℂ} (hz : z ∈ s)
    (p v w : ℂ) (R H : ℝ) :
    fderiv ℝ (fderiv ℝ (graphBernsteinPhase f p R H)) z v w =
      (-2/R^2)*inner ℝ v w+fderiv ℝ (fderiv ℝ f) z v w/(2*H) := by
  have he : (fun x ↦ fderiv ℝ (graphBernsteinPhase f p R H) x w) =ᶠ[𝓝 z]
      (fun x ↦ (-2/R^2)*inner ℝ (x-p) w+(2*H)⁻¹*fderiv ℝ f x w) := by
    filter_upwards [hs.mem_nhds hz] with x hx
    simpa only [div_eq_mul_inv, mul_comm] using! graphBernsteinPhase_fderiv hs hf hx p w R H
  have hD := ((hf.contDiffAt (hs.mem_nhds hz)).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hdir := hD.hasFDerivAt.clm_apply (hasFDerivAt_const w z)
  have hi := ((hasFDerivAt_id z).sub_const p).inner ℝ (hasFDerivAt_const w z)
  have hh := (hi.const_mul (-2/R^2)).add (hdir.const_mul ((2*H)⁻¹))
  have hv := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L v) hh.fderiv
  rw [← heightHessian_slice_eq hs (graphBernsteinPhase_contDiffOn hf p R H) hz w v,
    he.fderiv_eq (𝕜 := ℝ)]
  convert! hv using 1 <;>
    simp [smul_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply] <;> ring

theorem graphAreaMetricMatrix_trace (f : ℂ → ℝ) (z : ℂ) :
    graphAreaMetricMatrix f z 0 0+graphAreaMetricMatrix f z 1 1 =
      heightGraphAreaDensity f z+(heightGraphAreaDensity f z)⁻¹ := by
  simp_rw [graphAreaMetricMatrix_eq_principal]
  simp [heightGraphPrincipalMatrix]
  have hn := ne_of_gt (heightGraphAreaDensity_pos f z)
  have hsq := heightGraphAreaDensity_sq f z
  field_simp [hn]
  nlinarith

def graphBernsteinExpWeight (u : ℂ → ℝ) (κ : ℝ) (z : ℂ) : ℝ := Real.exp (κ*u z)-1

theorem graphBernsteinExpWeight_contDiffOn {u : ℂ → ℝ} {s : Set ℂ}
    (hu : ContDiffOn ℝ ∞ u s) (κ : ℝ) : ContDiffOn ℝ ∞ (graphBernsteinExpWeight u κ) s :=
  ((contDiffOn_const (c := κ)).mul hu).exp.sub contDiffOn_const

theorem graphBernsteinExpWeight_fderiv {u : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hu : ContDiffOn ℝ ∞ u s) {z : ℂ} (hz : z ∈ s) (κ : ℝ) (v : ℂ) :
    fderiv ℝ (graphBernsteinExpWeight u κ) z v =
      κ*Real.exp (κ*u z)*fderiv ℝ u z v := by
  have hd := ((hu.contDiffAt (hs.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have hh := ((hd.const_mul κ).exp).sub_const 1
  have hv := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L v) hh.fderiv
  change fderiv ℝ (graphBernsteinExpWeight u κ) z v = _ at hv
  rw [hv]
  simp [smul_apply]
  <;> ring

theorem graphBernsteinExpWeight_hessian {u : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hu : ContDiffOn ℝ ∞ u s) {z : ℂ} (hz : z ∈ s) (κ : ℝ) (v w : ℂ) :
    fderiv ℝ (fderiv ℝ (graphBernsteinExpWeight u κ)) z v w =
      Real.exp (κ*u z)*(κ*fderiv ℝ (fderiv ℝ u) z v w+
        κ^2*fderiv ℝ u z v*fderiv ℝ u z w) := by
  have he : (fun x ↦ fderiv ℝ (graphBernsteinExpWeight u κ) x w) =ᶠ[𝓝 z]
      (fun x ↦ κ*Real.exp (κ*u x)*fderiv ℝ u x w) := by
    filter_upwards [hs.mem_nhds hz] with x hx
    exact graphBernsteinExpWeight_fderiv hs hu hx κ w
  have hud := ((hu.contDiffAt (hs.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have hD := ((hu.contDiffAt (hs.mem_nhds hz)).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hdir := hD.hasFDerivAt.clm_apply (hasFDerivAt_const w z)
  have hp := (((hud.const_mul κ).exp).const_mul κ).mul hdir
  have hv := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L v) hp.fderiv
  rw [← heightHessian_slice_eq hs (graphBernsteinExpWeight_contDiffOn hu κ) hz w v,
    he.fderiv_eq (𝕜 := ℝ)]
  convert! hv using 1 <;>
    simp [smul_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply] <;> ring

open Bundle Manifold
open scoped Manifold
open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionPullbackMetric
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (F : C2Immersion 3 (M := M) (𝓡∂ 2))

/-- The phase operator is computed from original coordinate harmonicity. -/
theorem ArticleExteriorMinimalSurface.graph_bernstein_phase_operator
    (S : ArticleExteriorMinimalSurface F) (G : RegularGraphEndPresentation F.toFun)
    (p : ℂ) (R H : ℝ) (z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}}) :
    graphAreaMetricDivergence G.height (graphBernsteinPhase G.height p R H) z.1 =
      (-2/R^2)*(heightGraphAreaDensity G.height z.1+(heightGraphAreaDensity G.height z.1)⁻¹) := by
  have hs := isOpen_complexExterior G.radius
  have hform : (∑ i : Fin 2, ∑ j : Fin 2, graphAreaMetricMatrix G.height z.1 i j *
      fderiv ℝ (fderiv ℝ (graphBernsteinPhase G.height p R H)) z.1 (complexCartesianVector i) (complexCartesianVector j)) =
      (-2/R^2)*(graphAreaMetricMatrix G.height z.1 0 0+graphAreaMetricMatrix G.height z.1 1 1)+
      (∑ i : Fin 2, ∑ j : Fin 2, graphAreaMetricMatrix G.height z.1 i j *
        fderiv ℝ (fderiv ℝ G.height) z.1 (complexCartesianVector i) (complexCartesianVector j))/(2*H) := by
    simp_rw [graphBernsteinPhase_hessian hs G.height_smooth z.2]
    simp [Fin.sum_univ_two, complexCartesianVector, complex_real_inner_cartesian]
    <;> ring
  rw [S.graph_area_metric_divergence_eq_trace F G _ (graphBernsteinPhase_contDiffOn G.height_smooth p R H) z,
    hform, graphAreaMetricMatrix_trace,
    ← S.graph_area_metric_divergence_eq_trace F G G.height G.height_smooth z,
    S.graph_height_area_metric_harmonic F G z]
  ring

/-- Exact exponential-weight chain rule for the ACTUAL original operator. -/
theorem ArticleExteriorMinimalSurface.graph_bernstein_exp_operator
    (S : ArticleExteriorMinimalSurface F) (G : RegularGraphEndPresentation F.toFun)
    (u : ℂ → ℝ) (hu : ContDiffOn ℝ ∞ u {w : ℂ | G.radius < ‖w‖}) (κ : ℝ)
    (z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}}) :
    graphAreaMetricDivergence G.height (graphBernsteinExpWeight u κ) z.1 =
      Real.exp (κ*u z.1)*(κ*graphAreaMetricDivergence G.height u z.1+
        κ^2*graphAreaMetricPair G.height u u z.1) := by
  rw [S.graph_area_metric_divergence_eq_trace F G _ (graphBernsteinExpWeight_contDiffOn hu κ) z,
    S.graph_area_metric_divergence_eq_trace F G u hu z]
  simp_rw [graphBernsteinExpWeight_hessian (isOpen_complexExterior G.radius) hu z.2]
  unfold graphAreaMetricPair graphAreaMetricFlux
  simp only [Fin.sum_univ_two]
  ring

/-- Actual phase and exponential compose without additional operator inputs. -/
theorem ArticleExteriorMinimalSurface.graph_bernstein_weight_operator
    (S : ArticleExteriorMinimalSurface F) (G : RegularGraphEndPresentation F.toFun)
    (p : ℂ) (R H κ : ℝ) (z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}}) :
    graphAreaMetricDivergence G.height (graphBernsteinExpWeight (graphBernsteinPhase G.height p R H) κ) z.1 =
      Real.exp (κ*graphBernsteinPhase G.height p R H z.1)*
        (κ*((-2/R^2)*(heightGraphAreaDensity G.height z.1+(heightGraphAreaDensity G.height z.1)⁻¹))+
        κ^2*graphAreaMetricPair G.height (graphBernsteinPhase G.height p R H) (graphBernsteinPhase G.height p R H) z.1) := by
  rw [S.graph_bernstein_exp_operator F G _ (graphBernsteinPhase_contDiffOn G.height_smooth p R H) κ z,
    S.graph_bernstein_phase_operator F G p R H z]

end SteklovLean.Realization.Finite


