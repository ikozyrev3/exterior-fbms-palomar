module

public import SteklovLean.Realization.Finite.GraphAsymptoticMetric

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace SteklovLean.Realization.Finite
open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionPullbackMetric

/-- Rotated first-column flux of the ACTUAL original area metric. -/
def graphHorizontalConjugateForm (f : ℂ → ℝ) (z : ℂ) : ℂ →L[ℝ] ℝ :=
  (-graphAreaMetricMatrix f z 1 0) • Complex.reCLM+graphAreaMetricMatrix f z 0 0 • Complex.imCLM

theorem graphHorizontalConjugateForm_apply (f : ℂ → ℝ) (z v : ℂ) :
    graphHorizontalConjugateForm f z v =
      -graphAreaMetricMatrix f z 1 0*v.re+graphAreaMetricMatrix f z 0 0*v.im := by
  simp [graphHorizontalConjugateForm,smul_apply]

theorem graphHorizontalConjugateForm_contDiffOn {f : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) : ContDiffOn ℝ ∞ (graphHorizontalConjugateForm f) s :=
  ((graphAreaMetricMatrix_contDiffOn hs hf 1 0).neg.smul contDiffOn_const).add
    ((graphAreaMetricMatrix_contDiffOn hs hf 0 0).smul contDiffOn_const)

theorem graphHorizontalConjugateForm_fderiv {f : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) {z : ℂ} (hz : z ∈ s) (v w : ℂ) :
    fderiv ℝ (graphHorizontalConjugateForm f) z v w =
      -fderiv ℝ (fun x ↦ graphAreaMetricMatrix f x 1 0) z v*w.re+
        fderiv ℝ (fun x ↦ graphAreaMetricMatrix f x 0 0) z v*w.im := by
  have ha := ((graphAreaMetricMatrix_contDiffOn hs hf 1 0).contDiffAt
    (hs.mem_nhds hz)).differentiableAt (by simp)
  have hb := ((graphAreaMetricMatrix_contDiffOn hs hf 0 0).contDiffAt
    (hs.mem_nhds hz)).differentiableAt (by simp)
  have hh := (ha.hasFDerivAt.neg.smul_const Complex.reCLM).add
    (hb.hasFDerivAt.smul_const Complex.imCLM)
  have he := congrArg (fun L : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) ↦ L v w) hh.fderiv
  change fderiv ℝ (graphHorizontalConjugateForm f) z v w = _ at he
  rw [he]
  simp [ContinuousLinearMap.smulRight_apply,
    Complex.reCLM_apply, Complex.imCLM_apply] <;> ring

theorem graphHorizontalConjugateForm_sub_im_bound (f : ℂ → ℝ) (z : ℂ) :
    ‖graphHorizontalConjugateForm f z-Complex.imCLM‖ ≤ 4*‖fderiv ℝ f z‖^2 := by
  have h10 : |graphAreaMetricMatrix f z 1 0| ≤ 2*‖fderiv ℝ f z‖^2 := by
    simpa using graphAreaMetricMatrix_sub_identity_bound f z 1 0
  have h00 : |graphAreaMetricMatrix f z 0 0-1| ≤ 2*‖fderiv ℝ f z‖^2 := by
    simpa using graphAreaMetricMatrix_sub_identity_bound f z 0 0
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have he : (graphHorizontalConjugateForm f z-Complex.imCLM) v =
      -graphAreaMetricMatrix f z 1 0*v.re+(graphAreaMetricMatrix f z 0 0-1)*v.im := by
    simp [sub_apply,graphHorizontalConjugateForm_apply]
    ring
  rw [he,Real.norm_eq_abs]
  calc
    _ ≤ |-graphAreaMetricMatrix f z 1 0*v.re|+|(graphAreaMetricMatrix f z 0 0-1)*v.im| := abs_add_le _ _
    _ = |graphAreaMetricMatrix f z 1 0| *|v.re|+|graphAreaMetricMatrix f z 0 0-1| *|v.im| := by
      rw [abs_mul,abs_mul,abs_neg]
    _ ≤ (2*‖fderiv ℝ f z‖^2)*‖v‖+(2*‖fderiv ℝ f z‖^2)*‖v‖ :=
      add_le_add (mul_le_mul h10 (Complex.abs_re_le_norm v) (abs_nonneg _) (by positivity))
        (mul_le_mul h00 (Complex.abs_im_le_norm v) (abs_nonneg _) (by positivity))
    _ = _ := by ring

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (F : C2Immersion 3 (M := M) (𝓡∂ 2))

theorem ArticleExteriorMinimalSurface.graph_horizontal_form_closed
    (S : ArticleExteriorMinimalSurface F) (G : RegularGraphEndPresentation F.toFun)
    (z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}}) (v w : ℂ) :
    fderiv ℝ (graphHorizontalConjugateForm G.height) z.1 v w =
      fderiv ℝ (graphHorizontalConjugateForm G.height) z.1 w v := by
  rw [graphHorizontalConjugateForm_fderiv (isOpen_complexExterior G.radius) G.height_smooth z.2,
    graphHorizontalConjugateForm_fderiv (isOpen_complexExterior G.radius) G.height_smooth z.2]
  have hc := S.graph_area_metric_columns_zero F G z 0
  simp [Fin.sum_univ_two,complexCartesianVector] at hc
  rw [complexLinearMap_coordinate_value (fderiv ℝ (fun x ↦ graphAreaMetricMatrix G.height x 1 0) z.1) v,
    complexLinearMap_coordinate_value (fderiv ℝ (fun x ↦ graphAreaMetricMatrix G.height x 0 0) z.1) v,
    complexLinearMap_coordinate_value (fderiv ℝ (fun x ↦ graphAreaMetricMatrix G.height x 1 0) z.1) w,
    complexLinearMap_coordinate_value (fderiv ℝ (fun x ↦ graphAreaMetricMatrix G.height x 0 0) z.1) w]
  linear_combination (v.re*w.im-v.im*w.re)*hc

theorem ArticleExteriorMinimalSurface.graph_horizontal_form_inverse_square_error
    (S : ArticleExteriorMinimalSurface F) (G : RegularGraphEndPresentation F.toFun) :
    ∃ K T : ℝ, 0 ≤ K ∧ 1 ≤ T ∧ ∀ z : ℂ, T ≤ ‖z‖ →
      ‖graphHorizontalConjugateForm G.height z-Complex.imCLM‖ ≤ K/‖z‖^2 := by
  obtain ⟨K,T,hK,hT,hbound⟩ := S.graph_height_fderiv_inverse_radius_bound F G
  refine ⟨4*K^2,T,by positivity,hT,?_⟩
  intro z hz
  have hs := pow_le_pow_left₀ (norm_nonneg _) (hbound z hz) 2
  calc
    _ ≤ 4*‖fderiv ℝ G.height z‖^2 := graphHorizontalConjugateForm_sub_im_bound _ _
    _ ≤ 4*(K/‖z‖)^2 := by linarith
    _ = _ := by ring

end SteklovLean.Realization.Finite


