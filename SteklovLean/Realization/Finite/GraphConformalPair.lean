module

public import SteklovLean.Realization.Finite.GraphHorizontalClosedForm

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace SteklovLean.Realization.Finite
open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionPullbackMetric

def graphHorizontalCoordinatePair (u : ℂ → ℝ) (z : ℂ) : ℂ :=
  Complex.equivRealProdCLM.symm (z.re,u z)

def graphHorizontalConformalFactor (f : ℂ → ℝ) (z : ℂ) : ℝ :=
  (1+(fderiv ℝ f z Complex.I)^2)/heightGraphAreaDensity f z^2

theorem graphHorizontalConformalFactor_pos (f : ℂ → ℝ) (z : ℂ) :
    0 < graphHorizontalConformalFactor f z := by
  unfold graphHorizontalConformalFactor
  exact div_pos (by positivity) (pow_pos (heightGraphAreaDensity_pos f z) 2)

theorem graphHorizontalCoordinatePair_contDiffOn {u : ℂ → ℝ} {s : Set ℂ}
    (hu : ContDiffOn ℝ 2 u s) : ContDiffOn ℝ 2 (graphHorizontalCoordinatePair u) s :=
  Complex.equivRealProdCLM.symm.contDiff.comp_contDiffOn
    (Complex.reCLM.contDiff.contDiffOn.prodMk hu)

theorem graphHorizontalCoordinatePair_fderiv {f u : ℂ → ℝ} {z : ℂ}
    (hu : HasFDerivAt u (graphHorizontalConjugateForm f z) z) (v : ℂ) :
    fderiv ℝ (graphHorizontalCoordinatePair u) z v =
      Complex.equivRealProdCLM.symm (v.re,graphHorizontalConjugateForm f z v) := by
  have hh := Complex.equivRealProdCLM.symm.hasFDerivAt.comp z (Complex.reCLM.hasFDerivAt.prodMk hu)
  have he := congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L v) hh.fderiv
  change fderiv ℝ (graphHorizontalCoordinatePair u) z v = _ at he
  exact he

theorem graphHorizontalConjugateForm_height (f : ℂ → ℝ) (z v : ℂ) :
    graphHorizontalConjugateForm f z v =
      ((fderiv ℝ f z 1)*(fderiv ℝ f z Complex.I)/heightGraphAreaDensity f z)*v.re+
      ((1+(fderiv ℝ f z Complex.I)^2)/heightGraphAreaDensity f z)*v.im := by
  rw [graphHorizontalConjugateForm_apply]
  simp [graphAreaMetricMatrix_eq_principal,heightGraphPrincipalMatrix]
  <;> ring

theorem graphHorizontalCoordinatePair_metric {f u : ℂ → ℝ} {z : ℂ}
    (hu : HasFDerivAt u (graphHorizontalConjugateForm f z) z) (v w : ℂ) :
    inner ℝ (fderiv ℝ (graphHorizontalCoordinatePair u) z v)
      (fderiv ℝ (graphHorizontalCoordinatePair u) z w) =
      graphHorizontalConformalFactor f z *
        inner ℝ (heightGraphDifferential (fderiv ℝ f z) v)
          (heightGraphDifferential (fderiv ℝ f z) w) := by
  rw [graphHorizontalCoordinatePair_fderiv hu v,graphHorizontalCoordinatePair_fderiv hu w,
    heightGraphDifferential_inner]
  rw [complex_real_inner_cartesian]
  simp only [Complex.equivRealProdCLM_symm_apply,Complex.add_re,Complex.add_im,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    mul_zero,mul_one,zero_add,add_zero,sub_zero]
  rw [graphHorizontalConjugateForm_height,graphHorizontalConjugateForm_height,
    complex_real_inner_cartesian,complexLinearMap_coordinate_value (fderiv ℝ f z) v,
    complexLinearMap_coordinate_value (fderiv ℝ f z) w]
  unfold graphHorizontalConformalFactor
  have hn := ne_of_gt (heightGraphAreaDensity_pos f z)
  field_simp
  rw [heightGraphAreaDensity_sq]
  ring

theorem graphHorizontalCoordinatePair_fderiv_injective {f u : ℂ → ℝ} {z : ℂ}
    (hu : HasFDerivAt u (graphHorizontalConjugateForm f z) z) :
    Function.Injective (fderiv ℝ (graphHorizontalCoordinatePair u) z) := by
  intro v w hvw
  let q := v-w
  have hq : fderiv ℝ (graphHorizontalCoordinatePair u) z q = 0 := by
    dsimp [q]
    rw [map_sub,hvw,sub_self]
  have hm := graphHorizontalCoordinatePair_metric hu q q
  rw [hq] at hm
  simp only [inner_zero_left] at hm
  have hg : inner ℝ (heightGraphDifferential (fderiv ℝ f z) q)
      (heightGraphDifferential (fderiv ℝ f z) q) = 0 :=
    (mul_eq_zero.mp hm.symm).resolve_left (ne_of_gt (graphHorizontalConformalFactor_pos f z))
  rw [heightGraphDifferential_inner,real_inner_self_eq_norm_sq] at hg
  have hnorm : ‖q‖ = 0 := by nlinarith [sq_nonneg (fderiv ℝ f z q),norm_nonneg q]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

theorem graphHorizontalCoordinatePair_fderiv_sub_id_bound {f u : ℂ → ℝ} {z : ℂ}
    (hu : HasFDerivAt u (graphHorizontalConjugateForm f z) z) :
    ‖fderiv ℝ (graphHorizontalCoordinatePair u) z-ContinuousLinearMap.id ℝ ℂ‖ ≤
      ‖graphHorizontalConjugateForm f z-Complex.imCLM‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  have he : fderiv ℝ (graphHorizontalCoordinatePair u) z v-v =
      ((graphHorizontalConjugateForm f z v-v.im : ℝ) : ℂ)*Complex.I := by
    rw [graphHorizontalCoordinatePair_fderiv hu v]
    apply Complex.ext <;> simp [Complex.equivRealProdCLM_symm_apply] <;> ring
  simp only [sub_apply,ContinuousLinearMap.id_apply]
  rw [he,norm_mul,Complex.norm_I,mul_one,Complex.norm_real]
  exact (graphHorizontalConjugateForm f z-Complex.imCLM).le_opNorm v


variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (F : C2Immersion 3 (M := M) (𝓡∂ 2))


theorem RegularGraphEndPresentation.source_conformal_pair_metric
    (G : RegularGraphEndPresentation F.toFun)
    (z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}})
    {u : ℂ → ℝ} (hu : HasFDerivAt u (graphHorizontalConjugateForm G.height z.1) z.1) (v w : ℂ) :
    inner ℝ (fderiv ℝ (graphHorizontalCoordinatePair u) z.1 v)
      (fderiv ℝ (graphHorizontalCoordinatePair u) z.1 w) =
      graphHorizontalConformalFactor G.height z.1 * pullbackInner F (G.parameter z : M)
        (fderiv ℝ (G.sourceCoordinateParameter (I := (𝓡∂ 2)) z) z.1 v)
        (fderiv ℝ (G.sourceCoordinateParameter (I := (𝓡∂ 2)) z) z.1 w) := by
  rw [graphHorizontalCoordinatePair_metric hu v w,G.pullbackInner_coordinate_vectors F z v w,
    heightGraphDifferential_inner]


end SteklovLean.Realization.Finite


