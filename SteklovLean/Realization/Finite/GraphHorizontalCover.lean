module

public import SteklovLean.ClosedFormPullback
public import SteklovLean.CylinderClosedPrimitive
public import SteklovLean.ExteriorPunctureChart
public import SteklovLean.PolarPrimitiveDescent
public import SteklovLean.Realization.Finite.GraphHorizontalClosedForm

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Interval
end SteklovLean.Interval
namespace SteklovLean.RegularEndSmoothParametrization
end SteklovLean.RegularEndSmoothParametrization

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold Interval
namespace SteklovLean.Realization.Finite
open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionPullbackMetric
open RegularEndGraph RegularEndSmoothParametrization ExteriorPunctureChart

def graphPolarMap (z : ℝ × ℝ) : ℂ := baseComplex (PolarCoverGeometry.polarMap z)

theorem graphPolarMap_contDiff : ContDiff ℝ ∞ graphPolarMap :=
  baseComplex.toContinuousLinearEquiv.contDiff.comp PolarCoverGeometry.contDiff_polarMap

theorem graphPolarMap_norm (z : ℝ × ℝ) (hz : 0 < z.1) : ‖graphPolarMap z‖ = z.1 := by
  rw [graphPolarMap,baseComplex.norm_map]
  exact norm_polarBase z.1 z.2 hz

theorem graphPolarMap_fderiv (z v : ℝ × ℝ) :
    fderiv ℝ graphPolarMap z v = baseComplex
      (v.1 • polarRadial z.2+v.2 • polarAngular z.1 z.2) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ
  have h := (baseComplex.toContinuousLinearEquiv.hasFDerivAt.comp z
    (e.symm.hasFDerivAt.comp z (hasFDerivAt_polarCoord_symm z)))
  change fderiv ℝ (baseComplex.toContinuousLinearEquiv ∘ e.symm ∘ polarCoord.symm) z v = _
  rw [h.fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  apply congrArg baseComplex
  apply e.injective
  ext <;> simp [ContinuousLinearMap.comp_apply,fderivPolarCoordSymm,
    Matrix.toLin_finTwoProd_toContinuousLinearMap,polarRadial,polarAngular,e]
  all_goals ring

def graphHorizontalCoverForm (f : ℂ → ℝ) (z : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  ClosedFormPullback.pullback graphPolarMap (graphHorizontalConjugateForm f) z

theorem graphHorizontalCoverForm_apply (f : ℂ → ℝ) (z v : ℝ × ℝ) :
    graphHorizontalCoverForm f z v = graphHorizontalConjugateForm f (graphPolarMap z)
      (baseComplex (v.1 • polarRadial z.2+v.2 • polarAngular z.1 z.2)) := by
  unfold graphHorizontalCoverForm ClosedFormPullback.pullback
  rw [ContinuousLinearMap.comp_apply,graphPolarMap_fderiv]

theorem graphHorizontalCoverForm_periodic (f : ℂ → ℝ) (z : ℝ × ℝ) :
    graphHorizontalCoverForm f (z+(0,2*Real.pi)) = graphHorizontalCoverForm f z := by
  apply ContinuousLinearMap.ext
  intro v
  rw [graphHorizontalCoverForm_apply,graphHorizontalCoverForm_apply]
  simp [graphPolarMap,PolarCoverGeometry.polarMap,polarBase,polarRadial,polarAngular,polarCoord_symm_apply]

theorem graphPolarAngular_im (r θ : ℝ) : (baseComplex (polarAngular r θ)).im = r*Real.cos θ := by
  rw [baseComplex_apply]
  simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,Complex.I_im,Complex.I_re,
    mul_one,mul_zero,zero_add]
  rw [polarAngular_eq_neg_r_sin_smul_basis_add_r_cos_smul_basis]
  simp [HorizontalConjugateMetric.secondHorizontal]

def graphHorizontalPeriod (f : ℂ → ℝ) (r : ℝ) : ℝ :=
  ∫ θ in 0..2*Real.pi, graphHorizontalCoverForm f (r,θ) (0,1)

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (F : C2Immersion 3 (M := M) (𝓡∂ 2))

theorem RegularGraphEndPresentation.graphHorizontalCoverForm_contDiffOn
    (G : RegularGraphEndPresentation F.toFun) :
    ContDiffOn ℝ 1 (graphHorizontalCoverForm G.height) {z : ℝ × ℝ | G.radius < z.1} := by
  intro z hz
  have hn : G.radius < ‖graphPolarMap z‖ := by
    rw [graphPolarMap_norm z (G.radius_pos.trans hz)]
    exact hz
  exact (ClosedFormPullback.contDiffAt_pullback
    (graphPolarMap_contDiff.contDiffAt.of_le (by norm_num))
    (((graphHorizontalConjugateForm_contDiffOn (isOpen_complexExterior G.radius) G.height_smooth).contDiffAt
      ((isOpen_complexExterior G.radius).mem_nhds hn)).of_le (by norm_num))).contDiffWithinAt

theorem ArticleExteriorMinimalSurface.graph_horizontal_cover_closed
    (S : ArticleExteriorMinimalSurface F) (G : RegularGraphEndPresentation F.toFun)
    (z : ℝ × ℝ) (hz : G.radius < z.1) (v w : ℝ × ℝ) :
    fderiv ℝ (graphHorizontalCoverForm G.height) z v w =
      fderiv ℝ (graphHorizontalCoverForm G.height) z w v := by
  have hn : G.radius < ‖graphPolarMap z‖ := by
    rw [graphPolarMap_norm z (G.radius_pos.trans hz)]
    exact hz
  apply ClosedFormPullback.fderiv_pullback_symmetric
  · exact graphPolarMap_contDiff.contDiffAt.of_le (by norm_num)
  · exact ((graphHorizontalConjugateForm_contDiffOn (isOpen_complexExterior G.radius) G.height_smooth).contDiffAt
      ((isOpen_complexExterior G.radius).mem_nhds hn)).differentiableAt (by simp)
  · exact S.graph_horizontal_form_closed F G ⟨graphPolarMap z,hn⟩

theorem ArticleExteriorMinimalSurface.graph_horizontal_period_bound
    (S : ArticleExteriorMinimalSurface F) (G : RegularGraphEndPresentation F.toFun) :
    ∃ K T : ℝ, 0 ≤ K ∧ 1 ≤ T ∧ ∀ r : ℝ, T ≤ r →
      ‖graphHorizontalPeriod G.height r‖ ≤ K/r := by
  obtain ⟨K,T0,hK,hT0,herr⟩ := S.graph_horizontal_form_inverse_square_error F G
  let T := max T0 (G.radius+1)
  refine ⟨(2*Real.pi)*K,T,by positivity,hT0.trans (le_max_left _ _),?_⟩
  intro r hr
  have hr0 : 0 < r := by have := (le_max_left T0 (G.radius+1)).trans hr; linarith
  have hrR : G.radius < r := by have := (le_max_right T0 (G.radius+1)).trans hr; linarith
  have hsmall (θ : ℝ) :
      ‖graphHorizontalCoverForm G.height (r,θ) (0,1)-r*Real.cos θ‖ ≤ K/r := by
    have hn : ‖graphPolarMap (r,θ)‖ = r := graphPolarMap_norm _ hr0
    have he : graphHorizontalCoverForm G.height (r,θ) (0,1)-r*Real.cos θ =
        (graphHorizontalConjugateForm G.height (graphPolarMap (r,θ))-Complex.imCLM)
          (baseComplex (polarAngular r θ)) := by
      rw [graphHorizontalCoverForm_apply]
      simp only [Prod.fst_zero,Prod.snd_zero,Prod.fst_one,Prod.snd_one,zero_smul,one_smul,zero_add,sub_apply]
      rw [show Complex.imCLM (baseComplex (polarAngular r θ)) = r*Real.cos θ from graphPolarAngular_im r θ]
    rw [he]
    calc
      _ ≤ ‖graphHorizontalConjugateForm G.height (graphPolarMap (r,θ))-Complex.imCLM‖ *
          ‖baseComplex (polarAngular r θ)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (K/r^2)*r := by
        rw [baseComplex.norm_map,norm_polarAngular r θ hr0]
        apply mul_le_mul_of_nonneg_right _ hr0.le
        have hrad : T0 ≤ ‖graphPolarMap (r,θ)‖ := by
          rw [hn]
          exact (le_max_left T0 (G.radius+1)).trans hr
        simpa only [hn] using herr (graphPolarMap (r,θ)) hrad
      _ = _ := by field_simp <;> ring
  have hc : Continuous (fun θ : ℝ ↦ graphHorizontalCoverForm G.height (r,θ) (0,1)) := by
    apply continuous_iff_continuousAt.mpr
    intro θ
    have hh := ((G.graphHorizontalCoverForm_contDiffOn F).contDiffAt
      ((isOpen_lt continuous_const continuous_fst).mem_nhds
        (show (r,θ) ∈ {z : ℝ × ℝ | G.radius < z.1} from hrR))).continuousAt
    exact (hh.comp (continuousAt_const.prodMk continuousAt_id)).clm_apply continuousAt_const
  have hf : Continuous (fun θ : ℝ ↦ r*Real.cos θ) := continuous_const.mul Real.continuous_cos
  have he : graphHorizontalPeriod G.height r =
      ∫ θ in 0..2*Real.pi, graphHorizontalCoverForm G.height (r,θ) (0,1)-r*Real.cos θ := by
    rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
    simp [graphHorizontalPeriod,intervalIntegral.integral_const_mul,integral_cos]
  rw [he]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 2*Real.pi) (fun θ _ ↦ hsmall θ)
  apply hb.trans_eq
  rw [sub_zero,abs_of_pos (by positivity : 0 < 2*Real.pi)]
  ring

theorem ArticleExteriorMinimalSurface.graph_horizontal_period_tendsto_zero
    (S : ArticleExteriorMinimalSurface F) (G : RegularGraphEndPresentation F.toFun) :
    Tendsto (graphHorizontalPeriod G.height) atTop (𝓝 0) := by
  obtain ⟨K,T,hK,hT,hbound⟩ := S.graph_horizontal_period_bound F G
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Filter.Eventually.of_forall (fun _ ↦ norm_nonneg _))
    ((eventually_ge_atTop T).mono (fun r hr ↦ hbound r hr))
  exact tendsto_const_nhds.div_atTop tendsto_id

theorem ArticleExteriorMinimalSurface.graph_horizontal_periodic_primitive
    (S : ArticleExteriorMinimalSurface F) (G : RegularGraphEndPresentation F.toFun) :
    ∃ v : ℝ × ℝ → ℝ,
      ContDiffOn ℝ 2 v {z | G.radius < z.1} ∧
      (∀ z, G.radius < z.1 → HasFDerivAt v (graphHorizontalCoverForm G.height z) z) ∧
      (∀ r, G.radius < r → Function.Periodic (fun θ ↦ v (r,θ)) (2*Real.pi)) ∧
      ∀ r, G.radius < r → graphHorizontalPeriod G.height r = 0 := by
  exact CylinderClosedPrimitive.exists_periodic_primitive G.radius (graphHorizontalCoverForm G.height)
    (G.graphHorizontalCoverForm_contDiffOn F) (S.graph_horizontal_cover_closed F G)
    (fun z _ ↦ graphHorizontalCoverForm_periodic G.height z)
    (S.graph_horizontal_period_tendsto_zero F G)

/-- A single-valued C2 conjugate is CONSTRUCTED on the whole original
complex exterior, without a primitive or zero-period premise. -/
theorem ArticleExteriorMinimalSurface.graph_horizontal_conjugate_exists
    (S : ArticleExteriorMinimalSurface F) (G : RegularGraphEndPresentation F.toFun) :
    ∃ u : ℂ → ℝ, ContDiffOn ℝ 2 u {z : ℂ | G.radius < ‖z‖} ∧
      ∀ z : ℂ, G.radius < ‖z‖ → HasFDerivAt u (graphHorizontalConjugateForm G.height z) z := by
  obtain ⟨v,hv,hdv,hperiod,_⟩ := S.graph_horizontal_periodic_primitive F G
  let W : WithLp 2 (ℝ × ℝ) → WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ := fun x ↦
    (graphHorizontalConjugateForm G.height (baseComplex x)).comp baseComplex.toContinuousLinearEquiv.toContinuousLinearMap
  have he (z : ℝ × ℝ) : graphHorizontalCoverForm G.height z =
      (W (PolarCoverGeometry.polarMap z)).comp (fderiv ℝ PolarCoverGeometry.polarMap z) := by
    have hh := baseComplex.toContinuousLinearEquiv.hasFDerivAt.comp z
      ((PolarCoverGeometry.contDiff_polarMap.differentiable (by simp) z).hasFDerivAt)
    change HasFDerivAt graphPolarMap _ z at hh
    unfold graphHorizontalCoverForm ClosedFormPullback.pullback
    rw [hh.fderiv]
    rfl
  obtain ⟨u,hu,_,hdu⟩ := PolarPrimitiveDescent.exists_contDiffOn_primitive
    (W := W) G.radius_pos hv hperiod (fun z hz ↦ by rw [← he]; exact hdv z hz)
  refine ⟨fun z ↦ u (baseComplex.symm z),?_,?_⟩
  · apply hu.comp baseComplex.symm.toContinuousLinearEquiv.contDiff.contDiffOn
    intro z hz
    change G.radius < ‖baseComplex.symm z‖
    rw [baseComplex.symm.norm_map]
    exact hz
  · intro z hz
    have hz' : G.radius < ‖baseComplex.symm z‖ := by simpa only [baseComplex.symm.norm_map] using hz
    have hh := (hdu (baseComplex.symm z) hz').comp z baseComplex.symm.toContinuousLinearEquiv.hasFDerivAt
    convert! hh using 1
    ext w
    simp [W,ContinuousLinearMap.comp_apply]

end SteklovLean.Realization.Finite


