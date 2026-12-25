module

public import SteklovLean.ExteriorGradientLimit
public import SteklovLean.ExteriorNearIdentity
public import SteklovLean.Realization.Finite.GraphConformalPair
public import SteklovLean.Realization.Finite.GraphHorizontalCover

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace SteklovLean.Realization.Finite
open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionPullbackMetric ExteriorPunctureChart

theorem complex_exterior_gradient_constant {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    {f : ℂ → ℝ} {W : ℂ → ℂ →L[ℝ] ℝ}
    (hf : ∀ z, R < ‖z‖ → HasFDerivAt f (W z) z)
    (hb : ∀ z, R < ‖z‖ → ‖W z‖ ≤ C/‖z‖^2) :
    ∃ c : ℝ, ∀ z, R < ‖z‖ → |f z-c| ≤ (1+Real.pi)*C/‖z‖ := by
  let W' : WithLp 2 (ℝ × ℝ) → WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ := fun x ↦
    (W (baseComplex x)).comp baseComplex.toContinuousLinearEquiv.toContinuousLinearMap
  have hd (x : WithLp 2 (ℝ × ℝ)) (hx : R < ‖x‖) :
      HasFDerivAt (fun x ↦ f (baseComplex x)) (W' x) x := by
    have hz : R < ‖baseComplex x‖ := by rwa [baseComplex.norm_map]
    exact (hf (baseComplex x) hz).comp x baseComplex.toContinuousLinearEquiv.hasFDerivAt
  have hbound (x : WithLp 2 (ℝ × ℝ)) (hx : R < ‖x‖) : ‖W' x‖ ≤ C/‖x‖^2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    have hnorm := (W (baseComplex x)).le_opNorm (baseComplex v)
    have hz : R < ‖baseComplex x‖ := by rwa [baseComplex.norm_map]
    have hm := mul_le_mul_of_nonneg_right (hb (baseComplex x) hz) (norm_nonneg (baseComplex v))
    simpa only [W',ContinuousLinearMap.comp_apply,baseComplex.norm_map] using! hnorm.trans hm
  obtain ⟨c,hc⟩ := ExteriorGradientLimit.exists_exterior_constant hR hC hd hbound
  refine ⟨c,?_⟩
  intro z hz
  have hx : R < ‖baseComplex.symm z‖ := by rwa [baseComplex.symm.norm_map]
  simpa only [baseComplex.apply_symm_apply,baseComplex.symm.norm_map] using hc (baseComplex.symm z) hx

theorem graphHorizontalCoordinatePair_error_norm (u : ℂ → ℝ) (z : ℂ) :
    ‖graphHorizontalCoordinatePair u z-z‖ = |u z-z.im| := by
  have he : graphHorizontalCoordinatePair u z-z = ((u z-z.im : ℝ) : ℂ)*Complex.I := by
    apply Complex.ext <;> simp [graphHorizontalCoordinatePair,Complex.equivRealProdCLM_symm_apply] <;> ring
  rw [he,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (F : C2Immersion 3 (M := M) (𝓡∂ 2))

theorem ArticleExteriorMinimalSurface.graph_normalized_conjugate_exists
    (S : ArticleExteriorMinimalSurface F) (G : RegularGraphEndPresentation F.toFun) :
    ∃ u : ℂ → ℝ, ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧ G.radius < R ∧
      ContDiffOn ℝ 2 u {z : ℂ | G.radius < ‖z‖} ∧
      (∀ z : ℂ, G.radius < ‖z‖ → HasFDerivAt u (graphHorizontalConjugateForm G.height z) z) ∧
      ∀ z : ℂ, R < ‖z‖ → |u z-z.im| ≤ (1+Real.pi)*C/‖z‖ ∧
        ‖fderiv ℝ u z-Complex.imCLM‖ ≤ C/‖z‖^2 := by
  obtain ⟨u,hu,hdu⟩ := S.graph_horizontal_conjugate_exists F G
  obtain ⟨C,T,hC,hT,hbound⟩ := S.graph_horizontal_form_inverse_square_error F G
  let R := max T (G.radius+1)
  have hR : 1 ≤ R := hT.trans (le_max_left _ _)
  have hRG : G.radius < R := by dsimp [R]; linarith [le_max_right T (G.radius+1)]
  have hpoint {z : ℂ} (hz : R < ‖z‖) : G.radius < ‖z‖ := hRG.trans hz
  have hd (z : ℂ) (hz : R < ‖z‖) : HasFDerivAt (fun z ↦ u z-z.im)
      (graphHorizontalConjugateForm G.height z-Complex.imCLM) z :=
    (hdu z (hpoint hz)).sub Complex.imCLM.hasFDerivAt
  have hb (z : ℂ) (hz : R < ‖z‖) :
      ‖graphHorizontalConjugateForm G.height z-Complex.imCLM‖ ≤ C/‖z‖^2 :=
    hbound z ((le_max_left _ _).trans hz.le)
  obtain ⟨c,hc⟩ := complex_exterior_gradient_constant (by linarith : 0 < R) hC hd hb
  refine ⟨fun z ↦ u z-c,C,R,hC,hR,hRG,hu.sub contDiffOn_const,
    (fun z hz ↦ (hdu z hz).sub_const c),?_⟩
  intro z hz
  constructor
  · have hh := hc z hz
    convert! hh using 1 <;> congr 1 <;> ring
  · rw [((hdu z (hpoint hz)).sub_const c).fderiv]
    exact hb z hz

/-- A globally injective conformal pair on an actual far source tail,
whose image CONTAINS a whole target exterior. All quantitative and global
properties are derived from the same original normalized conjugate. -/
theorem ArticleExteriorMinimalSurface.graph_injective_pair_exterior_image
    (S : ArticleExteriorMinimalSurface F) (G : RegularGraphEndPresentation F.toFun) :
    ∃ u : ℂ → ℝ, ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧ G.radius < R ∧
      ContDiffOn ℝ 2 u {z : ℂ | G.radius < ‖z‖} ∧
      (∀ z : ℂ, G.radius < ‖z‖ → HasFDerivAt u (graphHorizontalConjugateForm G.height z) z) ∧
      (∀ z : ℂ, R < ‖z‖ → |u z-z.im| ≤ (1+Real.pi)*C/‖z‖ ∧
        ‖fderiv ℝ u z-Complex.imCLM‖ ≤ C/‖z‖^2) ∧
      ∃ P Q : ℝ, G.radius < P ∧ P ≤ Q ∧
        InjOn (graphHorizontalCoordinatePair u) {z : ℂ | P < ‖z‖} ∧
        {w : ℂ | Q < ‖w‖} ⊆ (graphHorizontalCoordinatePair u) '' {z : ℂ | P < ‖z‖} := by
  obtain ⟨u,C,R,hC,hR,hRG,hu,hdu,hb⟩ := S.graph_normalized_conjugate_exists F G
  let B := (1+Real.pi)*C
  let D := max R (2*C+2)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hpoint {z : ℂ} (hz : D < ‖z‖) : G.radius < ‖z‖ :=
    hRG.trans ((le_max_left _ _).trans_lt hz)
  have hfar {z : ℂ} (hz : D < ‖z‖) : R < ‖z‖ := (le_max_left _ _).trans_lt hz
  have hdiff (z : ℂ) (hz : D < ‖z‖) :
      DifferentiableAt ℝ (fun x ↦ graphHorizontalCoordinatePair u x-x) z :=
    (((graphHorizontalCoordinatePair_contDiffOn hu).contDiffAt
      ((isOpen_complexExterior G.radius).mem_nhds (hpoint hz))).differentiableAt (by norm_num)).sub differentiableAt_id
  have hder (z : ℂ) (hz : D < ‖z‖) :
      ‖fderiv ℝ (fun x ↦ graphHorizontalCoordinatePair u x-x) z‖ ≤ (1/2 : NNReal) := by
    have hpair := ((graphHorizontalCoordinatePair_contDiffOn hu).contDiffAt
      ((isOpen_complexExterior G.radius).mem_nhds (hpoint hz))).differentiableAt (by norm_num)
    have he := (hpair.hasFDerivAt.sub (hasFDerivAt_id z)).fderiv
    change fderiv ℝ (fun x ↦ graphHorizontalCoordinatePair u x-x) z = _ at he
    rw [he]
    apply (graphHorizontalCoordinatePair_fderiv_sub_id_bound (hdu z (hpoint hz))).trans
    rw [← (hdu z (hpoint hz)).fderiv]
    apply ((hb z (hfar hz)).2).trans
    have hz1 : 1 < ‖z‖ := hR.trans_lt (hfar hz)
    have hzC : 2*C+2 < ‖z‖ := (le_max_right _ _).trans_lt hz
    norm_num only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
    apply (div_le_iff₀ (sq_pos_of_pos (by linarith : 0 < ‖z‖))).2
    nlinarith [sq_nonneg (‖z‖-1)]
  have hval (z : ℂ) (hz : D < ‖z‖) : ‖graphHorizontalCoordinatePair u z-z‖ ≤ B := by
    rw [graphHorizontalCoordinatePair_error_norm]
    exact ((hb z (hfar hz)).1).trans (div_le_self hB (hR.trans (hfar hz).le))
  refine ⟨u,C,R,hC,hR,hRG,hu,hdu,hb,D+2*B,D+3*B,?_,by linarith,?_,?_⟩
  · have hRD : R ≤ D := le_max_left _ _
    linarith
  · exact ExteriorNearIdentity.injOn_exterior hB (by norm_num : (1/2 : NNReal)<1) hdiff hder hval
  · exact ExteriorNearIdentity.exterior_subset_image hB (by norm_num : (1/2 : NNReal)<1) hdiff hder hval


end SteklovLean.Realization.Finite


