module

public import SteklovLean.GlobalInverseFromLocal
public import SteklovLean.Realization.Finite.GraphPairAsymptotics
public import SteklovLean.Realization.Finite.NativeEndPlaneLimits

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace SteklovLean.Realization.Finite
open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionPullbackMetric
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (F : C2Immersion 3 (M := M) (𝓡∂ 2))

theorem ArticleExteriorMinimalSurface.graph_global_conformal_exterior_chart_with_decay_exists
    (S : ArticleExteriorMinimalSurface F) (G : RegularGraphEndPresentation F.toFun) :
    ∃ u : ℂ → ℝ, ∃ e : OpenPartialHomeomorph ℂ ℂ, ∃ P Q L : ℝ,
      G.radius < P ∧ P ≤ Q ∧ (∀ x, e x = graphHorizontalCoordinatePair u x) ∧
      e.source = {x : ℂ | P < ‖x‖} ∩ (graphHorizontalCoordinatePair u) ⁻¹' {y : ℂ | Q < ‖y‖} ∧
      e.target = {y : ℂ | Q < ‖y‖} ∧ ContDiffOn ℝ 2 e e.source ∧ ContDiffOn ℝ 2 e.symm e.target ∧
      {x : ℂ | L < ‖x‖} ⊆ e.source ∧ e.source ⊆ {x : ℂ | G.radius < ‖x‖} ∧
      (∀ z : ℂ, G.radius < ‖z‖ → HasFDerivAt u (graphHorizontalConjugateForm G.height z) z) ∧
      (∃ B R : ℝ, 0 ≤ B ∧ ∀ z : ℂ, R < ‖z‖ → ‖e z-z‖ ≤ B) ∧
      ∀ z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}}, z.1 ∈ e.source → ∀ v w : ℂ,
        inner ℝ (fderiv ℝ e z.1 v) (fderiv ℝ e z.1 w) =
          graphHorizontalConformalFactor G.height z.1 * pullbackInner F (G.parameter z : M)
            (fderiv ℝ (G.sourceCoordinateParameter (I := (𝓡∂ 2)) z) z.1 v)
            (fderiv ℝ (G.sourceCoordinateParameter (I := (𝓡∂ 2)) z) z.1 w) := by
  obtain ⟨u,C,R,hC,hR,hRG,hu,hdu,hb,P,Q,hPG,hPQ,hi,hs⟩ := S.graph_injective_pair_exterior_image F G
  have hpoint {x : ℂ} (hx : P < ‖x‖) : G.radius < ‖x‖ := hPG.trans hx
  have hCU : ContDiffOn ℝ 2 (graphHorizontalCoordinatePair u) {x : ℂ | P < ‖x‖} :=
    (graphHorizontalCoordinatePair_contDiffOn hu).mono (fun x hx ↦ hpoint hx)
  have hd (x : ℂ) (hx : x ∈ {x : ℂ | P < ‖x‖}) :
      ∃ L : ℂ ≃L[ℝ] ℂ, HasFDerivAt (graphHorizontalCoordinatePair u) (L : ℂ →L[ℝ] ℂ) x := by
    have hinj := graphHorizontalCoordinatePair_fderiv_injective (hdu x (hpoint hx))
    let L := (LinearEquiv.ofBijective (fderiv ℝ (graphHorizontalCoordinatePair u) x).toLinearMap
      ⟨hinj,LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv
    exact ⟨L,((hCU.contDiffAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hx)).differentiableAt
      (by norm_num)).hasFDerivAt⟩
  obtain ⟨e,he,hes,het,hce,hci⟩ := GlobalInverseFromLocal.exists_global_inverse
    (isOpen_lt continuous_const continuous_norm) (isOpen_lt continuous_const continuous_norm) hCU hi hs hd
  let B := (1+Real.pi)*C
  let L := max P (max Q R)+B+1
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have htail : {x : ℂ | L < ‖x‖} ⊆ e.source := by
    intro x hx
    have hxP : P < ‖x‖ := by dsimp [L] at hx; linarith [le_max_left P (max Q R)]
    have hxR : R < ‖x‖ := by
      dsimp [L] at hx
      linarith [le_max_right P (max Q R),le_max_right Q R]
    have hxQ : Q+B < ‖x‖ := by
      dsimp [L] at hx
      linarith [le_max_right P (max Q R),le_max_left Q R]
    have hv : ‖graphHorizontalCoordinatePair u x-x‖ ≤ B := by
      rw [graphHorizontalCoordinatePair_error_norm]
      exact ((hb x hxR).1).trans (div_le_self hB (hR.trans hxR.le))
    have hn := norm_sub_norm_le x (graphHorizontalCoordinatePair u x)
    rw [norm_sub_rev] at hn
    rw [hes]
    exact ⟨hxP,by change Q < ‖graphHorizontalCoordinatePair u x‖; linarith⟩
  have hsource : e.source ⊆ {x : ℂ | G.radius < ‖x‖} := by
    rw [hes]
    exact fun x hx ↦ hpoint hx.1
  refine ⟨u,e,P,Q,L,hPG,hPQ,he,hes,het,hce,hci,htail,hsource,hdu,?_,?_⟩
  · refine ⟨B,R,hB,?_⟩
    intro z hz
    rw [he,graphHorizontalCoordinatePair_error_norm]
    exact ((hb z hz).1).trans (div_le_self hB (hR.trans hz.le))
  · intro z hz v w
    have heq : (e : ℂ → ℂ) = graphHorizontalCoordinatePair u := funext he
    rw [heq]
    exact G.source_conformal_pair_metric F z (hdu z.1 z.2) v w


/-- A bounded displacement at infinity preserves escape along the actual source end. -/
theorem RegularGraphEndPresentation.native_end_perturbed_horizontal_tendsto
    (G : RegularGraphEndPresentation F.toFun) (e : ℂ → ℂ)
    (hb : ∃ B R : ℝ, 0 ≤ B ∧ ∀ z : ℂ, R < ‖z‖ → ‖e z-z‖ ≤ B) :
    Tendsto (fun x ↦ e (G.horizontal x))
      (nativeSourceEndFilter (G.sourceEnd F.contMDiff_two.continuous)) (Bornology.cobounded ℂ) := by
  obtain ⟨B,R,hB,hbound⟩ := hb
  apply tendsto_norm_atTop_iff_cobounded.mp
  apply tendsto_atTop.mpr
  intro b
  have hh := G.horizontal_norm_native_end_tendsto F.contMDiff_two.continuous
  filter_upwards [hh.eventually (eventually_gt_atTop (max R (b+B)))] with x hx
  have hr : R < ‖G.horizontal x‖ := (le_max_left _ _).trans_lt hx
  have hn := norm_sub_norm_le (G.horizontal x) (e (G.horizontal x))
  rw [norm_sub_rev] at hn
  have hd := hbound (G.horizontal x) hr
  have hlarge : b+B < ‖G.horizontal x‖ := (le_max_right _ _).trans_lt hx
  linarith


end SteklovLean.Realization.Finite


