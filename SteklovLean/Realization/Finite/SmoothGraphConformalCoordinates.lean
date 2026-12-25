module

public import SteklovLean.Realization.Finite.ConformalPunctureEndLimit

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle Manifold Topology
open scoped ContDiff Manifold
namespace SteklovLean.Realization.Finite

/-- Smoothness of the actual conjugate is derived from its genuine smooth
differential, not retained as a stronger end hypothesis. -/
theorem graphHorizontalConjugate_contDiffOn_infty {f u : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s)
    (hdu : ∀ z ∈ s, HasFDerivAt u (graphHorizontalConjugateForm f z) z) :
    ContDiffOn ℝ ∞ u s := by
  apply (contDiffOn_infty_iff_fderiv_of_isOpen hs).mpr
  refine ⟨fun z hz ↦ (hdu z hz).differentiableAt.differentiableWithinAt,?_⟩
  apply (graphHorizontalConjugateForm_contDiffOn hs hf).congr
  intro z hz
  exact (hdu z hz).fderiv

theorem graphHorizontalCoordinatePair_contDiffOn_infty {u : ℂ → ℝ} {s : Set ℂ}
    (hu : ContDiffOn ℝ ∞ u s) : ContDiffOn ℝ ∞ (graphHorizontalCoordinatePair u) s :=
  Complex.equivRealProdCLM.symm.contDiff.comp_contDiffOn
    (Complex.reCLM.contDiff.contDiffOn.prodMk hu)

/-- Once a genuine global inverse exists, invertible derivatives upgrade its
regularity on the ENTIRE actual target. No new inverse map is postulated. -/
theorem global_chart_inverse_contDiffOn_infty
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : OpenPartialHomeomorph E V) (he : ContDiffOn ℝ ∞ e e.source)
    (hd : ∀ x ∈ e.source, ∃ L : E ≃L[ℝ] V, HasFDerivAt e (L : E →L[ℝ] V) x) :
    ContDiffOn ℝ ∞ e.symm e.target := by
  intro y hy
  have hx := e.map_target hy
  obtain ⟨L,hL⟩ := hd (e.symm y) hx
  exact (e.contDiffAt_symm hy hL (he.contDiffAt (e.open_source.mem_nhds hx))).contDiffWithinAt

open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionPullbackMetric
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (F : C2Immersion 3 (M := M) (𝓡∂ 2))

theorem ArticleExteriorMinimalSurface.graph_global_conformal_exterior_chart_smooth_exists
    (S : ArticleExteriorMinimalSurface F) (G : RegularGraphEndPresentation F.toFun) :
    ∃ u : ℂ → ℝ, ∃ e : OpenPartialHomeomorph ℂ ℂ, ∃ P Q L : ℝ,
      G.radius < P ∧ P ≤ Q ∧ (∀ x, e x = graphHorizontalCoordinatePair u x) ∧
      e.source = {x : ℂ | P < ‖x‖} ∩ (graphHorizontalCoordinatePair u) ⁻¹' {y : ℂ | Q < ‖y‖} ∧
      e.target = {y : ℂ | Q < ‖y‖} ∧ ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      {x : ℂ | L < ‖x‖} ⊆ e.source ∧ e.source ⊆ {x : ℂ | G.radius < ‖x‖} ∧
      (∀ z : ℂ, G.radius < ‖z‖ → HasFDerivAt u (graphHorizontalConjugateForm G.height z) z) ∧
      (∃ B R : ℝ, 0 ≤ B ∧ ∀ z : ℂ, R < ‖z‖ → ‖e z-z‖ ≤ B) ∧
      ∀ z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}}, z.1 ∈ e.source → ∀ v w : ℂ,
        inner ℝ (fderiv ℝ e z.1 v) (fderiv ℝ e z.1 w) =
          graphHorizontalConformalFactor G.height z.1 * pullbackInner F (G.parameter z : M)
            (fderiv ℝ (G.sourceCoordinateParameter (I := (𝓡∂ 2)) z) z.1 v)
            (fderiv ℝ (G.sourceCoordinateParameter (I := (𝓡∂ 2)) z) z.1 w) := by
  obtain ⟨u,e,P,Q,L,hPG,hPQ,he,hes,het,hce,hci,htail,hsource,hdu,hb,hm⟩ :=
    S.graph_global_conformal_exterior_chart_with_decay_exists F G
  have hu := graphHorizontalConjugate_contDiffOn_infty (isOpen_complexExterior G.radius) G.height_smooth hdu
  have hpair := graphHorizontalCoordinatePair_contDiffOn_infty hu
  have heq : (e : ℂ → ℂ) = graphHorizontalCoordinatePair u := funext he
  have hesmooth : ContDiffOn ℝ ∞ e e.source := by
    rw [heq]
    exact hpair.mono hsource
  have hd : ∀ x ∈ e.source, ∃ L : ℂ ≃L[ℝ] ℂ, HasFDerivAt e (L : ℂ →L[ℝ] ℂ) x := by
    intro x hx
    have hinj := graphHorizontalCoordinatePair_fderiv_injective (hdu x (hsource hx))
    let L := (LinearEquiv.ofBijective (fderiv ℝ (graphHorizontalCoordinatePair u) x).toLinearMap
      ⟨hinj,LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv
    refine ⟨L,?_⟩
    rw [heq]
    exact ((hpair.contDiffAt ((isOpen_complexExterior G.radius).mem_nhds (hsource hx))).differentiableAt
      (by simp)).hasFDerivAt
  exact ⟨u,e,P,Q,L,hPG,hPQ,he,hes,het,hesmooth,
    global_chart_inverse_contDiffOn_infty e hesmooth hd,htail,hsource,hdu,hb,hm⟩

theorem complex_exterior_reciprocal_chart_of_contDiffOn (e : OpenPartialHomeomorph ℂ ℂ) {n : WithTop ℕ∞}
    {Q : ℝ} (hQ : 0 < Q) (het : e.target = {y : ℂ | Q < ‖y‖})
    (hce : ContDiffOn ℝ n e e.source) (hci : ContDiffOn ℝ n e.symm e.target) :
    ∃ p : OpenPartialHomeomorph ℂ ℂ, (∀ x, p x = (e x)⁻¹) ∧ p.source = e.source ∧
      p.target = {w : ℂ | w ≠ 0 ∧ ‖w‖ < Q⁻¹} ∧
      ContDiffOn ℝ n p p.source ∧ ContDiffOn ℝ n p.symm p.target := by
  let p := e.trans HuberOssermanBridge.reciprocalOpenPartialHomeomorph
  have hn (x : ℂ) (hx : x ∈ e.source) : e x ≠ 0 := by
    have hy := e.map_source hx
    rw [het] at hy
    exact norm_pos_iff.mp (hQ.trans hy)
  have hps : p.source = e.source := by
    ext x
    change x ∈ e.source ∧ e x ≠ 0 ↔ x ∈ e.source
    exact ⟨And.left,fun hx ↦ ⟨hx,hn x hx⟩⟩
  have hpt : p.target = {w : ℂ | w ≠ 0 ∧ ‖w‖ < Q⁻¹} := by
    ext w
    rw [OpenPartialHomeomorph.trans_target,het]
    change w ≠ 0 ∧ Q < ‖w⁻¹‖ ↔ w ≠ 0 ∧ ‖w‖ < Q⁻¹
    rw [norm_inv]
    exact ⟨fun hw ↦ ⟨hw.1,(lt_inv_comm₀ hQ (norm_pos_iff.mpr hw.1)).mp hw.2⟩,
      fun hw ↦ ⟨hw.1,(lt_inv_comm₀ hQ (norm_pos_iff.mpr hw.1)).mpr hw.2⟩⟩
  refine ⟨p,(fun x ↦ rfl),hps,hpt,?_,?_⟩
  · rw [hps]
    intro x hx
    exact ((hce.contDiffAt (e.open_source.mem_nhds hx)).inv (hn x hx)).contDiffWithinAt
  · intro w hw
    have hw' := hw
    rw [hpt] at hw'
    have hi : w⁻¹ ∈ e.target := by
      rw [het]
      change Q < ‖w⁻¹‖
      rw [norm_inv]
      exact (lt_inv_comm₀ hQ (norm_pos_iff.mpr hw'.1)).mpr hw'.2
    exact ((hci.contDiffAt (e.open_target.mem_nhds hi)).comp w
      (contDiffAt_id.inv hw'.1)).contDiffWithinAt


end SteklovLean.Realization.Finite


