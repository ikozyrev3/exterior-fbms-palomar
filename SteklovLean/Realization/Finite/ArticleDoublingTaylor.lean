module

public import SteklovLean.Realization.Finite.ArticleDoublingTrace
public import SteklovLean.Realization.Finite.ArticleStackingNeumann

@[expose] public section

/-! The doubling middle graph at every half centre in one common vertical disk. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder isCompact_time_truncation)
open FinitePunctureCompactness FinitePunctureHausdorff
open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureOpenCharts

open scoped ContDiff
open Metric

theorem doubling_middle_taylor {c α : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (ha : 0 < α) (ha1 : α < 1) :
    ∃ (e0 : stackBaseChart) (G : ℝ × ℝ → ℝ) (ε C : ℝ),
      0 < ε ∧ 0 < C ∧ ContDiffAt ℝ ∞ G 0 ∧ G 0 = 0 ∧ fderiv ℝ G 0 = 0 ∧
      (∀ᶠ y : ℝ in 𝓝 0, HasDerivAt (fun x : ℝ => G (x,y)) 0 0) ∧
      fderiv ℝ (fderiv ℝ G) 0 (1,0) (0,1) = 0 ∧
      fderiv ℝ (fderiv ℝ G) 0 (0,1) (1,0) = 0 ∧
      stackTrace G = 0 ∧
      (∀ r : ℝ, 0 < r → r < ε →
        ScaledHolder.MemScaledHolder (ball 0 r) 4 α r (G - (fun x : ℝ × ℝ => 1/2 * articleBridgeMiddleGraphTraceFreeCoefficient (Function.curry G) * (x.1^2-x.2^2))) ∧
        ScaledHolder.scaledHolderNorm (ball 0 r) 4 α r (G - (fun x : ℝ × ℝ => 1/2 * articleBridgeMiddleGraphTraceFreeCoefficient (Function.curry G) * (x.1^2-x.2^2))) ≤ C*r^3) ∧
      ∀ θ : ℝ, let e := articleActualAnnulusVerticalChartAt e0 θ
        (Real.artanh c,θ) ∈ e.source ∧ ball 0 ε ⊆ e.target ∧
        e.symm 0 = (Real.artanh c,θ) ∧
        ∀ w ∈ e.target, articleAnnulusVerticalParam c θ (e.symm w) = (w,G w) := by
  obtain ⟨e0,he,ht,h0,hs,hG,hv,hj,hg⟩ :=
    articleActualAnnulus_verticalGraph_height_zero_jet (θ := 0) hc hc1
  let G := fun y => (articleAnnulusVerticalParam c 0 (e0.symm y)).2
  have hn := annulus_edge_neumann hc hc1 he ht h0 hs hg hG
  obtain ⟨hxy,hyx,ε,C,hε,hC,rem⟩ := stack_middle_taylor G hG hv hj hn ha ha1
  have trace := annulus_graph_trace_zero hc hc1 he hG hv hj hg
  have quad : stackQuadratic G = fun x : ℝ × ℝ => 1/2 *
      articleBridgeMiddleGraphTraceFreeCoefficient (Function.curry G) * (x.1^2-x.2^2) := by
    funext x
    simp [stackQuadratic,show stackTrace G = 0 from trace]
  rw [quad] at rem
  obtain ⟨δ,hδ,sub⟩ := Metric.mem_nhds_iff.mp (e0.open_target.mem_nhds ht)
  refine ⟨e0,G,min ε δ,C,lt_min hε hδ,hC,hG,hv,hj,hn,hxy,hyx,trace,
    fun r hr hr' => rem r hr (lt_min_iff.mp hr').1,?_⟩
  intro θ e
  have ht' : e.target = e0.target := by simp [e,articleActualAnnulusVerticalChartAt]
  have inv (w : ℝ × ℝ) : e.symm w = ((e0.symm w).1,(e0.symm w).2 + θ) := rfl
  have center : e.symm 0 = (Real.artanh c,θ) := by rw [inv,h0]; simp
  refine ⟨?_,?_,center,?_⟩
  · rw [← center]
    exact e.map_target (by rwa [ht'])
  · rw [ht']
    exact (ball_subset_ball (min_le_right ε δ)).trans sub
  intro w hw
  rw [inv,articleAnnulusVerticalParam_azimuth_shift]
  exact hg w (by rwa [← ht'])

end SteklovLean.Realization.Finite.BridgeScale
