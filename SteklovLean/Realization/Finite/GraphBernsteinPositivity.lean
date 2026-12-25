module

public import SteklovLean.Realization.Finite.GraphBallAreaBounds
public import SteklovLean.Realization.Finite.GraphBernsteinCoercivity
public import SteklovLean.Realization.Finite.UniformLogarithmicHeights

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace SteklovLean.Realization.Finite
open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionPullbackMetric

theorem graphBernsteinPhase_dual_coercive {f : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) {z : ℂ} (hz : z ∈ s)
    (p : ℂ) {R H : ℝ} (hR : 0 < R) (hH : 0 < H) (hHR : H ≤ R/8)
    (hzR : ‖z-p‖ ≤ R) (hW : 2 ≤ heightGraphAreaDensity f z) :
    1/(32*H^2) ≤ graphDualMetricQuadratic f z
      (graphHorizontalGradient (graphBernsteinPhase f p R H) z) := by
  have hnorm : ‖z-p‖^2 ≤ R^2 := by nlinarith [norm_nonneg (z-p)]
  have hr : (-2/R^2)^2*‖z-p‖^2 ≤ 4/R^2 := by
    calc
      _ ≤ (-2/R^2)^2*R^2 := mul_le_mul_of_nonneg_left hnorm (sq_nonneg _)
      _ = _ := by field_simp <;> norm_num
  have hsq : 64*H^2 ≤ R^2 := by nlinarith [sq_nonneg (R-8*H)]
  have habs : 4/R^2 ≤ 1/(16*H^2) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith
  have he : (1/(2*H))^2*(3/4)/2-1/(16*H^2) = 1/(32*H^2) := by
    field_simp
    <;> ring
  have hl := graphBernsteinPhase_dual_lower hs hf hz p R H hW
  rw [← he]
  linarith

theorem graphBernsteinPhase_pair_coercive {f : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) {z : ℂ} (hz : z ∈ s)
    (p : ℂ) {R H : ℝ} (hR : 0 < R) (hH : 0 < H) (hHR : H ≤ R/8)
    (hzR : ‖z-p‖ ≤ R) (hW : 2 ≤ heightGraphAreaDensity f z) :
    heightGraphAreaDensity f z/(32*H^2) ≤
      graphAreaMetricPair f (graphBernsteinPhase f p R H) (graphBernsteinPhase f p R H) z := by
  rw [graphAreaMetricPair_eq_dual]
  simpa only [mul_one_div] using mul_le_mul_of_nonneg_left
    (graphBernsteinPhase_dual_coercive hs hf hz p hR hH hHR hzR hW)
    (le_of_lt (heightGraphAreaDensity_pos f z))

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (F : C2Immersion 3 (M := M) (𝓡∂ 2))

theorem ArticleExteriorMinimalSurface.graph_bernstein_weight_positive
    (S : ArticleExteriorMinimalSurface F) (G : RegularGraphEndPresentation F.toFun)
    (p : ℂ) {R H : ℝ} (hR : 0 < R) (hH : 0 < H) (hHR : H ≤ R/8)
    (z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}})
    (hzR : ‖z.1-p‖ ≤ R) (hW : 2 ≤ heightGraphAreaDensity G.height z.1) :
    0 < graphAreaMetricDivergence G.height
      (graphBernsteinExpWeight (graphBernsteinPhase G.height p R H) (256*H^2/R^2)) z.1 := by
  rw [S.graph_bernstein_weight_operator F G]
  have hpair := graphBernsteinPhase_pair_coercive (isOpen_complexExterior G.radius)
    G.height_smooth z.2 p hR hH hHR hzR hW
  have hκ : 0 < 256*H^2/R^2 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hpair (le_of_lt hκ)
  have he : (256*H^2/R^2)*(heightGraphAreaDensity G.height z.1/(32*H^2)) =
      8*heightGraphAreaDensity G.height z.1/R^2 := by
    field_simp
    <;> ring
  rw [he] at hmul
  have hi : (heightGraphAreaDensity G.height z.1)⁻¹ ≤ 1 := by
    simpa only [one_div_one, one_div, inv_one] using
      one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) (by linarith : 1 ≤ heightGraphAreaDensity G.height z.1)
  have hp : 0 < (-2/R^2)*(heightGraphAreaDensity G.height z.1+
      (heightGraphAreaDensity G.height z.1)⁻¹)+
      (256*H^2/R^2)*graphAreaMetricPair G.height (graphBernsteinPhase G.height p R H)
        (graphBernsteinPhase G.height p R H) z.1 := by
    have hl : 0 < (-2/R^2)*(heightGraphAreaDensity G.height z.1+
        (heightGraphAreaDensity G.height z.1)⁻¹)+8*heightGraphAreaDensity G.height z.1/R^2 := by
      apply (mul_pos_iff_of_pos_right (sq_pos_of_pos hR)).mp
      field_simp
      nlinarith
    linarith
  have hh := mul_pos hκ hp
  apply mul_pos (Real.exp_pos _) _
  convert! hh using 1 <;> ring

theorem ArticleExteriorMinimalSurface.graph_bernstein_localMax_density_lt_two
    (S : ArticleExteriorMinimalSurface F) (G : RegularGraphEndPresentation F.toFun)
    (p : ℂ) {R H : ℝ} (hR : 0 < R) (hH : 0 < H) (hHR : H ≤ R/8)
    (z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}})
    (hzR : ‖z.1-p‖ ≤ R)
    (hη : 0 ≤ graphBernsteinExpWeight (graphBernsteinPhase G.height p R H) (256*H^2/R^2) z.1)
    (hmax : IsLocalMax (fun w ↦
      graphBernsteinExpWeight (graphBernsteinPhase G.height p R H) (256*H^2/R^2) w *
        heightGraphAreaDensity G.height w) z.1) :
    heightGraphAreaDensity G.height z.1 < 2 := by
  by_contra hn
  have hp := S.graph_bernstein_weight_positive F G p hR hH hHR z hzR (le_of_not_gt hn)
  have hm := S.graph_density_localMax_criterion F G _
    (graphBernsteinExpWeight_contDiffOn (graphBernsteinPhase_contDiffOn G.height_smooth p R H) _)
    z hη hmax
  linarith

theorem ArticleExteriorMinimalSurface.graph_bernstein_height_gradient_bound
    (S : ArticleExteriorMinimalSurface F) (G : RegularGraphEndPresentation F.toFun)
    (p : ℂ) {R H : ℝ} (hR : 0 < R) (hH : 0 < H) (hHR : H ≤ R/8)
    (hdom : Metric.closedBall p R ⊆ {w : ℂ | G.radius < ‖w‖})
    (hheight : ∀ w ∈ Metric.closedBall p R, G.height w-G.height p ≤ H) :
    heightGraphAreaDensity G.height p ≤
      2*(Real.exp (256*H^2/R^2)-1)/(Real.exp ((256*H^2/R^2)/2)-1) := by
  let κ : ℝ := 256*H^2/R^2
  let η := graphBernsteinExpWeight (graphBernsteinPhase G.height p R H) κ
  let W := heightGraphAreaDensity G.height
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hp : p ∈ Metric.closedBall p R := Metric.mem_closedBall_self (le_of_lt hR)
  have hηsmooth := graphBernsteinExpWeight_contDiffOn
    (graphBernsteinPhase_contDiffOn G.height_smooth p R H) κ
  have hWcont := heightGraphAreaDensity_continuousOn (isOpen_complexExterior G.radius) G.height_smooth
  have hcont : ContinuousOn (fun w ↦ η w*W w) (Metric.closedBall p R) :=
    (hηsmooth.continuousOn.mul hWcont).mono hdom
  obtain ⟨z, hz, hm⟩ := (isCompact_closedBall p R).exists_isMaxOn ⟨p,hp⟩ hcont
  have hcenter : η p = Real.exp (κ/2)-1 := by
    dsimp [η, graphBernsteinExpWeight]
    rw [graphBernsteinPhase_center G.height p R hH]
    congr 2
    ring
  have hηp : 0 < η p := by
    rw [hcenter]
    have he := Real.one_lt_exp_iff.mpr (by linarith : 0 < κ/2)
    linarith
  have hzp : 0 < η z*W z :=
    (mul_pos hηp (heightGraphAreaDensity_pos G.height p)).trans_le (hm hp)
  have hηz : 0 < η z := (mul_pos_iff_of_pos_right (heightGraphAreaDensity_pos G.height z)).mp hzp
  have hzR : ‖z-p‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hz
  have hzint : ‖z-p‖ < R := by
    by_contra hn
    have heq : ‖z-p‖ = R := le_antisymm hzR (le_of_not_gt hn)
    have hphase := graphBernsteinPhase_boundary G.height p z hR hH heq (hheight z hz)
    have hexp : Real.exp (κ*graphBernsteinPhase G.height p R H z) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hκ) hphase)
    have : η z ≤ 0 := by dsimp [η, graphBernsteinExpWeight]; linarith
    linarith
  have hlocal : IsLocalMax (fun w ↦ η w*W w) z := hm.isLocalMax
    (Metric.closedBall_mem_nhds_of_mem (by simpa only [Metric.mem_ball, dist_eq_norm] using hzint))
  have hWz : W z < 2 := S.graph_bernstein_localMax_density_lt_two F G p hR hH hHR
    ⟨z,hdom hz⟩ hzR (le_of_lt hηz) hlocal
  have hphase := graphBernsteinPhase_le_one G.height p z R H hH (hheight z hz)
  have hηupper : η z ≤ Real.exp κ-1 := by
    have he := Real.exp_le_exp.mpr (mul_le_of_le_one_right (le_of_lt hκ) hphase)
    dsimp [η, graphBernsteinExpWeight]
    linarith
  have hprod : η p*W p ≤ 2*(Real.exp κ-1) := by
    have hh := mul_le_mul_of_nonneg_left (le_of_lt hWz) (le_of_lt hηz)
    have hmp : η p*W p ≤ η z*W z := hm hp
    linarith
  have hden : 0 < Real.exp (κ/2)-1 := by rwa [← hcenter]
  apply (le_div_iff₀ hden).2
  rw [hcenter] at hprod
  simpa only [W, κ, mul_comm] using hprod

theorem ArticleExteriorMinimalSurface.graph_bernstein_uniform_density_bound
    (S : ArticleExteriorMinimalSurface F) (G : RegularGraphEndPresentation F.toFun)
    (p : ℂ) {R H : ℝ} (hR : 0 < R) (hH : 0 < H) (hHR : H ≤ R/8)
    (hdom : Metric.closedBall p R ⊆ {w : ℂ | G.radius < ‖w‖})
    (hheight : ∀ w ∈ Metric.closedBall p R, G.height w-G.height p ≤ H) :
    heightGraphAreaDensity G.height p ≤ 2*(Real.exp 2+1) := by
  have hb := S.graph_bernstein_height_gradient_bound F G p hR hH hHR hdom hheight
  let κ : ℝ := 256*H^2/R^2
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hden : Real.exp (κ/2)-1 ≠ 0 := by
    have he := Real.one_lt_exp_iff.mpr (by linarith : 0 < κ/2)
    linarith
  have he : Real.exp κ = Real.exp (κ/2)*Real.exp (κ/2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hr : 2*(Real.exp κ-1)/(Real.exp (κ/2)-1) = 2*(Real.exp (κ/2)+1) := by
    rw [he]
    field_simp
    <;> ring
  change heightGraphAreaDensity G.height p ≤ 2*(Real.exp κ-1)/(Real.exp (κ/2)-1) at hb
  rw [hr] at hb
  have hs : 64*H^2 ≤ R^2 := by nlinarith [sq_nonneg (R-8*H)]
  have hκle : κ ≤ 4 := by
    apply (div_le_iff₀ (sq_pos_of_pos hR)).2
    nlinarith
  have hexp := Real.exp_le_exp.mpr (show κ/2 ≤ 2 by linarith)
  linarith

theorem ArticleExteriorMinimalSurface.graph_far_uniform_density_bound
    (S : ArticleExteriorMinimalSurface F) (G : RegularGraphEndPresentation F.toFun) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ p : ℂ, T ≤ ‖p‖ →
      heightGraphAreaDensity G.height p ≤ 2*(Real.exp 2+1) := by
  obtain ⟨R0, hR0, hsub⟩ := G.expansion.uniform_sublinear_bound
  obtain ⟨B, hB, hb⟩ := hsub (1/256) (by norm_num)
  let T := 4*(|G.radius|+R0+128*B+1)
  refine ⟨T, by dsimp [T]; nlinarith [abs_nonneg G.radius], ?_⟩
  intro p hp
  have hp0 : 0 < ‖p‖ := by dsimp [T] at hp; nlinarith [abs_nonneg G.radius]
  have hpR : R0 ≤ ‖p‖ := by dsimp [T] at hp; nlinarith [abs_nonneg G.radius]
  have hrad : ∀ z ∈ Metric.closedBall p (‖p‖/4), G.radius < ‖z‖ ∧ R0 ≤ ‖z‖ := by
    intro z hz
    have hh := (norm_bounds_on_quarter_ball p z hz).1
    dsimp [T] at hp
    constructor <;> nlinarith [le_abs_self G.radius, abs_nonneg G.radius]
  apply S.graph_bernstein_uniform_density_bound F G p
    (R := ‖p‖/4) (H := ‖p‖/32) (by positivity) (by positivity) (by linarith)
    (fun z hz ↦ (hrad z hz).1)
  intro z hz
  have hhz := hb z (hrad z hz).2
  have hhp := hb p hpR
  have hn := (norm_bounds_on_quarter_ball p z hz).2
  dsimp [T] at hp
  nlinarith [le_abs_self (G.height z), neg_le_abs (G.height p), abs_nonneg G.radius]

end SteklovLean.Realization.Finite


