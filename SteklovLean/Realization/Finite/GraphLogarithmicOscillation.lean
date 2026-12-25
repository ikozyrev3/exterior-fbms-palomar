module

public import SteklovLean.Realization.Finite.GraphScaleEvaluation

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace SteklovLean.Realization.Finite
open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionPullbackMetric

theorem log_sub_abs_le_one_of_comparable {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ≤ 2*b) (hba : b ≤ 2*a) : |Real.log a-Real.log b| ≤ 1 := by
  have hlog2 : Real.log 2 ≤ (1 : ℝ) := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<2)
    linarith
  have h1 := Real.log_le_log ha hab
  have h2 := Real.log_le_log hb hba
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hb.ne'] at h1
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) ha.ne'] at h2
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem LogarithmicHeightExpansion.uniform_quarter_ball_oscillation
    {f : ℂ → ℝ} {μ ζ : ℝ} (h : LogarithmicHeightExpansion f μ ζ) :
    ∃ H T : ℝ, 0 ≤ H ∧ 1 ≤ T ∧ ∀ p : ℂ, T ≤ ‖p‖ →
      ∀ z ∈ Metric.closedBall p (‖p‖/4), |f z-(μ*Real.log ‖p‖+ζ)| ≤ H := by
  obtain ⟨C,R0,hC,hR0,hrem⟩ := h
  refine ⟨|μ|+C,4*(R0+1),by positivity,by linarith,?_⟩
  intro p hp z hz
  obtain ⟨hlo,hhi⟩ := norm_bounds_on_quarter_ball p z hz
  have hp0 : 0 < ‖p‖ := by linarith
  have hzR : R0 ≤ ‖z‖ := by linarith
  have hz1 : 1 ≤ ‖z‖ := hR0.trans hzR
  have hz0 : 0 < ‖z‖ := by linarith
  have hlog := log_sub_abs_le_one_of_comparable hz0 hp0 (by linarith) (by linarith)
  have hrc : |logarithmicHeightRemainder f μ ζ z| ≤ C :=
    (hrem z hzR).trans (div_le_self hC hz1)
  have he : f z-(μ*Real.log ‖p‖+ζ) =
      μ*(Real.log ‖z‖-Real.log ‖p‖)+logarithmicHeightRemainder f μ ζ z := by
    unfold logarithmicHeightRemainder
    ring
  rw [he]
  calc
    _ ≤ |μ*(Real.log ‖z‖-Real.log ‖p‖)|+|logarithmicHeightRemainder f μ ζ z| := abs_add_le _ _
    _ = |μ| * |Real.log ‖z‖-Real.log ‖p‖|+|logarithmicHeightRemainder f μ ζ z| := by rw [abs_mul]
    _ ≤ |μ|+C := by nlinarith [mul_le_mul_of_nonneg_left hlog (abs_nonneg μ)]

theorem heightGraphAreaDensity_sub_one_le_half_derivative_sq (f : ℂ → ℝ) (p : ℂ) :
    heightGraphAreaDensity f p-1 ≤ ‖fderiv ℝ f p‖^2/2 := by
  have hs := heightGraphAreaDensity_sq f p
  rw [graphHorizontalGradient_norm_sq]
  nlinarith [sq_nonneg (heightGraphAreaDensity f p-1)]

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (F : C2Immersion 3 (M := M) (𝓡∂ 2))

theorem ArticleExteriorMinimalSurface.graph_far_area_excess_uniform_bound
    (S : ArticleExteriorMinimalSurface F) (G : RegularGraphEndPresentation F.toFun) :
    ∃ E T : ℝ, 0 ≤ E ∧ 1 ≤ T ∧ ∀ p : ℂ, T ≤ ‖p‖ →
      graphBallAreaExcess G.height p (‖p‖/4) ≤ E := by
  obtain ⟨C,hC,harea⟩ := S.graph_ball_area_excess_bound F G
  obtain ⟨H,T0,hH,hT0,hheight⟩ := G.expansion.uniform_quarter_ball_oscillation
  let T := 4*(|G.radius|+T0+1)
  refine ⟨64*Real.pi*C ^ 2*H ^ 2,T,by positivity,by dsimp [T]; nlinarith [abs_nonneg G.radius],?_⟩
  intro p hp
  have hp0 : 0 < ‖p‖ := by dsimp [T] at hp; nlinarith [abs_nonneg G.radius]
  have hpT : T0 ≤ ‖p‖ := by dsimp [T] at hp; nlinarith [abs_nonneg G.radius]
  apply harea p (‖p‖/4) (by positivity) _ (G.growth*Real.log ‖p‖+G.offset) H hH (hheight p hpT)
  intro z hz
  change G.radius < ‖z‖
  have hn := (norm_bounds_on_quarter_ball p z hz).1
  dsimp [T] at hp
  nlinarith [le_abs_self G.radius,abs_nonneg G.radius]

theorem ArticleExteriorMinimalSurface.graph_height_fderiv_inverse_radius_bound
    (S : ArticleExteriorMinimalSurface F) (G : RegularGraphEndPresentation F.toFun) :
    ∃ K T : ℝ, 0 ≤ K ∧ 1 ≤ T ∧ ∀ p : ℂ, T ≤ ‖p‖ →
      ‖fderiv ℝ G.height p‖ ≤ K/‖p‖ := by
  obtain ⟨A,T1,hA,hT1,hgrad⟩ := S.graph_far_squared_derivative_area_bound F G
  obtain ⟨E,T2,hE,hT2,harea⟩ := S.graph_far_area_excess_uniform_bound F G
  refine ⟨Real.sqrt (2*A*E),max T1 T2,Real.sqrt_nonneg _,hT1.trans (le_max_left _ _),?_⟩
  intro p hp
  have hp1 : T1 ≤ ‖p‖ := (le_max_left _ _).trans hp
  have hp2 : T2 ≤ ‖p‖ := (le_max_right _ _).trans hp
  have hp0 : 0 < ‖p‖ := by linarith
  have h1 := hgrad p hp1 1
  have hI := hgrad p hp1 Complex.I
  simp only [norm_one,Complex.norm_I,one_pow,mul_one,Real.norm_eq_abs,sq_abs] at h1 hI
  have he := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (harea p hp2) (sq_nonneg ‖p‖)) hA
  have hs : ‖fderiv ℝ G.height p‖^2 ≤ (2*A*E)/‖p‖^2 := by
    rw [graphHorizontalGradient_norm_sq]
    calc
      _ ≤ 2*(A*(E/‖p‖^2)) := by linarith
      _ = _ := by ring
  apply (le_div_iff₀ hp0).2
  apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by positivity),mul_pow]
  exact (le_div_iff₀ (sq_pos_of_pos hp0)).mp hs


end SteklovLean.Realization.Finite


