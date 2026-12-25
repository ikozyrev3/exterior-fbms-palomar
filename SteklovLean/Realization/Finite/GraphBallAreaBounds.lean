module

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import SteklovLean.Realization.Finite.GraphAreaMinimization
public import SteklovLean.Realization.Finite.GraphPlanarCutoffs
public import SteklovLean.Realization.Finite.GraphSobolevEnergyStep

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

def graphBallAreaExcess (f : ℂ → ℝ) (p : ℂ) (R : ℝ) : ℝ :=
  ∫ z in Metric.closedBall p (R/2), heightGraphAreaDensity f z-1


theorem complex_closedBall_volume_real (p : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    (volume (Metric.closedBall p R)).toReal = Real.pi*R^2 := by
  simp [Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hR, mul_comm]

theorem graphCutoff_error_integral_le_height_bound {f η : ℂ → ℝ} {s K : Set ℂ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) (hη : ContDiff ℝ ∞ η)
    (hc : HasCompactSupport η) (hηK : tsupport η ⊆ K) (hK : IsCompact K) (hKs : K ⊆ s)
    (c H L : ℝ) (hH : 0 ≤ H) (hL : 0 ≤ L)
    (hheight : ∀ z ∈ K, |f z-c| ≤ H) (hbound : ∀ z ∈ K, ‖fderiv ℝ η z‖ ≤ L) :
    (∫ z, graphCutoffEuclideanError (fun w ↦ f w-c) η z) ≤
      H^2*L^2*(volume K).toReal := by
  have hi := graphCutoffEuclideanError_integral_le hs (hf.sub (contDiffOn_const (c := c)))
    hη hc hηK hK hKs L hL hbound
  have hfint := (((hf.sub (contDiffOn_const (c := c))).pow 2).continuousOn.mono hKs).integrableOn_compact (μ := (volume : Measure ℂ)) hK
  have hcint : IntegrableOn (fun _ : ℂ ↦ H^2) K (volume : Measure ℂ) :=
    integrableOn_const hK.measure_ne_top
  have hh := setIntegral_mono_on hfint hcint hK.measurableSet (fun z hz ↦ by
    simpa only [sq_abs] using (pow_le_pow_left₀ (abs_nonneg (f z-c)) (hheight z hz) 2))
  rw [setIntegral_const] at hh
  have hm := mul_le_mul_of_nonneg_left hh (sq_nonneg L)
  dsimp only [smul_eq_mul, measureReal_def] at hm
  nlinarith

theorem graphBallAreaExcess_le_weighted {f η : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) (hη : ContDiff ℝ ∞ η)
    (hc : HasCompactSupport η) (hsupp : tsupport η ⊆ s) (p : ℂ) (R : ℝ)
    (hinner : Metric.closedBall p (R/2) ⊆ s)
    (hone : ∀ z ∈ Metric.closedBall p (R/2), η z = 1) :
    graphBallAreaExcess f p R ≤ ∫ z, graphWeightedAreaExcess f η z := by
  have hI := (((heightGraphAreaDensity_continuousOn hs hf).sub (continuousOn_const (c := (1 : ℝ)))).mono
    hinner).integrableOn_compact (μ := (volume : Measure ℂ)) (isCompact_closedBall p (R/2))
  have hi := hI.integrable_indicator Metric.isClosed_closedBall.measurableSet
  have hh := integral_mono hi (graphWeightedAreaExcess_integrable hs hf hη hc hsupp) (fun z ↦ by
    by_cases hz : z ∈ Metric.closedBall p (R/2)
    · simp [indicator_of_mem hz, graphWeightedAreaExcess, hone z hz]
    · rw [indicator_of_notMem hz]
      exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (heightGraphAreaDensity_ge_one f z)))
  rw [integral_indicator Metric.isClosed_closedBall.measurableSet] at hh
  exact hh

theorem norm_bounds_on_quarter_ball (p z : ℂ)
    (hz : z ∈ Metric.closedBall p (‖p‖/4)) :
    3*‖p‖/4 ≤ ‖z‖ ∧ ‖z‖ ≤ 5*‖p‖/4 := by
  have hd : ‖z-p‖ ≤ ‖p‖/4 := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hz
  have h1 := norm_sub_norm_le z p
  have h2 := norm_sub_norm_le p z
  rw [norm_sub_rev] at h2
  constructor <;> linarith

open Bundle Manifold
open scoped Manifold
open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionPullbackMetric
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (F : C2Immersion 3 (M := M) (𝓡∂ 2))

/-- A universal profile constant controls actual half-ball area excess by
height oscillation, with no gradient or ellipticity hypothesis. -/
theorem ArticleExteriorMinimalSurface.graph_ball_area_excess_bound
    (S : ArticleExteriorMinimalSurface F) (G : RegularGraphEndPresentation F.toFun) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p : ℂ, ∀ R : ℝ, 0 < R →
      Metric.closedBall p R ⊆ {z : ℂ | G.radius < ‖z‖} →
      ∀ c H : ℝ, 0 ≤ H → (∀ z ∈ Metric.closedBall p R, |G.height z-c| ≤ H) →
        graphBallAreaExcess G.height p R ≤ 64*Real.pi*C ^ 2*H^2 := by
  obtain ⟨C, hC, hb⟩ := graphPlanarCutoff_exists_uniform_bound
  refine ⟨C, hC, ?_⟩
  intro p R hR hKs c H hH hheight
  have hr : 0 ≤ R/2 := by linarith
  have hrr : R/2 < R := by linarith
  have hη := graphPlanarCutoff_contDiff p (R/2) R
  have hcompact := graphPlanarCutoff_hasCompactSupport (c := p) hr hrr
  have hsupp := graphPlanarCutoff_support (c := p) hr hrr
  have hone : ∀ z ∈ Metric.closedBall p (R/2), graphPlanarCutoff p (R/2) R z = 1 :=
    fun z hz ↦ graphPlanarCutoff_one hr hrr hz
  have hL : ∀ z ∈ Metric.closedBall p R,
      ‖fderiv ℝ (graphPlanarCutoff p (R/2) R) z‖ ≤ 4*C/R := by
    intro z _
    convert! hb p (R/2) R hr hrr z using 1 <;> field_simp <;> ring
  have hi := graphBallAreaExcess_le_weighted (isOpen_complexExterior G.radius) G.height_smooth
    hη hcompact (hsupp.trans hKs) p R
    ((Metric.closedBall_subset_closedBall (show R/2 ≤ R by linarith)).trans hKs) hone
  have hw := S.graph_height_controlled_area_excess F G _ hη hcompact (hsupp.trans hKs) c
  have he := graphCutoff_error_integral_le_height_bound (isOpen_complexExterior G.radius)
    G.height_smooth hη hcompact hsupp (isCompact_closedBall p R) hKs c H (4*C/R) hH
    (by positivity) hheight hL
  have hm := mul_le_mul_of_nonneg_left he (show (0 : ℝ) ≤ 4 by norm_num)
  have hsimp : 4*(H^2*(4*C/R)^2*(volume (Metric.closedBall p R)).toReal) =
      64*Real.pi*C ^ 2*H^2 := by
    rw [complex_closedBall_volume_real p hR.le]
    field_simp
    <;> ring
  rw [hsimp] at hm
  exact hi.trans (hw.trans hm)


end SteklovLean.Realization.Finite


