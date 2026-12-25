module

public import SteklovLean.Realization.Finite.GraphUniformIteration

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal NNReal
namespace SteklovLean.Realization.Finite

def graphIterationScaleConstant (B C : ℝ) : ℝ :=
  16*(SNormLESNormFDerivOfEqConst ℝ (volume : Measure ℂ) (4/3) : ℝ)^2 *
    Real.sqrt (Real.pi/64)*((8*B^3+2)*(64*C)^2)


theorem graph_far_iteration_factor_ne_top (p : ℂ) (B C : ℝ) :
    16*graphLpStepFactor (Metric.closedBall p (‖p‖/8)) B (64*C/‖p‖) 1 ≠ (∞ : ℝ≥0∞) := by
  have hv := (isCompact_closedBall p (‖p‖/8)).measure_ne_top (μ := (volume : Measure ℂ))
  unfold graphLpStepFactor
  finiteness

theorem graph_far_iteration_factor_toReal (p : ℂ) (hp : 0 < ‖p‖)
    {B : ℝ} (hB : 1 ≤ B) (C : ℝ) :
    (16*graphLpStepFactor (Metric.closedBall p (‖p‖/8)) B (64*C/‖p‖) 1).toReal =
      graphIterationScaleConstant B C/‖p‖ := by
  have hs : (Real.pi*(‖p‖/8)^2)^(1/2 : ℝ) = Real.sqrt (Real.pi/64)*‖p‖ := by
    rw [← Real.sqrt_eq_rpow]
    rw [show Real.pi*(‖p‖/8)^2 = (Real.pi/64)*‖p‖^2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (le_of_lt hp)]
  unfold graphLpStepFactor
  simp only [Nat.cast_one, one_pow, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_pow, ENNReal.coe_toReal, ← ENNReal.toReal_rpow]
  rw [ENNReal.toReal_ofReal (by positivity), complex_closedBall_volume_real p (by positivity), hs]
  unfold graphIterationScaleConstant
  field_simp
  <;> ring

theorem graph_directional_derivative_sq_le_excess (f : ℂ → ℝ) (z v : ℂ)
    {B : ℝ} (hW : heightGraphAreaDensity f z ≤ B) :
    ‖fderiv ℝ f z v‖^2 ≤ (B+1)*‖v‖^2*(heightGraphAreaDensity f z-1) := by
  have hsq := heightGraphAreaDensity_sq f z
  have hge := heightGraphAreaDensity_ge_one f z
  have he : ‖fderiv ℝ f z‖^2 ≤ (B+1)*(heightGraphAreaDensity f z-1) := by
    rw [graphHorizontalGradient_norm_sq]
    nlinarith [mul_nonneg (sub_nonneg.mpr hW) (sub_nonneg.mpr hge)]
  have hop := (fderiv ℝ f z).le_opNorm v
  have hh := pow_le_pow_left₀ (norm_nonneg _) hop 2
  rw [mul_pow] at hh
  have hm := mul_le_mul_of_nonneg_right he (sq_nonneg ‖v‖)
  convert! hh.trans hm using 1 <;> ring

theorem RegularGraphEndPresentation.directional_integral_sq_le_excess
    {M : Type*} [TopologicalSpace M] {X : M → ExteriorAmbient}
    (G : RegularGraphEndPresentation X) {K : Set ℂ} (hK : IsCompact K)
    (hKs : K ⊆ {z : ℂ | G.radius < ‖z‖}) (B : ℝ)
    (hW : ∀ z ∈ K, heightGraphAreaDensity G.height z ≤ B) (v : ℂ) :
    (∫ z in K, ‖fderiv ℝ G.height z v‖^2) ≤
      (B+1)*‖v‖^2*(∫ z in K, heightGraphAreaDensity G.height z-1) := by
  have hu := ((G.height_smooth.fderiv_of_isOpen (isOpen_complexExterior G.radius)
    (m := ∞) (by simp)).clm_apply (contDiffOn_const (c := v))).continuousOn
  have hi := ((hu.norm.pow 2).mono hKs).integrableOn_compact (μ := (volume : Measure ℂ)) hK
  have hw : IntegrableOn (fun z ↦ heightGraphAreaDensity G.height z-1) K volume :=
    (((heightGraphAreaDensity_continuousOn (isOpen_complexExterior G.radius)
    G.height_smooth).sub continuousOn_const).mono hKs).integrableOn_compact (μ := (volume : Measure ℂ)) hK
  rw [← integral_const_mul]
  apply integral_mono_ae hi (hw.const_mul _)
  exact (ae_restrict_mem hK.measurableSet).mono
    (fun z hz ↦ graph_directional_derivative_sq_le_excess G.height z v (hW z hz))

theorem real_sq_le_of_enorm_L2_bound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (u : α → ℝ) (hu : AEStronglyMeasurable u μ)
    (x : α) (D : ℝ≥0∞) (hDt : D ≠ (∞ : ℝ≥0∞))
    (hLt : eLpNorm u 2 μ ≠ (∞ : ℝ≥0∞))
    (hi : Integrable (fun z ↦ ‖u z‖^2) μ)
    (hb : ‖u x‖ₑ ≤ D*eLpNorm u 2 μ) :
    ‖u x‖^2 ≤ D.toReal^2*(∫ z, ‖u z‖^2 ∂μ) := by
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top hDt hLt) hb
  simp only [toReal_enorm, ENNReal.toReal_mul] at ht
  have hs := pow_le_pow_left₀ (norm_nonneg _) ht 2
  rw [mul_pow] at hs
  have he := congrArg ENNReal.toReal (measure_eLpNorm_two_sq_eq_integral μ u hu hi)
  have hn : 0 ≤ ∫ z, ‖u z‖^2 ∂μ := integral_nonneg (fun z ↦ sq_nonneg _)
  simp only [ENNReal.toReal_pow, ENNReal.toReal_ofReal hn] at he
  rwa [he] at hs

open Bundle Manifold
open scoped Manifold
open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionPullbackMetric
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (F : C2Immersion 3 (M := M) (𝓡∂ 2))

theorem ArticleExteriorMinimalSurface.graph_far_squared_derivative_area_bound
    (S : ArticleExteriorMinimalSurface F) (G : RegularGraphEndPresentation F.toFun) :
    ∃ A T : ℝ, 0 ≤ A ∧ 1 ≤ T ∧ ∀ p : ℂ, T ≤ ‖p‖ → ∀ v : ℂ,
      ‖fderiv ℝ G.height p v‖^2 ≤ A*‖v‖^2*
        (graphBallAreaExcess G.height p (‖p‖/4)/‖p‖^2) := by
  obtain ⟨C,T0,hC,hT0,hpoint⟩ := S.graph_far_pointwise_uniform_iteration F G
  obtain ⟨T1,hT1,hW⟩ := S.graph_far_uniform_density_bound F G
  let B : ℝ := 2*(Real.exp 2+1)
  have hB : 1 ≤ B := by dsimp [B]; linarith [Real.exp_pos (2 : ℝ)]
  let A := (graphIterationScaleConstant B C)^2*(B+1)
  let T := 4*(|G.radius|+T0+T1+1)
  refine ⟨A,T,by dsimp [A]; positivity,by dsimp [T]; nlinarith [abs_nonneg G.radius],?_⟩
  intro p hp v
  have hp0 : 0 < ‖p‖ := by dsimp [T] at hp; nlinarith [abs_nonneg G.radius]
  have hpT : T0 ≤ ‖p‖ := by dsimp [T] at hp; nlinarith [abs_nonneg G.radius]
  let K := Metric.closedBall p (‖p‖/8)
  have hrad : ∀ z ∈ K, G.radius < ‖z‖ ∧ T1 ≤ ‖z‖ := by
    intro z hz
    have hzq : z ∈ Metric.closedBall p (‖p‖/4) :=
      Metric.closedBall_subset_closedBall (by linarith) hz
    have hn := (norm_bounds_on_quarter_ball p z hzq).1
    dsimp [T] at hp
    constructor <;> nlinarith [le_abs_self G.radius, abs_nonneg G.radius]
  have hKs : K ⊆ {z : ℂ | G.radius < ‖z‖} := fun z hz ↦ (hrad z hz).1
  have hu := ((G.height_smooth.fderiv_of_isOpen (isOpen_complexExterior G.radius)
    (m := ∞) (by simp)).clm_apply (contDiffOn_const (c := v))).continuousOn
  have hi := ((hu.norm.pow 2).mono hKs).integrableOn_compact (μ := (volume : Measure ℂ))
    (isCompact_closedBall p (‖p‖/8))
  have hmeas : AEStronglyMeasurable (fun z ↦ fderiv ℝ G.height z v)
      (volume.restrict K) :=
    (hu.mono hKs).aestronglyMeasurable
      (isCompact_closedBall p (‖p‖/8)).measurableSet
  have hs := real_sq_le_of_enorm_L2_bound (volume.restrict K)
    (fun z ↦ fderiv ℝ G.height z v) hmeas p _ (graph_far_iteration_factor_ne_top p B C)
    (ne_of_lt (G.directional_L2_lt_top (isCompact_closedBall p _) hKs v)) hi (hpoint p hpT v)
  rw [graph_far_iteration_factor_toReal p hp0 hB C] at hs
  have he := G.directional_integral_sq_le_excess (isCompact_closedBall p (‖p‖/8)) hKs B
    (fun z hz ↦ hW z (hrad z hz).2) v
  have heq : (∫ z in K, heightGraphAreaDensity G.height z-1) =
      graphBallAreaExcess G.height p (‖p‖/4) := by
    unfold graphBallAreaExcess K
    rw [show ‖p‖/4/2 = ‖p‖/8 by ring]
  rw [heq] at he
  have hm := mul_le_mul_of_nonneg_left he (sq_nonneg (graphIterationScaleConstant B C/‖p‖))
  apply hs.trans
  convert! hm using 1 <;> dsimp [A] <;> ring


end SteklovLean.Realization.Finite


