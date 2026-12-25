module

public import SteklovLean.Realization.Finite.GraphCutoffL2

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Topology ContDiff ENNReal NNReal
namespace SteklovLean.Realization.Finite

/-- Exact conversion of an integrable squared norm to the actual L2 norm. -/
theorem plane_eLpNorm_two_sq_eq_integral
    {E : Type*} [NormedAddCommGroup E] (a : ℂ → E)
    (hmeas : AEStronglyMeasurable a volume)
    (ha : Integrable (fun z ↦ ‖a z‖^2)) :
    (eLpNorm a 2 volume)^2 = ENNReal.ofReal (∫ z, ‖a z‖^2) := by
  have hh := eLpNorm_nnreal_pow_eq_lintegral (f := a) (μ := (volume : Measure ℂ))
    (p := (2 : ℝ≥0)) (by norm_num)
  have he : (eLpNorm a 2 volume)^2 = ∫⁻ z, ‖a z‖ₑ^2 := by
    simpa using! hh hmeas
  rw [he, ofReal_integral_eq_lintegral_ofReal ha
    (Filter.Eventually.of_forall (fun z ↦ sq_nonneg ‖a z‖))]
  apply lintegral_congr
  intro z
  simp [ENNReal.ofReal_pow, ofReal_norm]

/-- The plane Sobolev estimate in squared-integral form, ready for the
actual cutoff energy inequality; no norm conversion is an assumption. -/
theorem graphPlane_sobolev_L4_squared {φ : ℂ → ℝ} {K : Set ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hsupp : tsupport φ ⊆ K)
    (hi : Integrable (fun z ↦ ‖fderiv ℝ φ z‖^2)) :
    (eLpNorm φ 4 volume)^2 ≤
      (SNormLESNormFDerivOfEqConst ℝ (volume : Measure ℂ) (4/3) : ℝ≥0∞)^2 *
        (volume K)^(1/2 : ℝ) * ENNReal.ofReal (∫ z, ‖fderiv ℝ φ z‖^2) := by
  have hh := pow_le_pow_left₀ (show (0 : ℝ≥0∞) ≤ eLpNorm φ 4 volume from bot_le) (graphPlane_sobolev_L4 hφ hc hsupp) 2
  have hv : ((volume K)^(1/4 : ℝ))^2 = (volume K)^(1/2 : ℝ) := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hmeas : AEStronglyMeasurable (fderiv ℝ φ) volume :=
    (hφ.continuous_fderiv (by norm_num)).aestronglyMeasurable
  rw [mul_pow, mul_pow, hv,
    plane_eLpNorm_two_sq_eq_integral (fderiv ℝ φ) hmeas hi] at hh
  simpa only [mul_assoc, mul_comm, mul_left_comm] using! hh

/-- An ordinary cutoff derivative bound controls the actual error integral.
All integrability is derived on the original compact region. -/
theorem graphCutoffEuclideanError_integral_le {u η : ℂ → ℝ} {s K : Set ℂ}
    (hs : IsOpen s) (hu : ContDiffOn ℝ ∞ u s) (hη : ContDiff ℝ ∞ η)
    (hc : HasCompactSupport η) (hηK : tsupport η ⊆ K) (hK : IsCompact K) (hKs : K ⊆ s)
    (L : ℝ) (hL : 0 ≤ L) (hbound : ∀ z ∈ K, ‖fderiv ℝ η z‖ ≤ L) :
    (∫ z, graphCutoffEuclideanError u η z) ≤ L^2*(∫ z in K, (u z)^2) := by
  have hR := graphCutoffEuclideanError_integrable hs hu hη hc (hηK.trans hKs)
  have hi : Integrable (K.indicator (fun z ↦ L^2*(u z)^2)) := by
    apply IntegrableOn.integrable_indicator _ hK.measurableSet
    exact (((continuousOn_const (c := L^2)).mul (hu.continuousOn.pow 2)).mono hKs).integrableOn_compact hK
  have hh := integral_mono hR hi (fun z ↦ by
    by_cases hz : z ∈ K
    · rw [indicator_of_mem hz]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hbound z hz) 2) (sq_nonneg (u z)) |>.trans
          (le_of_eq (by ring))
    · have hn : z ∉ tsupport η := fun h ↦ hz (hηK h)
      rw [indicator_of_notMem hz]
      simp [graphCutoffEuclideanError, fderiv_of_notMem_tsupport ℝ hn])
  rw [integral_indicator hK.measurableSet, integral_const_mul] at hh
  exact hh

open Bundle Manifold
open scoped Manifold
open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionPullbackMetric
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (F : C2Immersion 3 (M := M) (𝓡∂ 2))


end SteklovLean.Realization.Finite


