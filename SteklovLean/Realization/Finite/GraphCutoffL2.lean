module

public import SteklovLean.Realization.Finite.GraphDerivativePowers
public import SteklovLean.Realization.Finite.GraphPlaneSobolev

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

def graphCutoffEuclideanError (u η : ℂ → ℝ) (z : ℂ) : ℝ :=
  (u z)^2*‖fderiv ℝ η z‖^2

theorem graphCutoff_fderiv_sq_le {u η : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hu : ContDiffOn ℝ ∞ u s) (hη : ContDiff ℝ ∞ η)
    (hsupp : tsupport η ⊆ s) (z : ℂ) :
    ‖fderiv ℝ (fun w ↦ η w*u w) z‖^2 ≤
      2*(η z)^2*‖fderiv ℝ u z‖^2+2*graphCutoffEuclideanError u η z := by
  have hh := graphCutoff_fderiv_norm_le hs hu hη hsupp z
  calc
    _ ≤ (|η z| * ‖fderiv ℝ u z‖ + |u z| * ‖fderiv ℝ η z‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) hh 2
    _ ≤ 2*(|η z| * ‖fderiv ℝ u z‖)^2+2*(|u z| * ‖fderiv ℝ η z‖)^2 := by
      nlinarith [sq_nonneg (|η z| * ‖fderiv ℝ u z‖ - |u z| * ‖fderiv ℝ η z‖)]
    _ = _ := by simp [mul_pow, sq_abs, graphCutoffEuclideanError, mul_assoc]

theorem graphCutoffEuclideanError_integrable {u η : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hu : ContDiffOn ℝ ∞ u s) (hη : ContDiff ℝ ∞ η)
    (hc : HasCompactSupport η) (hsupp : tsupport η ⊆ s) :
    Integrable (graphCutoffEuclideanError u η) := by
  have hd := (hη.fderiv_right (m := ∞) (by simp)).continuous.norm.pow 2
  apply locallyContinuous_integrable_of_support_subset
    ((hu.continuousOn.pow 2).mul hd.continuousOn) hc hsupp
  intro z hz
  by_contra hn
  exact hz (by simp [graphCutoffEuclideanError, fderiv_of_notMem_tsupport ℝ hn])

theorem graphCutoff_fderiv_sq_integrable {u η : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hu : ContDiffOn ℝ ∞ u s) (hη : ContDiff ℝ ∞ η)
    (hc : HasCompactSupport η) (hsupp : tsupport η ⊆ s) :
    Integrable (fun z ↦ ‖fderiv ℝ (fun w ↦ η w*u w) z‖^2) := by
  have ht := compactCutoff_mul_contDiff hs hu hη hsupp
  apply locallyContinuous_integrable_of_support_subset
    ((ht.fderiv_right (m := ∞) (by simp)).continuous.norm.pow 2).continuousOn hc (subset_univ _)
  intro z hz
  by_contra hn
  have hh : z ∉ tsupport (fun w ↦ η w*u w) := fun h ↦ hn (tsupport_mul_subset_left h)
  exact hz (by simp [fderiv_of_notMem_tsupport ℝ hh])

theorem heightGraphLinearizedBilinear_diag_le_norm_sq (f : ℂ → ℝ) (z v : ℂ) :
    heightGraphLinearizedBilinear f z v v ≤ ‖v‖^2 := by
  rw [heightGraphLinearizedBilinear_diag]
  apply (heightGraphLinearizedQuadratic_upper f z v).trans
  have hh := div_le_self (show 0 ≤ v.re^2+v.im^2 from by positivity)
    (heightGraphAreaDensity_ge_one f z)
  have hv : v.re^2+v.im^2 = ‖v‖^2 := by
    calc
      _ = Complex.normSq v := by simp [Complex.normSq_apply, pow_two]
      _ = _ := Complex.normSq_eq_norm_sq v
  simpa only [hv] using hh

theorem graphPowerError_le_euclidean (f u η : ℂ → ℝ) (k : ℕ) (z : ℂ) :
    graphPowerError f u η k z ≤ graphCutoffEuclideanError (fun w ↦ u w^(k+1)) η z := by
  have hp : 0 ≤ u z^(2*k+2) := by
    rw [show 2*k+2 = 2*(k+1) by omega, pow_mul]
    exact pow_nonneg (sq_nonneg _) _
  have hh := mul_le_mul_of_nonneg_left
    (heightGraphLinearizedBilinear_diag_le_norm_sq f z (graphHorizontalGradient η z)) hp
  rw [graphHorizontalGradient_norm] at hh
  convert! hh using 1 <;>
    simp [graphPowerError, graphCutoffEuclideanError, pow_add, pow_mul] <;> ring <;> simp

/-- Conversion to Euclidean cutoff energy retains the ACTUAL ellipticity
constant on the cutoff support. -/
theorem graphCutoff_L2_from_energy {f u η : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) (hu : ContDiffOn ℝ ∞ u s)
    (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) (hsupp : tsupport η ⊆ s)
    (B : ℝ) (hB : 1 ≤ B)
    (hEll : ∀ z ∈ tsupport η, ∀ v : ℂ,
      (v.re^2+v.im^2)/B^3 ≤ heightGraphLinearizedQuadratic f z v) :
    (∫ z, ‖fderiv ℝ (fun w ↦ η w*u w) z‖^2) ≤
      2*B^3*(∫ z, graphDerivativeCutoffEnergy f u η z) +
        2*(∫ z, graphCutoffEuclideanError u η z) := by
  have hB3 : 0 < B^3 := pow_pos (by linarith) 3
  have hpoint (z : ℂ) :
      (η z)^2*‖fderiv ℝ u z‖^2 ≤ B^3*graphDerivativeCutoffEnergy f u η z := by
    by_cases hz : z ∈ tsupport η
    · have hh := hEll z hz (graphHorizontalGradient u z)
      have hn : (graphHorizontalGradient u z).re^2+(graphHorizontalGradient u z).im^2 =
          ‖fderiv ℝ u z‖^2 := (graphHorizontalGradient_norm_sq u z).symm
      rw [hn, ← heightGraphLinearizedBilinear_diag] at hh
      have hm := mul_le_mul_of_nonneg_left ((div_le_iff₀ hB3).mp hh) (sq_nonneg (η z))
      convert! hm using 1 <;> simp only [graphDerivativeCutoffEnergy] <;> ring
    · have hh : η z = 0 := by by_contra hn; exact hz (subset_tsupport η hn)
      simp [hh, graphDerivativeCutoffEnergy]
  obtain ⟨hE, _, _⟩ := graphDerivativeCutoffs_integrable hs hf hu hη hc hsupp 0
  have hR := graphCutoffEuclideanError_integrable hs hu hη hc hsupp
  have hi := integral_mono (graphCutoff_fderiv_sq_integrable hs hu hη hc hsupp)
    ((hE.const_mul (2*B^3)).add (hR.const_mul 2)) (fun z ↦ by
      dsimp only [Pi.add_apply]
      have hh := graphCutoff_fderiv_sq_le hs hu hη hsupp z
      have hp := hpoint z
      linarith)
  simp only [Pi.add_apply] at hi
  rw [integral_add (hE.const_mul _) (hR.const_mul _), integral_const_mul, integral_const_mul] at hi
  exact hi

open Bundle Manifold
open scoped Manifold
open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionPullbackMetric
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (F : C2Immersion 3 (M := M) (𝓡∂ 2))


end SteklovLean.Realization.Finite


