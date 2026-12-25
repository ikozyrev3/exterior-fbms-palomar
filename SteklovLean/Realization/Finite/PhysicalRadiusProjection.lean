module

public import SteklovLean.Realization.Finite.AnnulusNormalCurvature

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
open Set Manifold
open scoped Manifold
open scoped RealInnerProductSpace ContDiff
namespace SteklovLean.Realization.Finite
open MazetMendesParametrization (Ambient)

/-- The tangent plane spanned by the two ACTUAL coordinate derivatives
of the original annulus immersion (the derivative identities are proved
in AnnulusMetric). -/
def physicalRadiusTangentPlane (c t theta : ℝ) : Submodule ℝ Ambient :=
  Submodule.span ℝ ({annulusTimeVector c t theta, annulusAngleVector c t theta} : Set Ambient)

/-- Genuine orthogonal projection onto the original coordinate tangent plane. -/
def physicalRadiusProjection (c t theta : ℝ) : Ambient →L[ℝ] Ambient :=
  (physicalRadiusTangentPlane c t theta).starProjection

/-- The source physical radius: norm of the orthogonal projection of the
ACTUAL spatial displacement X(p+h)-X(p), for arbitrary original pole angle. -/
def annulusPhysicalPoleRadius (c t theta : ℝ) (h : ℝ × ℝ) : ℝ :=
  ‖physicalRadiusProjection c t theta
    (annulusPosition c (t + h.1) (theta + h.2) - annulusPosition c t theta)‖

/-- Exact coordinate formula for the genuine orthogonal projector, using
the PROVED original conformal metric and nonzero conformal factor. -/
theorem physicalRadiusProjection_eq {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (t theta : ℝ) (z : Ambient) :
    physicalRadiusProjection c t theta z =
      (inner ℝ z (annulusTimeVector c t theta) / annulusRadius c t ^ 2) • annulusTimeVector c t theta +
      (inner ℝ z (annulusAngleVector c t theta) / annulusRadius c t ^ 2) • annulusAngleVector c t theta := by
  have hR : annulusRadius c t ^ 2 ≠ 0 := pow_ne_zero 2 (annulusRadius_pos hc hc1 t).ne'
  have hT := annulus_time_metric hc hc1 t theta
  have hA := annulus_angle_metric hc hc1 t theta
  have hTA := annulus_metric_orthogonal hc hc1 t theta
  have hAT : inner ℝ (annulusAngleVector c t theta) (annulusTimeVector c t theta) = 0 := by
    rw [real_inner_comm, hTA]
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl
      · simp only [inner_sub_left, inner_add_left, real_inner_smul_left, hT, hAT, mul_zero, add_zero]
        rw [div_mul_cancel₀ _ hR, sub_self]
      · simp only [inner_sub_left, inner_add_left, real_inner_smul_left, hTA, hA, mul_zero, zero_add]
        rw [div_mul_cancel₀ _ hR, sub_self]
    | zero => simp
    | add u v hu hv ihu ihv => rw [inner_add_right, ihu, ihv, add_zero]
    | smul a u hu ihu => rw [real_inner_smul_right, ihu, mul_zero]

/-- Exact squared norm of the ACTUAL projected vector, not a proposed
surrogate radius. The denominator is the original conformal factor squared. -/
theorem physicalRadiusProjection_norm_sq {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (t theta : ℝ) (z : Ambient) :
    ‖physicalRadiusProjection c t theta z‖ ^ 2 =
      ((inner ℝ z (annulusTimeVector c t theta)) ^ 2 +
        (inner ℝ z (annulusAngleVector c t theta)) ^ 2) / annulusRadius c t ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, physicalRadiusProjection_eq hc hc1]
  have hR : annulusRadius c t ^ 2 ≠ 0 := pow_ne_zero 2 (annulusRadius_pos hc hc1 t).ne'
  have hAT : inner ℝ (annulusAngleVector c t theta) (annulusTimeVector c t theta) = 0 := by
    rw [real_inner_comm]
    exact annulus_metric_orthogonal hc hc1 t theta
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    annulus_time_metric hc hc1, annulus_angle_metric hc hc1, annulus_metric_orthogonal hc hc1, hAT]
  field_simp [(annulusRadius_pos hc hc1 t).ne']
  ring

/-- Exact time-tangent coordinate of the original spatial displacement. -/
theorem annulusDisplacement_inner_time (c t theta : ℝ) (h : ℝ × ℝ) :
    inner ℝ (annulusPosition c (t + h.1) (theta + h.2) - annulusPosition c t theta)
      (annulusTimeVector c t theta) = neckScale c ^ 2 *
        (Real.sinh t * (Real.cosh (t + h.1) * Real.cos h.2 - Real.cosh t) + h.1) := by
  have hcos : Real.cos (theta + h.2) * Real.cos theta +
      Real.sin (theta + h.2) * Real.sin theta = Real.cos h.2 := by
    rw [← Real.cos_sub]
    congr 1
    ring
  have hunit := Real.cos_sq_add_sin_sq theta
  simp only [inner_sub_left, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp [annulusPosition, annulusCoordinates, annulusTimeVector, annulusRadius, annulusHeight]
  linear_combination neckScale c ^ 2 * Real.sinh t * Real.cosh (t + h.1) * hcos -
    neckScale c ^ 2 * Real.sinh t * Real.cosh t * hunit

/-- Exact angular-tangent coordinate of the original spatial displacement. -/
theorem annulusDisplacement_inner_angle (c t theta : ℝ) (h : ℝ × ℝ) :
    inner ℝ (annulusPosition c (t + h.1) (theta + h.2) - annulusPosition c t theta)
      (annulusAngleVector c t theta) = neckScale c ^ 2 * Real.cosh t *
        Real.cosh (t + h.1) * Real.sin h.2 := by
  have hsin : Real.sin (theta + h.2) * Real.cos theta -
      Real.cos (theta + h.2) * Real.sin theta = Real.sin h.2 := by
    rw [← Real.sin_sub]
    congr 1
    ring
  simp only [inner_sub_left, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp [annulusPosition, annulusCoordinates, annulusAngleVector, annulusRadius, annulusHeight]
  linear_combination neckScale c ^ 2 * Real.cosh t * Real.cosh (t + h.1) * hsin


/-- Exact source physical-radius square in original coordinates. -/
theorem annulusPhysicalPoleRadius_sq {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (t theta : ℝ) (h : ℝ × ℝ) :
    annulusPhysicalPoleRadius c t theta h ^ 2 = neckScale c ^ 2 / Real.cosh t ^ 2 *
      ((Real.sinh t * (Real.cosh (t + h.1) * Real.cos h.2 - Real.cosh t) + h.1) ^ 2 +
        (Real.cosh t * Real.cosh (t + h.1) * Real.sin h.2) ^ 2) := by
  unfold annulusPhysicalPoleRadius
  rw [physicalRadiusProjection_norm_sq hc hc1, annulusDisplacement_inner_time,
    annulusDisplacement_inner_angle]
  unfold annulusRadius
  field_simp [(neckScale_pos hc hc1).ne', (Real.cosh_pos t).ne']


/-- Exact projected coordinate components after dividing by the original
conformal factor, in the orthogonal unit time/angle frame at the pole. -/
def physicalRadiusNormalizedCoordinates (t : ℝ) (h : ℝ × ℝ) : ℝ × ℝ :=
  (Real.tanh t * ((Real.cosh h.1 + Real.tanh t * Real.sinh h.1) * Real.cos h.2 - 1) +
      h.1 / Real.cosh t ^ 2,
    (Real.cosh h.1 + Real.tanh t * Real.sinh h.1) * Real.sin h.2)

/-- Exact nonlinear coordinate identity for the ACTUAL physical radius.
This precedes the asymptotic estimate: no remainder or source expansion
is assumed as part of the radius definition. -/
theorem annulusPhysicalPoleRadius_sq_normalized {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (t theta : ℝ) (h : ℝ × ℝ) :
    annulusPhysicalPoleRadius c t theta h ^ 2 = annulusRadius c t ^ 2 *
      ((physicalRadiusNormalizedCoordinates t h).1 ^ 2 +
        (physicalRadiusNormalizedCoordinates t h).2 ^ 2) := by
  rw [annulusPhysicalPoleRadius_sq hc hc1]
  unfold physicalRadiusNormalizedCoordinates annulusRadius
  rw [Real.cosh_add, Real.tanh_eq_sinh_div_cosh]
  field_simp [(Real.cosh_pos t).ne']

theorem physicalRadiusNormalizedCoordinates_zero (t : ℝ) :
    physicalRadiusNormalizedCoordinates t (0, 0) = (0, 0) := by
  simp [physicalRadiusNormalizedCoordinates]

/-- Smoothness of the ACTUAL normalized projected coordinates. It does
not assert smoothness of their norm at zero, which is singular. -/
theorem physicalRadiusNormalizedCoordinates_contDiff (t : ℝ) :
    ContDiff ℝ ∞ (physicalRadiusNormalizedCoordinates t) := by
  unfold physicalRadiusNormalizedCoordinates
  fun_prop

end SteklovLean.Realization.Finite


