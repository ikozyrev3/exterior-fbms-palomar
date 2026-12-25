module

public import SteklovLean.Realization.Finite.AnnulusCoordinates

@[expose] public section

/-! Induced metric and boundary conormal of the literal article map
(`lem:annulus`, source lines 352–365), on the real angular cover. -/
noncomputable section
namespace SteklovLean.Realization.Finite
open MazetMendesParametrization (Ambient)

def annulusPosition (c t θ : ℝ) : Ambient := WithLp.toLp 2 (annulusCoordinates c t θ)
def annulusTimeVector (c t θ : ℝ) : Ambient := WithLp.toLp 2
  ![neckScale c * Real.sinh t * Real.cos θ,
    neckScale c * Real.sinh t * Real.sin θ, neckScale c]
def annulusAngleVector (c t θ : ℝ) : Ambient := WithLp.toLp 2
  ![-annulusRadius c t * Real.sin θ, annulusRadius c t * Real.cos θ, 0]

theorem annulusRadius_derivative (c t : ℝ) :
    HasDerivAt (annulusRadius c) (neckScale c * Real.sinh t) t :=
  (Real.hasDerivAt_cosh t).const_mul _

theorem annulusHeight_derivative (c t : ℝ) :
    HasDerivAt (annulusHeight c) (neckScale c) t := by
  have h := (((hasDerivAt_id t).sub_const (Real.artanh c)).const_mul (neckScale c)).const_add
    (Real.sqrt (1 - c ^ 2))
  change HasDerivAt (fun x => Real.sqrt (1 - c ^ 2) +
    neckScale c * (x - Real.artanh c)) _ t
  simpa [add_comm] using h

theorem annulus_time_derivative (c t θ : ℝ) :
    HasDerivAt (fun u => annulusPosition c u θ) (annulusTimeVector c t θ) t := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact (annulusRadius_derivative c t).mul_const _
  · exact (annulusRadius_derivative c t).mul_const _
  · exact annulusHeight_derivative c t

theorem annulus_angle_derivative (c t θ : ℝ) :
    HasDerivAt (fun u => annulusPosition c t u) (annulusAngleVector c t θ) θ := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · convert (Real.hasDerivAt_cos θ).const_mul (annulusRadius c t) using 1 <;>
      first | rfl | simp
  · exact (Real.hasDerivAt_sin θ).const_mul _
  · exact hasDerivAt_const θ _

theorem annulusVelocity_shift {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (u : ℝ) :
    neckScale c * Real.sinh (u + Real.artanh c) =
      MazetMendesProfiles.radialVelocity (Real.arccos c) u := by
  have hmem : c ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, hc1⟩
  have hs : Real.sqrt (1 - c ^ 2) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 (by nlinarith))
  rw [neckScale, Real.sinh_add, Real.cosh_artanh hmem, Real.sinh_artanh hmem,
    MazetMendesProfiles.radialVelocity, Real.cos_arccos (by linarith) hc1.le]
  field_simp

theorem annulusTimeVector_shift {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (u θ : ℝ) :
    annulusTimeVector c (u + Real.artanh c) θ =
      MazetMendesParametrization.timeVector (Real.arccos c) u θ := by
  unfold annulusTimeVector MazetMendesParametrization.timeVector
    MazetMendesParametrization.timeCoordinates
  rw [annulusVelocity_shift hc hc1, neckScale_eq_inherited hc hc1]

theorem annulusAngleVector_shift {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (u θ : ℝ) :
    annulusAngleVector c (u + Real.artanh c) θ =
      MazetMendesParametrization.angleVector (Real.arccos c) u θ := by
  unfold annulusAngleVector MazetMendesParametrization.angleVector
    MazetMendesParametrization.angleCoordinates
  rw [annulusRadius_shift hc hc1]

theorem annulus_time_metric {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (t θ : ℝ) :
    inner ℝ (annulusTimeVector c t θ) (annulusTimeVector c t θ) =
      annulusRadius c t ^ 2 := by
  obtain ⟨u, rfl⟩ : ∃ u, t = u + Real.artanh c := ⟨t - Real.artanh c, by ring⟩
  rw [annulusTimeVector_shift hc hc1, annulusRadius_shift hc hc1]
  exact MazetMendesParametrization.time_metric _ _ _

theorem annulus_angle_metric {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (t θ : ℝ) :
    inner ℝ (annulusAngleVector c t θ) (annulusAngleVector c t θ) =
      annulusRadius c t ^ 2 := by
  obtain ⟨u, rfl⟩ : ∃ u, t = u + Real.artanh c := ⟨t - Real.artanh c, by ring⟩
  rw [annulusAngleVector_shift hc hc1, annulusRadius_shift hc hc1]
  exact MazetMendesParametrization.angle_metric _ _ _

theorem annulus_metric_orthogonal {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (t θ : ℝ) :
    inner ℝ (annulusTimeVector c t θ) (annulusAngleVector c t θ) = 0 := by
  obtain ⟨u, rfl⟩ : ∃ u, t = u + Real.artanh c := ⟨t - Real.artanh c, by ring⟩
  rw [annulusTimeVector_shift hc hc1, annulusAngleVector_shift hc hc1]
  exact MazetMendesParametrization.orthogonal _ _ _

theorem annulus_boundary_conormal {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (θ : ℝ) :
    (-c⁻¹) • annulusTimeVector c (Real.artanh c) θ =
      -annulusPosition c (Real.artanh c) θ := by
  have hv := annulusTimeVector_shift hc hc1 0 θ
  have hp := annulusPosition_shift hc hc1 0 θ
  simp only [zero_add] at hv hp
  rw [hv]
  change _ = -WithLp.toLp 2 (annulusCoordinates c (Real.artanh c) θ)
  rw [hp]
  have h := MazetMendesParametrization.boundary_outward_vector
    (Real.arccos_nonneg c) (Real.arccos_lt_pi_div_two.mpr hc) θ
  simpa [Real.cos_arccos (show -1 ≤ c by linarith) hc1.le] using h

theorem annulus_boundary_norm_sq {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (θ : ℝ) :
    inner ℝ (annulusPosition c (Real.artanh c) θ)
      (annulusPosition c (Real.artanh c) θ) = 1 := by
  have hp := annulusPosition_shift hc hc1 0 θ
  simp only [zero_add] at hp
  change inner ℝ (WithLp.toLp 2 (annulusCoordinates c (Real.artanh c) θ))
    (WithLp.toLp 2 (annulusCoordinates c (Real.artanh c) θ)) = 1
  rw [hp]
  exact MazetMendesParametrization.boundary_norm_sq _ _


end SteklovLean.Realization.Finite


