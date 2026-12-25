module

public import SteklovLean.Realization.Finite.ActualAnnulusChartDifferential

@[expose] public section

/-! Radial directions at the physical sphere in the inverse chart. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped RealInnerProductSpace ContDiff
namespace SteklovLean.Realization.Finite

/-- The inverse chart sends a radial vector on the sphere to the chart's
first coordinate axis. -/
theorem sphereChartInverse_fderiv_radial_transverse
    (X : ExteriorAmbient) (hX : ‖X‖^2 = 1) (hX' : X + sphereChartXAxis ≠ 0)
    (i : Fin 3) (hi : i ≠ 0) :
    ((fderiv ℝ sphereChartInverse X) X).ofLp i = 0 := by
  have hd : DifferentiableAt ℝ sphereChartInverse X :=
    (sphereChartInverse_contDiffAt_of_not_southPole X hX').differentiableAt (by simp)
  have hp : HasDerivAt (fun t : ℝ => t • X) X 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const X
  have hd' : HasFDerivAt sphereChartInverse (fderiv ℝ sphereChartInverse X)
      ((1 : ℝ) • X) := by simpa using hd.hasFDerivAt
  have hcomp := hd'.comp_hasDerivAt (1 : ℝ) hp
  have hi' := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 1 hcomp
  have heq : (fun t : ℝ => ((sphereChartInverse (t • X)).ofLp i)) =
      (fun t : ℝ => (2 / ‖t • X + sphereChartXAxis‖^2) * (2 * t * X.ofLp i)) := by
    funext t
    fin_cases i
    · exact (hi rfl).elim
    · change (sphereChartInverse (t • X)).ofLp 1 = _
      rw [sphereChartInverse_first_transverse_coord]
      simp only [PiLp.smul_apply, smul_eq_mul]
      change _ = (2 / ‖t • X + sphereChartXAxis‖^2) * (2 * t * X.ofLp 1)
      ring
    · change (sphereChartInverse (t • X)).ofLp 2 = _
      rw [sphereChartInverse_second_transverse_coord]
      simp only [PiLp.smul_apply, smul_eq_mul]
      change _ = (2 / ‖t • X + sphereChartXAxis‖^2) * (2 * t * X.ofLp 2)
      ring
  have hn : HasDerivAt (fun t : ℝ => ‖t • X + sphereChartXAxis‖^2)
      (2 * inner ℝ (X + sphereChartXAxis) X) 1 := by
    have hh := (hasStrictFDerivAt_norm_sq ((1 : ℝ) • X + sphereChartXAxis)).hasFDerivAt.comp_hasDerivAt 1
      (hp.add_const sphereChartXAxis)
    simpa only [Function.comp_def, one_smul, smul_apply, innerSL_apply_apply,
      nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul] using hh
  have hnorm : ‖X + sphereChartXAxis‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hX')
  have hden : HasDerivAt (fun t : ℝ => ‖t • X + sphereChartXAxis‖^2)
      (2 * inner ℝ (X + sphereChartXAxis) X) 1 := hn
  have hh := ((hasDerivAt_const (1 : ℝ) 2).div hden (by simpa using hnorm)).mul
    (((hasDerivAt_id (1 : ℝ)).const_mul 2).mul_const (X.ofLp i))
  have hzero : (0 * ‖(1 : ℝ) • X + sphereChartXAxis‖ ^ 2 -
      2 * (2 * inner ℝ (X + sphereChartXAxis) X)) / (‖(1 : ℝ) • X + sphereChartXAxis‖ ^ 2) ^ 2 *
        (2 * 1 * X.ofLp i) + (2 / ‖(1 : ℝ) • X + sphereChartXAxis‖ ^ 2) *
        (2 * 1 * X.ofLp i) = 0 := by
    have hsum : ‖X + sphereChartXAxis‖^2 = 2 * inner ℝ (X + sphereChartXAxis) X := by
      rw [norm_add_sq_real, inner_add_left, real_inner_self_eq_norm_sq,
        real_inner_comm sphereChartXAxis X, hX]
      have he : ‖sphereChartXAxis‖ = 1 := by simp [sphereChartXAxis]
      rw [he]
      ring
    simp only [one_smul, zero_mul]
    rw [← hsum]
    field_simp
    ring
  have hh' : HasDerivAt (fun t : ℝ => ((sphereChartInverse (t • X)).ofLp i)) 0 1 := by
    rw [heq]
    have hz := hh
    change HasDerivAt (fun t : ℝ => (2 / ‖t • X + sphereChartXAxis‖^2) * (2 * t * X.ofLp i)) _ 1 at hz
    apply hz.congr_deriv
    simpa only [Pi.mul_apply, Pi.div_apply, id_eq, mul_one, one_mul, zero_mul,
      one_smul, zero_add] using hzero
  have hcomp' : HasDerivAt (fun t : ℝ => (sphereChartInverse (t • X)).ofLp i)
      (((fderiv ℝ sphereChartInverse X) X).ofLp i) 1 := by
    simpa [Function.comp_def, PiLp.proj_apply] using hi'
  exact hcomp'.unique hh'

/-- On the unit sphere the radial direction becomes the positive chart
normal to the straight edge, with the exact conformal scale. -/
theorem sphereChartInverse_fderiv_radial_unit
    (X : ExteriorAmbient) (hX : ‖X‖^2 = 1) (hX' : X + sphereChartXAxis ≠ 0) :
    (fderiv ℝ sphereChartInverse X) X =
      (4 / ‖X + sphereChartXAxis‖^2) • sphereChartXAxis := by
  have hd : DifferentiableAt ℝ sphereChartInverse X :=
    (sphereChartInverse_contDiffAt_of_not_southPole X hX').differentiableAt (by simp)
  have hp : HasDerivAt (fun t : ℝ => t • X) X 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const X
  have hd' : HasFDerivAt sphereChartInverse (fderiv ℝ sphereChartInverse X)
      ((1 : ℝ) • X) := by simpa using hd.hasFDerivAt
  have hc := hd'.comp_hasDerivAt (1 : ℝ) hp
  have hn : HasDerivAt (fun t : ℝ => ‖t • X + sphereChartXAxis‖^2)
      (2 * inner ℝ (X + sphereChartXAxis) X) 1 := by
    have hh := (hasStrictFDerivAt_norm_sq ((1 : ℝ) • X + sphereChartXAxis)).hasFDerivAt.comp_hasDerivAt 1
      (hp.add_const sphereChartXAxis)
    simpa only [Function.comp_def, one_smul, smul_apply, innerSL_apply_apply,
      nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul] using hh
  have hden : ‖X + sphereChartXAxis‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hX')
  have hnorm : HasDerivAt (fun t : ℝ => ‖t • X‖^2 - 1) 2 1 := by
    have hh := (hasStrictFDerivAt_norm_sq ((1 : ℝ) • X)).hasFDerivAt.comp_hasDerivAt 1 hp
    simpa only [Function.comp_def, one_smul, smul_apply, innerSL_apply_apply,
      nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, real_inner_self_eq_norm_sq, hX,
      mul_one] using hh.sub_const 1
  have ha := ((hasDerivAt_const (1 : ℝ) 2).div hn (by simpa using hden)).mul hnorm
  have ha' : HasDerivAt (fun t : ℝ => (sphereChartInverse (t • X)).ofLp 0)
      (4 / ‖X + sphereChartXAxis‖^2) 1 := by
    have he : (fun t : ℝ => (sphereChartInverse (t • X)).ofLp 0) =
        (fun t : ℝ => (2 / ‖t • X + sphereChartXAxis‖^2) * (‖t • X‖^2 - 1)) := by
      funext t
      exact sphereChartInverse_axis_coord _
    rw [he]
    have ha' : HasDerivAt
        (fun t : ℝ => (2 / ‖t • X + sphereChartXAxis‖^2) * (‖t • X‖^2 - 1)) _ 1 := ha
    apply ha'.congr_deriv
    simp [hX]
    ring
  have hc' := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt 1 hc
  have hc'' : HasDerivAt (fun t : ℝ => (sphereChartInverse (t • X)).ofLp 0)
      (((fderiv ℝ sphereChartInverse X) X).ofLp 0) 1 := by
    simpa only [Function.comp_def, PiLp.proj_apply] using hc'
  have h0 := hc''.unique ha'
  ext i
  by_cases hi : i = 0
  · subst i
    simpa [sphereChartXAxis] using h0
  · have hh := sphereChartInverse_fderiv_radial_transverse X hX hX' i hi
    simpa [sphereChartXAxis, PiLp.single_apply, hi] using hh

/-- At every regular boundary point of the marked chart the meridian
derivative is a positive multiple of the straight-edge normal. -/
theorem articleActualAnnulusChart_boundary_time_derivative
    {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (θ p φ : ℝ)
    (hX' : (articleAnnulusHalfCenterFrame c θ p).symm
      (annulusPosition c (Real.artanh c) φ) + sphereChartXAxis ≠ 0) :
    HasDerivAt (fun t => articleActualAnnulusChart c θ p t φ)
      ((c * (4 / ‖(articleAnnulusHalfCenterFrame c θ p).symm
        (annulusPosition c (Real.artanh c) φ) + sphereChartXAxis‖^2)) • sphereChartXAxis)
      (Real.artanh c) := by
  let L := articleAnnulusInverseFrameLinear c θ p
  let X := L (annulusPosition c (Real.artanh c) φ)
  have hX : ‖X‖^2 = 1 := by
    dsimp [X, L]
    rw [articleAnnulusInverseFrameLinear_apply, articleAnnulusHalfCenterFrame_symm_norm]
    rw [← real_inner_self_eq_norm_sq]
    exact annulus_boundary_norm_sq hc hc1 φ
  have hX'' : X + sphereChartXAxis ≠ 0 := hX'
  have hv : annulusTimeVector c (Real.artanh c) φ =
      c • annulusPosition c (Real.artanh c) φ := by
    have h := congrArg (fun Y : ExteriorAmbient => (-c) • Y) (annulus_boundary_conormal hc hc1 φ)
    simpa [smul_smul, ne_of_gt hc, neg_smul] using h
  have hD : HasFDerivAt sphereChartInverse (fderiv ℝ sphereChartInverse X) X :=
    ((sphereChartInverse_contDiffAt_of_not_southPole X hX'').differentiableAt
      (by simp)).hasFDerivAt
  have hp := L.hasFDerivAt.comp_hasDerivAt (Real.artanh c)
    (annulus_time_derivative c _ φ)
  have hh := hD.comp_hasDerivAt (Real.artanh c) hp
  change HasDerivAt (fun t => articleActualAnnulusChart c θ p t φ) _ _ at hh
  rw [hv, map_smul, map_smul, sphereChartInverse_fderiv_radial_unit X hX hX'',
    smul_smul] at hh
  simpa only [X, L, articleAnnulusInverseFrameLinear_apply] using hh

end SteklovLean.Realization.Finite


