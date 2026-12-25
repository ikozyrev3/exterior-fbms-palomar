module

public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import SteklovLean.Realization.Finite.GraphLinearizedBilinear

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set MeasureTheory
open scoped Topology ContDiff ENNReal NNReal
namespace SteklovLean.Realization.Finite

/-- The actual real functional equals inner product with its coordinate gradient. -/
theorem complexFunctional_eq_inner_gradient (D : ℂ →L[ℝ] ℝ) :
    D = innerSL ℝ (⟨D 1, D Complex.I⟩ : ℂ) := by
  ext v
  rw [complexLinearMap_coordinate_value D v]
  simp only [innerSL_apply_apply, complex_real_inner_cartesian]
  ring

theorem graphHorizontalGradient_norm (u : ℂ → ℝ) (z : ℂ) :
    ‖graphHorizontalGradient u z‖ = ‖fderiv ℝ u z‖ := by
  rw [complexFunctional_eq_inner_gradient (fderiv ℝ u z), innerSL_apply_norm]
  rfl

theorem graphHorizontalGradient_norm_sq (u : ℂ → ℝ) (z : ℂ) :
    ‖fderiv ℝ u z‖^2 = (fderiv ℝ u z 1)^2+(fderiv ℝ u z Complex.I)^2 := by
  rw [← graphHorizontalGradient_norm, ← Complex.normSq_eq_norm_sq]
  simp [graphHorizontalGradient, Complex.normSq_apply, pow_two]

/-- Plane L4 Sobolev inequality with actual Lebesgue measure. The constant
is fixed by the plane, independently of the function and support set. -/
theorem graphPlane_sobolev_L4 {φ : ℂ → ℝ} {K : Set ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hsupp : tsupport φ ⊆ K) :
    eLpNorm φ 4 (volume : Measure ℂ) ≤
      (SNormLESNormFDerivOfEqConst ℝ (volume : Measure ℂ) (4/3) : ℝ≥0∞) *
        eLpNorm (fderiv ℝ φ) 2 (volume : Measure ℂ) *
          ((volume : Measure ℂ) K) ^ (1/4 : ℝ) := by
  have hS := eLpNorm_le_eLpNorm_fderiv_of_eq (volume : Measure ℂ)
    (hφ.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) from by simp)) hc
    (p := (4/3 : ℝ≥0)) (p' := 4) (by norm_num [le_div_iff₀])
    (by simp [Complex.finrank_real_complex]) (by norm_num [Complex.finrank_real_complex])
  have hds : Function.support (fderiv ℝ φ) ⊆ K :=
    (support_fderiv_subset ℝ).trans hsupp
  have hmeas : AEStronglyMeasurable (fderiv ℝ φ) volume :=
    ((hφ.fderiv_right (m := ∞) (by simp)).continuous).aestronglyMeasurable
  have hD := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (μ := (volume : Measure ℂ).restrict K) (f := fderiv ℝ φ)
    (p := (4/3 : ℝ≥0∞)) (q := 2) (by
      apply (ENNReal.div_le_iff (by norm_num) (by norm_num)).2
      norm_num)
    ((hφ.fderiv_right (m := ∞) (by simp)).continuous.aestronglyMeasurable)
  have hd0 : eLpNorm (fderiv ℝ φ) (4/3) ((volume : Measure ℂ).restrict K) =
      eLpNorm (fderiv ℝ φ) (4/3) volume := by
    rw [eLpNorm_restrict_eq_of_support_subset (f := fderiv ℝ φ) hmeas hds]
  have hd2 : eLpNorm (fderiv ℝ φ) 2 ((volume : Measure ℂ).restrict K) =
      eLpNorm (fderiv ℝ φ) 2 volume := by
    rw [eLpNorm_restrict_eq_of_support_subset (f := fderiv ℝ φ) hmeas hds]
  rw [hd0, hd2] at hD
  norm_num [Measure.restrict_apply, MeasurableSet.univ] at hD
  calc
    eLpNorm φ 4 volume ≤
        (SNormLESNormFDerivOfEqConst ℝ (volume : Measure ℂ) (4/3) : ℝ≥0∞) *
          eLpNorm (fderiv ℝ φ) (4/3) volume := by simpa using! hS
    _ ≤ _ := by
      calc
        _ ≤ (SNormLESNormFDerivOfEqConst ℝ (volume : Measure ℂ) (4/3) : ℝ≥0∞) *
          (eLpNorm (fderiv ℝ φ) 2 volume * (volume K) ^ (1/4 : ℝ)) :=
            mul_le_mul_right hD _
        _ = _ := by rw [mul_assoc]

/-- The product derivative identity holds globally because the actual
cutoff and its derivative vanish outside its topological support. -/
theorem graphCutoff_fderiv {u η : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hu : ContDiffOn ℝ ∞ u s) (hη : ContDiff ℝ ∞ η)
    (hsupp : tsupport η ⊆ s) (z : ℂ) :
    fderiv ℝ (fun w ↦ η w*u w) z = η z • fderiv ℝ u z + u z • fderiv ℝ η z := by
  by_cases hz : z ∈ tsupport η
  · exact fderiv_fun_mul (hη.differentiable (by simp) z)
      ((hu.contDiffAt (hs.mem_nhds (hsupp hz))).differentiableAt (by simp))
  · have hzero : η z = 0 := by by_contra hh; exact hz (subset_tsupport η hh)
    have ht : z ∉ tsupport (fun w ↦ η w*u w) :=
      fun h ↦ hz (tsupport_mul_subset_left h)
    rw [fderiv_of_notMem_tsupport ℝ ht, fderiv_of_notMem_tsupport ℝ hz, hzero]
    simp

theorem graphCutoff_fderiv_norm_le {u η : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hu : ContDiffOn ℝ ∞ u s) (hη : ContDiff ℝ ∞ η)
    (hsupp : tsupport η ⊆ s) (z : ℂ) :
    ‖fderiv ℝ (fun w ↦ η w*u w) z‖ ≤
      |η z| * ‖fderiv ℝ u z‖ + |u z| * ‖fderiv ℝ η z‖ := by
  rw [graphCutoff_fderiv hs hu hη hsupp]
  exact (norm_add_le _ _).trans (by simp [norm_smul, Real.norm_eq_abs])


end SteklovLean.Realization.Finite


