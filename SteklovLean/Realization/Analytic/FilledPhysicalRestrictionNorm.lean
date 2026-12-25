module

public import SteklovLean.Realization.Analytic.FilledPhysicalCoordinateSource
public import SteklovLean.Realization.Analytic.Holder.CutoffRestrictionNorm

@[expose] public section

/-! Separate local supremum and Holder bounds under the actual physical
coordinate map, restricted to its literal image in the cylinder. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set

theorem filledPhysicalCoordinateSource_restriction_bounds (d : ℝ) {k r : ℝ}
    (hk : 0<k) (hr : 0≤r) (base : ℝ×ℝ) {α : ℝ≥0} (n : ℕ)
    (Z : Set (filledDoublingComplexEndDomain d k base))
    (q : Source (FilledCylinder (filledDoublingA d)) α) :
    let D := filledDoublingPhysicalEndCylinderMap d k base '' Z
    let Q := sourceRestriction Z (filledPhysicalCoordinateSource d hk base n q)
    r^n*‖values Q‖≤(r/k)^n*‖values (sourceRestriction D q)‖ ∧
    r^n*r^(α : ℝ)*‖quotient Q‖≤
      (r/k)^n*(r/k)^(α : ℝ)*‖quotient (sourceRestriction D q)‖ := by
  let D := filledDoublingPhysicalEndCylinderMap d k base '' Z
  let φ : C(Z,D) :=
    ⟨fun z => ⟨filledDoublingPhysicalEndCylinderMap d k base z.val,⟨z.val,z.property,rfl⟩⟩,
      ((continuous_filledDoublingPhysicalEndCylinderMap d k base).comp continuous_subtype_val).subtype_mk _⟩
  have hφ : LipschitzWith ⟨k⁻¹,(inv_pos.mpr hk).le⟩ φ := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact (lipschitz_filledDoublingPhysicalEndCylinderMap d hk base).dist_le_mul x.val y.val
  let f := lipschitzSourcePullback φ hφ (sourceRestriction D q)
  have he : sourceRestriction Z (filledPhysicalCoordinateSource d hk base n q)=(k^n)⁻¹ • f := by
    apply source_ext
    intro z
    rfl
  have hv := norm_values_lipschitzSourcePullback_le φ hφ (sourceRestriction D q)
  have hq := norm_quotient_lipschitzSourcePullback_le φ hφ (sourceRestriction D q)
  change ‖values f‖≤_ at hv
  change ‖quotient f‖≤k⁻¹^(α : ℝ)*‖quotient (sourceRestriction D q)‖ at hq
  have hc : r^n*(k^n)⁻¹=(r/k)^n := by rw [div_pow]; ring
  have hpow : r^(α : ℝ)*k⁻¹^(α : ℝ)=(r/k)^(α : ℝ) := by
    rw [div_eq_mul_inv,Real.mul_rpow hr (inv_pos.mpr hk).le]
  dsimp only
  rw [he]
  change r^n*‖(k^n)⁻¹ • values f‖≤_ ∧
    r^n*r^(α : ℝ)*‖(k^n)⁻¹ • quotient f‖≤_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (pow_pos hk n))]
  constructor
  · calc
      _ = (r/k)^n*‖values f‖ := by rw [← hc]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hv (pow_nonneg (div_nonneg hr hk.le) n)
  · calc
      _ = ((r/k)^n*r^(α : ℝ))*‖quotient f‖ := by rw [← hc]; ring
      _ ≤ ((r/k)^n*r^(α : ℝ))*(k⁻¹^(α : ℝ)*‖quotient (sourceRestriction D q)‖) :=
        mul_le_mul_of_nonneg_left hq (by positivity)
      _ = _ := by rw [← hpow]; ring

end Steklov.Realization.Analytic
