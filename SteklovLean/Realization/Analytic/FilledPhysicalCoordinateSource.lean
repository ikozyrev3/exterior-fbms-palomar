module

public import SteklovLean.Realization.Analytic.FilledPhysicalEndCylinderMap
public import SteklovLean.Realization.Analytic.Holder.LipschitzSourcePullback

@[expose] public section

/-! Actual physical-centre pullback in the inherited Euclidean metric.
The inverse coordinate scale and derivative factors remain explicit. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set

theorem lipschitz_filledDoublingPhysicalEndCylinderMap (d : ℝ) {k : ℝ}
    (hk : 0<k) (base : ℝ×ℝ) :
    LipschitzWith ⟨k⁻¹,(inv_pos.mpr hk).le⟩ (filledDoublingPhysicalEndCylinderMap d k base) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Prod.dist_eq]
  apply max_le
  · change |(base.1+x.val.re/k)-(base.1+y.val.re/k)|≤k⁻¹*dist x y
    rw [show (base.1+x.val.re/k)-(base.1+y.val.re/k)=(x.val-y.val).re/k by simp only [Complex.sub_re]; ring,
      abs_div,abs_of_pos hk]
    have he := div_le_div_of_nonneg_right (Complex.abs_re_le_norm (x.val-y.val)) hk.le
    exact he.trans_eq (by rw [Subtype.dist_eq,dist_eq_norm]; ring)
  · change dist ((base.2+x.val.im/k : ℝ) : AddCircle (2*Real.pi))
      ((base.2+y.val.im/k : ℝ) : AddCircle (2*Real.pi))≤k⁻¹*dist x y
    have hc : dist ((base.2+x.val.im/k : ℝ) : AddCircle (2*Real.pi))
        ((base.2+y.val.im/k : ℝ) : AddCircle (2*Real.pi))≤
        |(base.2+x.val.im/k)-(base.2+y.val.im/k)| := by
      rw [dist_eq_norm,← AddCircle.coe_sub]
      exact QuotientAddGroup.norm_mk_le_norm
    apply hc.trans
    rw [show (base.2+x.val.im/k)-(base.2+y.val.im/k)=(x.val-y.val).im/k by simp only [Complex.sub_im]; ring,
      abs_div,abs_of_pos hk]
    have he := div_le_div_of_nonneg_right (Complex.abs_im_le_norm (x.val-y.val)) hk.le
    exact he.trans_eq (by rw [Subtype.dist_eq,dist_eq_norm]; ring)

def filledPhysicalCoordinateSource (d : ℝ) {k : ℝ} (hk : 0<k) (base : ℝ×ℝ)
    {α : ℝ≥0} (n : ℕ) (q : Source (FilledCylinder (filledDoublingA d)) α) :
    Source (filledDoublingComplexEndDomain d k base) α :=
  (k^n)⁻¹ • lipschitzSourcePullback
    ⟨filledDoublingPhysicalEndCylinderMap d k base,continuous_filledDoublingPhysicalEndCylinderMap d k base⟩
    (lipschitz_filledDoublingPhysicalEndCylinderMap d hk base) q

theorem filledPhysicalCoordinateSource_values (d : ℝ) {k : ℝ} (hk : 0<k) (base : ℝ×ℝ)
    {α : ℝ≥0} (n : ℕ) (q : Source (FilledCylinder (filledDoublingA d)) α)
    (z : filledDoublingComplexEndDomain d k base) :
    values (filledPhysicalCoordinateSource d hk base n q) z=
      (k^n)⁻¹*values q (filledDoublingPhysicalEndCylinderMap d k base z) := rfl


end Steklov.Realization.Analytic
