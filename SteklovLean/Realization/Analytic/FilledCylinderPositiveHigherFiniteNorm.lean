module

public import SteklovLean.Realization.Analytic.FilledCylinderPositiveWeightedHigherFiniteFirstSources

@[expose] public section

/-! Norms of the actual first Sources and complete higher jet for all c>0. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_12876efc_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩
section
variable {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ<1) (hw : zeroField a=c)
     (f : FilledCylinderSource a α)
theorem norm_filledCylinderWeightedHigherRadialFiniteFirstSource_positive :
    ‖filledCylinderWeightedHigherRadialFiniteFirstSource_positive hα hα1 hc hcritical ha hδ hδ1 hw f‖≤
      6*(filledCylinderHigherHolderConstant α*‖f‖)+
        4*‖filledCylinderWeightedHigherRadialHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f‖+
        ‖filledCylinderWeightedHigherMixedHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f‖ := by
  unfold filledCylinderWeightedHigherRadialFiniteFirstSource_positive

  have hb := filledCylinderWeightedHigherRadialFirstField_finite_bound_positive hα hα1 hc hcritical ha hδ hδ1 f hw
  have hM : 0≤((2*(filledCylinderHigherHolderConstant α*‖f‖)+‖filledCylinderWeightedHigherRadialHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f‖)) := (abs_nonneg ((filledCylinderWeightedHigherRadialFirstField_positive hα hα1 hc hcritical ha hδ hδ1 f) ((⟨a,(show a≤a from le_rfl)⟩ : Ici a),0))).trans (hb _)
  have hKR : 0≤(‖filledCylinderWeightedHigherRadialHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f‖) := (norm_nonneg (filledCylinderWeightedHigherRadialHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f)).trans
    ((le_refl _))
  have hKA : 0≤(‖filledCylinderWeightedHigherMixedHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f‖) := (norm_nonneg (filledCylinderWeightedHigherMixedHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f)).trans
    ((le_refl _))
  have hbR (p : FilledCylinder a) : |values (filledCylinderWeightedHigherRadialHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f) p|≤(‖filledCylinderWeightedHigherRadialHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f‖) :=
    (abs_values_le_norm (filledCylinderWeightedHigherRadialHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f) p).trans ((le_refl _))
  have hbA (p : FilledCylinder a) : |values (filledCylinderWeightedHigherMixedHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f) p|≤(‖filledCylinderWeightedHigherMixedHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f‖) :=
    (abs_values_le_norm (filledCylinderWeightedHigherMixedHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f) p).trans ((le_refl _))
  have hn := norm_closedCylinderDerivativeHolderSource_le
    (F := (filledCylinderWeightedHigherRadialFirstField_positive hα hα1 hc hcritical ha hδ hδ1 f)) (R := fun p => δ*(filledCylinderWeightedHigherRadialFirstField_positive hα hα1 hc hcritical ha hδ hδ1 f) p+values (filledCylinderWeightedHigherRadialHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f) p) (A := fun p => values (filledCylinderWeightedHigherMixedHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f) p)
    (hR := add_nonneg hM hKR) (hA := hKA)
    (hr := fun t ht θ => filledCylinderWeightedHigherRadialFirstField_radial_positive hα hα1 hc hcritical ha hδ hδ1 f hw ht θ)
    (ha := fun t ht x => filledCylinderWeightedHigherRadialFirstField_angular_positive hα hα1 hc hcritical ha hδ hδ1 f hw ht x)
    (hbR := fun p => (abs_add_le _ _).trans (by
      rw [abs_mul,abs_of_nonneg hδ]
      have hm := mul_le_mul_of_nonneg_left (hb p) hδ
      have hm' := mul_le_mul_of_nonneg_right hδ1.le hM
      nlinarith only [hm,hm',hbR p])) (hbA := hbA)
    hα1.le hM hb

  exact hn.trans (max_le (by nlinarith only [hM,hKR,hKA]) (by nlinarith only [hM,hKR,hKA]))

theorem norm_filledCylinderWeightedHigherAngularFiniteFirstSource_positive :
    ‖filledCylinderWeightedHigherAngularFiniteFirstSource_positive hα hα1 hc hcritical ha hδ hδ1 hw f‖≤
      6*(filledCylinderHigherHolderConstant α*‖f‖)+
        4*‖filledCylinderWeightedHigherAngularHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f‖+
        ‖filledCylinderWeightedHigherMixedHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f‖ := by
  unfold filledCylinderWeightedHigherAngularFiniteFirstSource_positive

  have hb := filledCylinderWeightedHigherAngularFirstField_finite_bound_positive hα hα1 hc hcritical ha hδ hδ1 f hw
  have hM : 0≤((2*(filledCylinderHigherHolderConstant α*‖f‖)+‖filledCylinderWeightedHigherAngularHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f‖)) := (abs_nonneg ((filledCylinderWeightedHigherAngularFirstField_positive hα hα1 hc hcritical ha hδ hδ1 f) ((⟨a,(show a≤a from le_rfl)⟩ : Ici a),0))).trans (hb _)
  have hKR : 0≤(‖filledCylinderWeightedHigherMixedHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f‖) := (norm_nonneg (filledCylinderWeightedHigherMixedHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f)).trans
    ((le_refl _))
  have hKA : 0≤(‖filledCylinderWeightedHigherAngularHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f‖) := (norm_nonneg (filledCylinderWeightedHigherAngularHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f)).trans
    ((le_refl _))
  have hbR (p : FilledCylinder a) : |values (filledCylinderWeightedHigherMixedHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f) p|≤(‖filledCylinderWeightedHigherMixedHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f‖) :=
    (abs_values_le_norm (filledCylinderWeightedHigherMixedHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f) p).trans ((le_refl _))
  have hbA (p : FilledCylinder a) : |values (filledCylinderWeightedHigherAngularHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f) p|≤(‖filledCylinderWeightedHigherAngularHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f‖) :=
    (abs_values_le_norm (filledCylinderWeightedHigherAngularHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f) p).trans ((le_refl _))
  have hn := norm_closedCylinderDerivativeHolderSource_le
    (F := (filledCylinderWeightedHigherAngularFirstField_positive hα hα1 hc hcritical ha hδ hδ1 f)) (R := fun p => δ*(filledCylinderWeightedHigherAngularFirstField_positive hα hα1 hc hcritical ha hδ hδ1 f) p+values (filledCylinderWeightedHigherMixedHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f) p) (A := fun p => values (filledCylinderWeightedHigherAngularHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f) p)
    (hR := add_nonneg hM hKR) (hA := hKA)
    (hr := fun t ht θ => filledCylinderWeightedHigherAngularFirstField_radial_positive hα hα1 hc hcritical ha hδ hδ1 f hw ht θ)
    (ha := fun t ht x => filledCylinderWeightedHigherAngularFirstField_angular_positive hα hα1 hc hcritical ha hδ hδ1 f hw ht x)
    (hbR := fun p => (abs_add_le _ _).trans (by
      rw [abs_mul,abs_of_nonneg hδ]
      have hm := mul_le_mul_of_nonneg_left (hb p) hδ
      have hm' := mul_le_mul_of_nonneg_right hδ1.le hM
      nlinarith only [hm,hm',hbR p])) (hbA := hbA)
    hα1.le hM hb

  exact hn.trans (max_le (by nlinarith only [hM,hKR,hKA]) (by nlinarith only [hM,hKR,hKA]))

end
end Steklov.Realization.Analytic
