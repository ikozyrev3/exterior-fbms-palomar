module

public import SteklovLean.Realization.Analytic.FilledCylinderWeightedHigherFirstFields
public import SteklovLean.Realization.Analytic.Holder.ClosedCylinderDerivativeLift

@[expose] public section

/-! The actual exponentially weighted first fields as genuine joint
Holder Sources with uniform original-source norm bounds. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_e65d9f85_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
section
variable {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ<1) (hw : zeroField a=c) (hc1 : c≤4/5)
    (hcritical : d=1-2*c^2) (f : FilledCylinderSource a α)

def filledCylinderWeightedHigherRadialFirstSource : FilledCylinderSource a α := by
  have hb := filledCylinderWeightedHigherRadialFirstField_bound hα hα1 hc hd ha hδ hδ1 f hw hc1 hcritical
  have hM : 0≤((2*filledCylinderHigherHolderConstant α+filledCylinderWeightedHigherRadialConstant α δ)*‖f‖) := (abs_nonneg ((filledCylinderWeightedHigherRadialFirstField hα hα1 hc hd ha hδ hδ1 f) ((⟨a,(show a≤a from le_rfl)⟩ : Ici a),0))).trans (hb _)
  have hKR : 0≤(filledCylinderWeightedHigherRadialConstant α δ*‖f‖) := (norm_nonneg (filledCylinderWeightedHigherRadialHessianSource hα hα1 hc hd ha hδ hδ1 f)).trans
    (norm_filledCylinderWeightedHigherRadialHessianSource_uniform hα hα1 hc hd ha hδ hδ1 f hw hc1)
  have hKA : 0≤(filledCylinderWeightedHigherMixedConstant α δ*‖f‖) := (norm_nonneg (filledCylinderWeightedHigherMixedHessianSource hα hα1 hc hd ha hδ hδ1 f)).trans
    (norm_filledCylinderWeightedHigherMixedHessianSource_uniform hα hα1 hc hd ha hδ hδ1 f hw hc1)
  have hbR (p : FilledCylinder a) : |values (filledCylinderWeightedHigherRadialHessianSource hα hα1 hc hd ha hδ hδ1 f) p|≤(filledCylinderWeightedHigherRadialConstant α δ*‖f‖) :=
    (abs_values_le_norm (filledCylinderWeightedHigherRadialHessianSource hα hα1 hc hd ha hδ hδ1 f) p).trans (norm_filledCylinderWeightedHigherRadialHessianSource_uniform hα hα1 hc hd ha hδ hδ1 f hw hc1)
  have hbA (p : FilledCylinder a) : |values (filledCylinderWeightedHigherMixedHessianSource hα hα1 hc hd ha hδ hδ1 f) p|≤(filledCylinderWeightedHigherMixedConstant α δ*‖f‖) :=
    (abs_values_le_norm (filledCylinderWeightedHigherMixedHessianSource hα hα1 hc hd ha hδ hδ1 f) p).trans (norm_filledCylinderWeightedHigherMixedHessianSource_uniform hα hα1 hc hd ha hδ hδ1 f hw hc1)
  exact closedCylinderDerivativeHolderSource
    (F := (filledCylinderWeightedHigherRadialFirstField hα hα1 hc hd ha hδ hδ1 f)) (R := fun p => δ*(filledCylinderWeightedHigherRadialFirstField hα hα1 hc hd ha hδ hδ1 f) p+values (filledCylinderWeightedHigherRadialHessianSource hα hα1 hc hd ha hδ hδ1 f) p) (A := fun p => values (filledCylinderWeightedHigherMixedHessianSource hα hα1 hc hd ha hδ hδ1 f) p)
    (hR := add_nonneg hM hKR) (hA := hKA)
    (hr := fun t ht θ => filledCylinderWeightedHigherRadialFirstField_radial hα hα1 hc hd ha hδ hδ1 f hw hcritical ht θ)
    (ha := fun t ht x => filledCylinderWeightedHigherRadialFirstField_angular hα hα1 hc hd ha hδ hδ1 f hw hcritical ht x)
    (hbR := fun p => (abs_add_le _ _).trans (by
      rw [abs_mul,abs_of_nonneg hδ]
      have hm := mul_le_mul_of_nonneg_left (hb p) hδ
      have hm' := mul_le_mul_of_nonneg_right hδ1.le hM
      nlinarith only [hm,hm',hbR p])) (hbA := hbA)
    hα1.le ((2*filledCylinderHigherHolderConstant α+filledCylinderWeightedHigherRadialConstant α δ)*‖f‖) hb

theorem filledCylinderWeightedHigherRadialFirstSource_values (p : FilledCylinder a) :
    values (filledCylinderWeightedHigherRadialFirstSource hα hα1 hc hd ha hδ hδ1 hw hc1 hcritical f) p=(filledCylinderWeightedHigherRadialFirstField hα hα1 hc hd ha hδ hδ1 f) p := rfl

theorem norm_filledCylinderWeightedHigherRadialFirstSource_uniform :
    ‖filledCylinderWeightedHigherRadialFirstSource hα hα1 hc hd ha hδ hδ1 hw hc1 hcritical f‖≤
      (6*filledCylinderHigherHolderConstant α+3*filledCylinderWeightedHigherRadialConstant α δ+
        filledCylinderWeightedHigherRadialConstant α δ+filledCylinderWeightedHigherMixedConstant α δ)*‖f‖ := by
  have hb := filledCylinderWeightedHigherRadialFirstField_bound hα hα1 hc hd ha hδ hδ1 f hw hc1 hcritical
  have hM : 0≤((2*filledCylinderHigherHolderConstant α+filledCylinderWeightedHigherRadialConstant α δ)*‖f‖) := (abs_nonneg ((filledCylinderWeightedHigherRadialFirstField hα hα1 hc hd ha hδ hδ1 f) ((⟨a,(show a≤a from le_rfl)⟩ : Ici a),0))).trans (hb _)
  have hKR : 0≤(filledCylinderWeightedHigherRadialConstant α δ*‖f‖) := (norm_nonneg (filledCylinderWeightedHigherRadialHessianSource hα hα1 hc hd ha hδ hδ1 f)).trans
    (norm_filledCylinderWeightedHigherRadialHessianSource_uniform hα hα1 hc hd ha hδ hδ1 f hw hc1)
  have hKA : 0≤(filledCylinderWeightedHigherMixedConstant α δ*‖f‖) := (norm_nonneg (filledCylinderWeightedHigherMixedHessianSource hα hα1 hc hd ha hδ hδ1 f)).trans
    (norm_filledCylinderWeightedHigherMixedHessianSource_uniform hα hα1 hc hd ha hδ hδ1 f hw hc1)
  have hbR (p : FilledCylinder a) : |values (filledCylinderWeightedHigherRadialHessianSource hα hα1 hc hd ha hδ hδ1 f) p|≤(filledCylinderWeightedHigherRadialConstant α δ*‖f‖) :=
    (abs_values_le_norm (filledCylinderWeightedHigherRadialHessianSource hα hα1 hc hd ha hδ hδ1 f) p).trans (norm_filledCylinderWeightedHigherRadialHessianSource_uniform hα hα1 hc hd ha hδ hδ1 f hw hc1)
  have hbA (p : FilledCylinder a) : |values (filledCylinderWeightedHigherMixedHessianSource hα hα1 hc hd ha hδ hδ1 f) p|≤(filledCylinderWeightedHigherMixedConstant α δ*‖f‖) :=
    (abs_values_le_norm (filledCylinderWeightedHigherMixedHessianSource hα hα1 hc hd ha hδ hδ1 f) p).trans (norm_filledCylinderWeightedHigherMixedHessianSource_uniform hα hα1 hc hd ha hδ hδ1 f hw hc1)
  unfold filledCylinderWeightedHigherRadialFirstSource
  have hn := norm_closedCylinderDerivativeHolderSource_le
    (F := (filledCylinderWeightedHigherRadialFirstField hα hα1 hc hd ha hδ hδ1 f)) (R := fun p => δ*(filledCylinderWeightedHigherRadialFirstField hα hα1 hc hd ha hδ hδ1 f) p+values (filledCylinderWeightedHigherRadialHessianSource hα hα1 hc hd ha hδ hδ1 f) p) (A := fun p => values (filledCylinderWeightedHigherMixedHessianSource hα hα1 hc hd ha hδ hδ1 f) p)
    (hR := add_nonneg hM hKR) (hA := hKA)
    (hr := fun t ht θ => filledCylinderWeightedHigherRadialFirstField_radial hα hα1 hc hd ha hδ hδ1 f hw hcritical ht θ)
    (ha := fun t ht x => filledCylinderWeightedHigherRadialFirstField_angular hα hα1 hc hd ha hδ hδ1 f hw hcritical ht x)
    (hbR := fun p => (abs_add_le _ _).trans (by
      rw [abs_mul,abs_of_nonneg hδ]
      have hm := mul_le_mul_of_nonneg_left (hb p) hδ
      have hm' := mul_le_mul_of_nonneg_right hδ1.le hM
      nlinarith only [hm,hm',hbR p])) (hbA := hbA)
    hα1.le hM hb
  exact hn.trans (max_le (by nlinarith only [hM,hKR,hKA]) (by nlinarith only [hM,hKR,hKA]))

def filledCylinderWeightedHigherAngularFirstSource : FilledCylinderSource a α := by
  have hb := filledCylinderWeightedHigherAngularFirstField_bound hα hα1 hc hd ha hδ hδ1 f hw hc1 hcritical
  have hM : 0≤((2*filledCylinderHigherHolderConstant α+filledCylinderWeightedHigherAngularConstant α δ)*‖f‖) := (abs_nonneg ((filledCylinderWeightedHigherAngularFirstField hα hα1 hc hd ha hδ hδ1 f) ((⟨a,(show a≤a from le_rfl)⟩ : Ici a),0))).trans (hb _)
  have hKR : 0≤(filledCylinderWeightedHigherMixedConstant α δ*‖f‖) := (norm_nonneg (filledCylinderWeightedHigherMixedHessianSource hα hα1 hc hd ha hδ hδ1 f)).trans
    (norm_filledCylinderWeightedHigherMixedHessianSource_uniform hα hα1 hc hd ha hδ hδ1 f hw hc1)
  have hKA : 0≤(filledCylinderWeightedHigherAngularConstant α δ*‖f‖) := (norm_nonneg (filledCylinderWeightedHigherAngularHessianSource hα hα1 hc hd ha hδ hδ1 f)).trans
    (norm_filledCylinderWeightedHigherAngularHessianSource_uniform hα hα1 hc hd ha hδ hδ1 f hw hc1)
  have hbR (p : FilledCylinder a) : |values (filledCylinderWeightedHigherMixedHessianSource hα hα1 hc hd ha hδ hδ1 f) p|≤(filledCylinderWeightedHigherMixedConstant α δ*‖f‖) :=
    (abs_values_le_norm (filledCylinderWeightedHigherMixedHessianSource hα hα1 hc hd ha hδ hδ1 f) p).trans (norm_filledCylinderWeightedHigherMixedHessianSource_uniform hα hα1 hc hd ha hδ hδ1 f hw hc1)
  have hbA (p : FilledCylinder a) : |values (filledCylinderWeightedHigherAngularHessianSource hα hα1 hc hd ha hδ hδ1 f) p|≤(filledCylinderWeightedHigherAngularConstant α δ*‖f‖) :=
    (abs_values_le_norm (filledCylinderWeightedHigherAngularHessianSource hα hα1 hc hd ha hδ hδ1 f) p).trans (norm_filledCylinderWeightedHigherAngularHessianSource_uniform hα hα1 hc hd ha hδ hδ1 f hw hc1)
  exact closedCylinderDerivativeHolderSource
    (F := (filledCylinderWeightedHigherAngularFirstField hα hα1 hc hd ha hδ hδ1 f)) (R := fun p => δ*(filledCylinderWeightedHigherAngularFirstField hα hα1 hc hd ha hδ hδ1 f) p+values (filledCylinderWeightedHigherMixedHessianSource hα hα1 hc hd ha hδ hδ1 f) p) (A := fun p => values (filledCylinderWeightedHigherAngularHessianSource hα hα1 hc hd ha hδ hδ1 f) p)
    (hR := add_nonneg hM hKR) (hA := hKA)
    (hr := fun t ht θ => filledCylinderWeightedHigherAngularFirstField_radial hα hα1 hc hd ha hδ hδ1 f hw hcritical ht θ)
    (ha := fun t ht x => filledCylinderWeightedHigherAngularFirstField_angular hα hα1 hc hd ha hδ hδ1 f hw hcritical ht x)
    (hbR := fun p => (abs_add_le _ _).trans (by
      rw [abs_mul,abs_of_nonneg hδ]
      have hm := mul_le_mul_of_nonneg_left (hb p) hδ
      have hm' := mul_le_mul_of_nonneg_right hδ1.le hM
      nlinarith only [hm,hm',hbR p])) (hbA := hbA)
    hα1.le ((2*filledCylinderHigherHolderConstant α+filledCylinderWeightedHigherAngularConstant α δ)*‖f‖) hb

theorem filledCylinderWeightedHigherAngularFirstSource_values (p : FilledCylinder a) :
    values (filledCylinderWeightedHigherAngularFirstSource hα hα1 hc hd ha hδ hδ1 hw hc1 hcritical f) p=(filledCylinderWeightedHigherAngularFirstField hα hα1 hc hd ha hδ hδ1 f) p := rfl

theorem norm_filledCylinderWeightedHigherAngularFirstSource_uniform :
    ‖filledCylinderWeightedHigherAngularFirstSource hα hα1 hc hd ha hδ hδ1 hw hc1 hcritical f‖≤
      (6*filledCylinderHigherHolderConstant α+3*filledCylinderWeightedHigherAngularConstant α δ+
        filledCylinderWeightedHigherMixedConstant α δ+filledCylinderWeightedHigherAngularConstant α δ)*‖f‖ := by
  have hb := filledCylinderWeightedHigherAngularFirstField_bound hα hα1 hc hd ha hδ hδ1 f hw hc1 hcritical
  have hM : 0≤((2*filledCylinderHigherHolderConstant α+filledCylinderWeightedHigherAngularConstant α δ)*‖f‖) := (abs_nonneg ((filledCylinderWeightedHigherAngularFirstField hα hα1 hc hd ha hδ hδ1 f) ((⟨a,(show a≤a from le_rfl)⟩ : Ici a),0))).trans (hb _)
  have hKR : 0≤(filledCylinderWeightedHigherMixedConstant α δ*‖f‖) := (norm_nonneg (filledCylinderWeightedHigherMixedHessianSource hα hα1 hc hd ha hδ hδ1 f)).trans
    (norm_filledCylinderWeightedHigherMixedHessianSource_uniform hα hα1 hc hd ha hδ hδ1 f hw hc1)
  have hKA : 0≤(filledCylinderWeightedHigherAngularConstant α δ*‖f‖) := (norm_nonneg (filledCylinderWeightedHigherAngularHessianSource hα hα1 hc hd ha hδ hδ1 f)).trans
    (norm_filledCylinderWeightedHigherAngularHessianSource_uniform hα hα1 hc hd ha hδ hδ1 f hw hc1)
  have hbR (p : FilledCylinder a) : |values (filledCylinderWeightedHigherMixedHessianSource hα hα1 hc hd ha hδ hδ1 f) p|≤(filledCylinderWeightedHigherMixedConstant α δ*‖f‖) :=
    (abs_values_le_norm (filledCylinderWeightedHigherMixedHessianSource hα hα1 hc hd ha hδ hδ1 f) p).trans (norm_filledCylinderWeightedHigherMixedHessianSource_uniform hα hα1 hc hd ha hδ hδ1 f hw hc1)
  have hbA (p : FilledCylinder a) : |values (filledCylinderWeightedHigherAngularHessianSource hα hα1 hc hd ha hδ hδ1 f) p|≤(filledCylinderWeightedHigherAngularConstant α δ*‖f‖) :=
    (abs_values_le_norm (filledCylinderWeightedHigherAngularHessianSource hα hα1 hc hd ha hδ hδ1 f) p).trans (norm_filledCylinderWeightedHigherAngularHessianSource_uniform hα hα1 hc hd ha hδ hδ1 f hw hc1)
  unfold filledCylinderWeightedHigherAngularFirstSource
  have hn := norm_closedCylinderDerivativeHolderSource_le
    (F := (filledCylinderWeightedHigherAngularFirstField hα hα1 hc hd ha hδ hδ1 f)) (R := fun p => δ*(filledCylinderWeightedHigherAngularFirstField hα hα1 hc hd ha hδ hδ1 f) p+values (filledCylinderWeightedHigherMixedHessianSource hα hα1 hc hd ha hδ hδ1 f) p) (A := fun p => values (filledCylinderWeightedHigherAngularHessianSource hα hα1 hc hd ha hδ hδ1 f) p)
    (hR := add_nonneg hM hKR) (hA := hKA)
    (hr := fun t ht θ => filledCylinderWeightedHigherAngularFirstField_radial hα hα1 hc hd ha hδ hδ1 f hw hcritical ht θ)
    (ha := fun t ht x => filledCylinderWeightedHigherAngularFirstField_angular hα hα1 hc hd ha hδ hδ1 f hw hcritical ht x)
    (hbR := fun p => (abs_add_le _ _).trans (by
      rw [abs_mul,abs_of_nonneg hδ]
      have hm := mul_le_mul_of_nonneg_left (hb p) hδ
      have hm' := mul_le_mul_of_nonneg_right hδ1.le hM
      nlinarith only [hm,hm',hbR p])) (hbA := hbA)
    hα1.le hM hb
  exact hn.trans (max_le (by nlinarith only [hM,hKR,hKA]) (by nlinarith only [hM,hKR,hKA]))


end
end Steklov.Realization.Analytic
