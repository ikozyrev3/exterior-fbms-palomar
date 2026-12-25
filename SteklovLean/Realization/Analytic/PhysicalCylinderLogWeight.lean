module

public import SteklovLean.Realization.Analytic.CylinderFundamentalMeasure
public import SteklovLean.Realization.Analytic.PhysicalCentreMeasureTransport

@[expose] public section

/-! Actual quotient-cylinder logarithmic weight in physical centre coordinates. -/
noncomputable section
namespace Steklov.Realization.Analytic
open MeasureTheory Set

def physicalCentreCylinderProjection (k : ℝ) (base : ℝ×ℝ) (z : ℂ) :
    ℝ×AddCircle (2*Real.pi) :=
  (base.1+z.re/k, ((base.2+z.im/k : ℝ) : AddCircle (2*Real.pi)))

theorem continuous_physicalCentreCylinderProjection (k : ℝ) (base : ℝ×ℝ) :
    Continuous (physicalCentreCylinderProjection k base) := by
  unfold physicalCentreCylinderProjection
  fun_prop

theorem physicalCentreCylinderProjection_coordinates {k : ℝ} (hk : k≠0)
    (base : ℝ×ℝ) (p : ℝ×ℝ) :
    physicalCentreCylinderProjection k base (physicalCentreMeasureCoordinates k base p)=
      cylinderQuotientProjection p := by
  have hr (a b : ℝ) : a+k*(b-a)/k=b := by field_simp; ring
  change (base.1+k*(p.1-base.1)/k, ((base.2+k*(p.2-base.2)/k : ℝ) : AddCircle (2*Real.pi)))=_
  rw [hr,hr]
  rfl

theorem physicalCentreCylinderProjection_shift {k : ℝ} (hk : k≠0)
    (base : ℝ×ℝ) (z : ℂ) (n : ℤ) :
    physicalCentreCylinderProjection k base (z+(((n : ℝ)*(2*Real.pi*k) : ℝ) : ℂ)*Complex.I)=
      physicalCentreCylinderProjection k base z := by
  have him : base.2+(z+(((n : ℝ)*(2*Real.pi*k) : ℝ) : ℂ)*Complex.I).im/k=
      (base.2+z.im/k)+(n : ℝ)*(2*Real.pi) := by
    simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_one,mul_zero,add_zero]
    field_simp
    <;> ring
  have hn : (((n : ℝ)*(2*Real.pi) : ℝ) : AddCircle (2*Real.pi))=0 := by
    rw [← zsmul_eq_mul,AddCircle.coe_zsmul,AddCircle.coe_period,zsmul_zero]
  apply Prod.ext
  · simp [physicalCentreCylinderProjection]
  · change ((base.2+(z+(((n : ℝ)*(2*Real.pi*k) : ℝ) : ℂ)*Complex.I).im/k : ℝ) : AddCircle (2*Real.pi))=_
    rw [him,AddCircle.coe_add,hn,add_zero]
    rfl

def physicalCylinderLogWeight (k : ℝ) (base : ℝ×ℝ)
    (x : ℝ×AddCircle (2*Real.pi)) (z : ℂ) : ℝ :=
  |Real.log (dist x (physicalCentreCylinderProjection k base z))|

theorem measurable_physicalCylinderLogWeight (k : ℝ) (base : ℝ×ℝ)
    (x : ℝ×AddCircle (2*Real.pi)) : Measurable (physicalCylinderLogWeight k base x) := by
  exact ((continuous_const.dist (continuous_physicalCentreCylinderProjection k base)).measurable.log).norm

theorem physicalCylinderLogWeight_nonneg (k : ℝ) (base : ℝ×ℝ)
    (x : ℝ×AddCircle (2*Real.pi)) (z : ℂ) : 0≤physicalCylinderLogWeight k base x z := abs_nonneg _

theorem physicalCylinderLogWeight_shift {k : ℝ} (hk : k≠0) (base : ℝ×ℝ)
    (x : ℝ×AddCircle (2*Real.pi)) (z : ℂ) (n : ℤ) :
    physicalCylinderLogWeight k base x (z+(((n : ℝ)*(2*Real.pi*k) : ℝ) : ℂ)*Complex.I)=
      physicalCylinderLogWeight k base x z := by
  unfold physicalCylinderLogWeight
  rw [physicalCentreCylinderProjection_shift hk]


end Steklov.Realization.Analytic
