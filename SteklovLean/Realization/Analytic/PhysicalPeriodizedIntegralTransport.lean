module

public import SteklovLean.Realization.Analytic.CylinderFundamentalMeasure
public import SteklovLean.Realization.Analytic.PhysicalCentreMeasureTransport
public import SteklovLean.Realization.Analytic.PhysicalCentrePeriodization
public import SteklovLean.RegularEndGraph

@[expose] public section

/-! Exact transport from physical complex strips to the quotient cylinder,
including the affine k^-2 factor and the actual absolute periodization. -/
noncomputable section
namespace Steklov.Realization.Analytic
open MeasureTheory Set

theorem physicalCentre_quotient_end_integral {d k : ℝ} (hk : 0<k) (base : ℝ×ℝ)
    (F : ℝ×AddCircle (2*Real.pi) → ℝ) (hF : Measurable F)
    (G : ℂ → ℝ) (hG : Measurable G)
    (hcomp : ∀ p : ℝ×ℝ, F (cylinderQuotientProjection p)=G (physicalCentreMeasureCoordinates k base p)) :
    (∫ p, F p ∂(volume.restrict (Ici (filledDoublingA d))).prod
      (volume : Measure (AddCircle (2*Real.pi))))=
      (k⁻¹)^2*(∫ z in {z : ℂ | z∈filledDoublingComplexEndDomain d k base ∧
        0≤z.im ∧ z.im≤2*Real.pi*k}, G z ∂volume) := by
  rw [← cylinder_fundamental_rectangle_integral (Ici (filledDoublingA d)) base.2 F hF]
  have he : (fun p => F (cylinderQuotientProjection p))=
      (fun p => G (physicalCentreMeasureCoordinates k base p)) := funext hcomp
  rw [he]
  exact physicalCentre_end_strip_setIntegral hk base G hG

theorem physicalCentre_quotient_end_integrable {d k : ℝ} (hk : 0<k) (base : ℝ×ℝ)
    (F : ℝ×AddCircle (2*Real.pi) → ℝ) (hF : Measurable F)
    (G : ℂ → ℝ)
    (hi : IntegrableOn G {z : ℂ | z∈filledDoublingComplexEndDomain d k base ∧
      0≤z.im ∧ z.im≤2*Real.pi*k} volume)
    (hcomp : ∀ p : ℝ×ℝ, F (cylinderQuotientProjection p)=G (physicalCentreMeasureCoordinates k base p)) :
    Integrable F ((volume.restrict (Ici (filledDoublingA d))).prod
      (volume : Measure (AddCircle (2*Real.pi)))) := by
  have hS : MeasurableSet {z : ℂ | z∈filledDoublingComplexEndDomain d k base ∧
      0≤z.im ∧ z.im≤2*Real.pi*k} := by
    simp only [mem_filledDoublingComplexEndDomain_iff hk]
    exact (measurableSet_le measurable_const Complex.continuous_re.measurable).inter
      ((measurableSet_le measurable_const Complex.continuous_im.measurable).inter
        (measurableSet_le Complex.continuous_im.measurable measurable_const))
  have hp := physicalCentre_preimage_integrable hk base hS G hi
  rw [physicalCentre_preimage_end_strip hk base] at hp
  apply (cylinder_fundamental_rectangle_integrable (Ici (filledDoublingA d)) base.2 F hF).mp
  have he : (fun p => F (cylinderQuotientProjection p))=
      (fun p => G (physicalCentreMeasureCoordinates k base p)) := funext hcomp
  rw [he]
  exact hp

theorem physicalCentre_quotient_periodized_mass_integral {d k B : ℝ} (hk : 0<k)
    (base : ℝ×ℝ) (f : ℂ → ℝ) (hf : Continuous f) (hsupp : ∀ z, B≤‖z‖ → f z=0)
    (W : ℝ → ℝ) (hW : Continuous W) :
    (∫ p : ℝ×AddCircle (2*Real.pi), W p.1*|physicalCentreQuotientPeriodization k base f p|
      ∂(volume.restrict (Ici (filledDoublingA d))).prod volume)=
      (k⁻¹)^2*(∫ z in {z : ℂ | z∈filledDoublingComplexEndDomain d k base ∧
        0≤z.im ∧ z.im≤2*Real.pi*k}, W (base.1+z.re/k)*|verticalPeriodization (2*Real.pi*k) f z| ∂volume) := by
  apply physicalCentre_quotient_end_integral hk base _
    (((hW.comp continuous_fst).mul
      (continuous_physicalCentreQuotientPeriodization hk base f hf hsupp).abs).measurable) _
    (((hW.comp (continuous_const.add (Complex.continuous_re.div_const k))).mul
      (continuous_verticalPeriodization (by positivity : 0<2*Real.pi*k) f hf hsupp).abs).measurable)
  intro p
  have hr : base.1+(physicalCentreMeasureCoordinates k base p).re/k=p.1 := by
    change base.1+k*(p.1-base.1)/k=p.1
    field_simp [hk.ne']
    ring
  change W p.1*|physicalCentreQuotientPeriodization k base f (p.1,(p.2 : AddCircle (2*Real.pi)))|=
    W (base.1+(physicalCentreMeasureCoordinates k base p).re/k)*
      |verticalPeriodization (2*Real.pi*k) f (physicalCentreMeasureCoordinates k base p)|
  rw [hr]
  rfl

end Steklov.Realization.Analytic
