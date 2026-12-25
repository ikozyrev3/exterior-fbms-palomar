module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import SteklovLean.Realization.Analytic.FilledDoublingPhysicalEndConvex

@[expose] public section

/-! Exact Jacobian for the actual affine physical-centre coordinates.
The source measure is real product Lebesgue, the target complex Lebesgue. -/
noncomputable section
namespace Steklov.Realization.Analytic
open MeasureTheory Set

def physicalCentreMeasureCoordinates (k : ℝ) (base : ℝ×ℝ) (p : ℝ×ℝ) : ℂ :=
  Complex.equivRealProdCLM.symm (k*(p.1-base.1),k*(p.2-base.2))

theorem map_real_affine_scale_volume {k : ℝ} (hk : 0<k) (b : ℝ) :
    Measure.map (fun x : ℝ => k*(x-b)) volume=ENNReal.ofReal k⁻¹ • volume := by
  have he : (fun x : ℝ => k*(x-b))=(fun x : ℝ => k*x) ∘ (fun x : ℝ => x+(-b)) := by
    funext x
    simp only [Function.comp_def,sub_eq_add_neg]
  rw [he,← Measure.map_map (by fun_prop) (by fun_prop),map_add_right_eq_self]
  simpa only [abs_of_pos (inv_pos.mpr hk)] using Real.map_volume_mul_left hk.ne'

theorem measurable_physicalCentreMeasureCoordinates (k : ℝ) (base : ℝ×ℝ) :
    Measurable (physicalCentreMeasureCoordinates k base) := by
  unfold physicalCentreMeasureCoordinates
  exact Complex.equivRealProdCLM.symm.continuous.measurable.comp (by fun_prop)

theorem map_physicalCentreMeasureCoordinates_volume {k : ℝ} (hk : 0<k) (base : ℝ×ℝ) :
    Measure.map (physicalCentreMeasureCoordinates k base) ((volume : Measure ℝ).prod volume)=
      ENNReal.ofReal (k⁻¹)^2 • (volume : Measure ℂ) := by
  have hprod := Measure.map_prod_map (volume : Measure ℝ) (volume : Measure ℝ)
    (by fun_prop : Measurable (fun x : ℝ => k*(x-base.1)))
    (by fun_prop : Measurable (fun x : ℝ => k*(x-base.2)))
  rw [map_real_affine_scale_volume hk,map_real_affine_scale_volume hk,
    Measure.prod_smul_left,Measure.prod_smul_right,smul_smul] at hprod
  have hcomplex : Measure.map Complex.measurableEquivRealProd.symm
      ((volume : Measure ℝ).prod volume)=(volume : Measure ℂ) :=
    (Complex.volume_preserving_equiv_real_prod.symm _).map_eq
  have he : physicalCentreMeasureCoordinates k base=Complex.measurableEquivRealProd.symm ∘
      Prod.map (fun x : ℝ => k*(x-base.1)) (fun x : ℝ => k*(x-base.2)) := rfl
  rw [he,← Measure.map_map Complex.measurableEquivRealProd.symm.measurable (by fun_prop),
    ← hprod,
    Measure.map_smul
      (hf := Complex.measurableEquivRealProd.symm.measurable.aemeasurable),
    hcomplex]
  congr 1
  rw [pow_two]

theorem physicalCentre_indicator_comp (k : ℝ) (base : ℝ×ℝ) (S : Set ℂ) (F : ℂ → ℝ) :
    (fun p => S.indicator F (physicalCentreMeasureCoordinates k base p))=
      (physicalCentreMeasureCoordinates k base ⁻¹' S).indicator
        (fun p => F (physicalCentreMeasureCoordinates k base p)) := by
  classical
  funext p
  by_cases hp : physicalCentreMeasureCoordinates k base p∈S <;> simp [hp]

theorem physicalCentre_preimage_setIntegral {k : ℝ} (hk : 0<k) (base : ℝ×ℝ)
    {S : Set ℂ} (hS : MeasurableSet S) (F : ℂ → ℝ) (hF : Measurable F) :
    (∫ p in physicalCentreMeasureCoordinates k base ⁻¹' S,
      F (physicalCentreMeasureCoordinates k base p) ∂(volume : Measure ℝ).prod volume)=
      (k⁻¹)^2*(∫ z in S, F z ∂volume) := by
  have hm := measurable_physicalCentreMeasureCoordinates k base
  have hi := integral_map (μ := (volume : Measure ℝ).prod volume) hm.aemeasurable
    (hF.indicator hS).aestronglyMeasurable
  rw [map_physicalCentreMeasureCoordinates_volume hk base,integral_smul_measure,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal (inv_pos.mpr hk).le,smul_eq_mul,
    integral_indicator hS,physicalCentre_indicator_comp,
    integral_indicator (hS.preimage hm)] at hi
  exact hi.symm

theorem physicalCentre_preimage_integrable {k : ℝ} (hk : 0<k) (base : ℝ×ℝ)
    {S : Set ℂ} (hS : MeasurableSet S) (F : ℂ → ℝ) (hi : IntegrableOn F S volume) :
    IntegrableOn (fun p => F (physicalCentreMeasureCoordinates k base p))
      (physicalCentreMeasureCoordinates k base ⁻¹' S) ((volume : Measure ℝ).prod volume) := by
  have hInd := (integrable_indicator_iff hS).mpr hi
  have hMap : Integrable (S.indicator F)
      (Measure.map (physicalCentreMeasureCoordinates k base) ((volume : Measure ℝ).prod volume)) := by
    rw [map_physicalCentreMeasureCoordinates_volume hk base]
    exact hInd.smul_measure (by finiteness)
  have hcomp := hMap.comp_measurable (measurable_physicalCentreMeasureCoordinates k base)
  change Integrable (fun p => S.indicator F (physicalCentreMeasureCoordinates k base p)) _ at hcomp
  rw [physicalCentre_indicator_comp,integrable_indicator_iff (hS.preimage
    (measurable_physicalCentreMeasureCoordinates k base))] at hcomp
  exact hcomp

theorem physicalCentre_preimage_end_strip {d k : ℝ} (hk : 0<k) (base : ℝ×ℝ) :
    physicalCentreMeasureCoordinates k base ⁻¹'
      {z : ℂ | z∈filledDoublingComplexEndDomain d k base ∧ 0≤z.im ∧ z.im≤2*Real.pi*k}=
      (Ici (filledDoublingA d))×ˢ(Icc base.2 (base.2+2*Real.pi)) := by
  ext p
  simp only [mem_preimage,mem_setOf_eq,mem_filledDoublingComplexEndDomain_iff hk,mem_prod,mem_Ici,mem_Icc]
  change (k*(filledDoublingA d-base.1)≤k*(p.1-base.1) ∧
      0≤k*(p.2-base.2) ∧ k*(p.2-base.2)≤2*Real.pi*k) ↔
    filledDoublingA d≤p.1 ∧ base.2≤p.2 ∧ p.2≤base.2+2*Real.pi
  have h1 : k*(filledDoublingA d-base.1)≤k*(p.1-base.1) ↔ filledDoublingA d≤p.1 := by
    rw [mul_le_mul_iff_right₀ hk,sub_le_sub_iff_right]
  have h2 : 0≤k*(p.2-base.2) ↔ base.2≤p.2 := by
    rw [mul_nonneg_iff_of_pos_left hk,sub_nonneg]
  have h3 : k*(p.2-base.2)≤2*Real.pi*k ↔ p.2≤base.2+2*Real.pi := by
    rw [mul_comm (2*Real.pi) k,mul_le_mul_iff_right₀ hk]
    constructor <;> intro h <;> linarith
  rw [h1,h2,h3]

theorem physicalCentre_end_strip_setIntegral {d k : ℝ} (hk : 0<k) (base : ℝ×ℝ)
    (F : ℂ → ℝ) (hF : Measurable F) :
    (∫ p in (Ici (filledDoublingA d))×ˢ(Icc base.2 (base.2+2*Real.pi)),
      F (physicalCentreMeasureCoordinates k base p) ∂(volume : Measure ℝ).prod volume)=
      (k⁻¹)^2*(∫ z in {z : ℂ | z∈filledDoublingComplexEndDomain d k base ∧
        0≤z.im ∧ z.im≤2*Real.pi*k}, F z ∂volume) := by
  have hS : MeasurableSet {z : ℂ | z∈filledDoublingComplexEndDomain d k base ∧
      0≤z.im ∧ z.im≤2*Real.pi*k} := by
    simp only [mem_filledDoublingComplexEndDomain_iff hk]
    exact (measurableSet_le measurable_const Complex.continuous_re.measurable).inter
      ((measurableSet_le measurable_const Complex.continuous_im.measurable).inter
        (measurableSet_le Complex.continuous_im.measurable measurable_const))
  have h := physicalCentre_preimage_setIntegral hk base hS F hF
  rw [physicalCentre_preimage_end_strip hk base] at h
  exact h

end Steklov.Realization.Analytic
