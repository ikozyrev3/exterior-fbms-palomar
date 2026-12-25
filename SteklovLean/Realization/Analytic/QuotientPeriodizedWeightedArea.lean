module

public import SteklovLean.Realization.Analytic.FilledDoublingPhysicalAreaMeasure
public import SteklovLean.Realization.Analytic.PhysicalCylinderLogWeight
public import SteklovLean.Realization.Analytic.PhysicalPeriodizedIntegralTransport
public import SteklovLean.Realization.Analytic.VerticalPeriodizationSeparation
public import SteklovLean.Realization.Analytic.VerticalPeriodizationWeightedMass

@[expose] public section

/-! Exact measure transport for measurable quotient kernel weights. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck MeasureTheory Set

theorem quotient_periodized_weighted_area_eq {d : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (t0 : Ici (filledDoublingA d)) (θ0 : ℝ)
    (q : Source ℂ α) (hq : ∀ z, 4≤‖z‖ → values q z=0)
    (W : ℝ×AddCircle (2*Real.pi) → ℝ) (hW : Measurable W) :
    let k := filledDoublingScale d t0.val
    let D := {z : ℂ | z∈filledDoublingComplexEndDomain d k (t0.val,θ0) ∧
      0≤z.im ∧ z.im≤2*Real.pi*k}
    (∫ p : ℝ×AddCircle (2*Real.pi), (filledDoublingScale d p.1)^2*W p*
      |physicalCentreQuotientPeriodization k (t0.val,θ0) (values q) p|
      ∂(volume.restrict (Ici (filledDoublingA d))).prod volume)=
      ∫ z in D, W (physicalCentreCylinderProjection k (t0.val,θ0) z)*
        |verticalPeriodization (2*Real.pi*k) (values q) z|
        ∂filledDoublingPhysicalAreaMeasure hd0 hd t0.val θ0 := by
  let k := filledDoublingScale d t0.val
  let base := (t0.val,θ0)
  have hk : 0<k := filledDoublingScale_pos hd0 hd t0.property
  have hscale : Continuous (filledDoublingScale d) := by unfold filledDoublingScale; fun_prop
  have hP := continuous_physicalCentreQuotientPeriodization hk base (values q) (values q).continuous hq
  have hV := continuous_verticalPeriodization (by positivity : 0<2*Real.pi*k) (values q) (values q).continuous hq
  have hT := continuous_physicalCentreCylinderProjection k base
  have hF : Measurable (fun p : ℝ×AddCircle (2*Real.pi) => (filledDoublingScale d p.1)^2*W p*
      |physicalCentreQuotientPeriodization k base (values q) p|) :=
    (((hscale.comp continuous_fst).pow 2).measurable.mul hW).mul hP.abs.measurable
  have hG : Measurable (fun z : ℂ => (filledDoublingScale d (base.1+z.re/k))^2*
      W (physicalCentreCylinderProjection k base z)*|verticalPeriodization (2*Real.pi*k) (values q) z|) :=
    (((hscale.comp (continuous_const.add (Complex.continuous_re.div_const k))).pow 2).measurable.mul
      (hW.comp hT.measurable)).mul hV.abs.measurable
  have he := physicalCentre_quotient_end_integral (d:=d) hk base _ hF _ hG (by
    intro p
    rw [physicalCentreCylinderProjection_coordinates hk.ne']
    have hr : base.1+(physicalCentreMeasureCoordinates k base p).re/k=p.1 := by
      change base.1+k*(p.1-base.1)/k=p.1
      field_simp [hk.ne']
      ring
    rw [hr]
    rfl)
  have hD : MeasurableSet {z : ℂ | z∈filledDoublingComplexEndDomain d k base ∧
      0≤z.im ∧ z.im≤2*Real.pi*k} := by
    simp only [mem_filledDoublingComplexEndDomain_iff hk]
    exact (measurableSet_le measurable_const Complex.continuous_re.measurable).inter
      ((measurableSet_le measurable_const Complex.continuous_im.measurable).inter
        (measurableSet_le Complex.continuous_im.measurable measurable_const))
  dsimp only
  rw [he,filledDoublingPhysicalAreaMeasure_integral hd0 hd t0.val θ0 hD,← integral_const_mul]
  apply setIntegral_congr_fun hD
  intro z hz
  dsimp only
  rw [filledDoublingPhysicalAreaWeight_formula]
  dsimp only [base,k]
  field_simp [(filledDoublingScale_pos hd0 hd t0.property).ne']
  <;> ring

theorem quotient_periodized_log_area_eq {d : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (t0 : Ici (filledDoublingA d)) (θ0 : ℝ)
    (q : Source ℂ α) (hq : ∀ z, 4≤‖z‖ → values q z=0)
    (x : ℝ×AddCircle (2*Real.pi)) :
    let k := filledDoublingScale d t0.val
    let D := {z : ℂ | z∈filledDoublingComplexEndDomain d k (t0.val,θ0) ∧
      0≤z.im ∧ z.im≤2*Real.pi*k}
    (∫ p : ℝ×AddCircle (2*Real.pi), (filledDoublingScale d p.1)^2*|Real.log (dist x p)| *
      |physicalCentreQuotientPeriodization k (t0.val,θ0) (values q) p|
      ∂(volume.restrict (Ici (filledDoublingA d))).prod volume)=
      ∫ z in D, physicalCylinderLogWeight k (t0.val,θ0) x z*
        |verticalPeriodization (2*Real.pi*k) (values q) z|
        ∂filledDoublingPhysicalAreaMeasure hd0 hd t0.val θ0 :=
  quotient_periodized_weighted_area_eq hd0 hd t0 θ0 q hq _
    ((continuous_const.dist continuous_id).measurable.log).norm

theorem quotient_periodized_log_area_le {d : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (t0 : Ici (filledDoublingA d)) (θ0 : ℝ)
    (q : Source ℂ α) (hq : ∀ z, 4≤‖z‖ → values q z=0)
    (x : ℝ×AddCircle (2*Real.pi))
    (hi : IntegrableOn (fun z => physicalCylinderLogWeight (filledDoublingScale d t0.val)
      (t0.val,θ0) x z*|values q z|)
      (filledDoublingComplexEndDomain d (filledDoublingScale d t0.val) (t0.val,θ0))
      (filledDoublingPhysicalAreaMeasure hd0 hd t0.val θ0)) :
    (∫ p : ℝ×AddCircle (2*Real.pi), (filledDoublingScale d p.1)^2*|Real.log (dist x p)| *
      |physicalCentreQuotientPeriodization (filledDoublingScale d t0.val) (t0.val,θ0) (values q) p|
      ∂(volume.restrict (Ici (filledDoublingA d))).prod volume)≤
      4*(∫ z in filledDoublingComplexEndDomain d (filledDoublingScale d t0.val) (t0.val,θ0),
        physicalCylinderLogWeight (filledDoublingScale d t0.val) (t0.val,θ0) x z*|values q z|
        ∂filledDoublingPhysicalAreaMeasure hd0 hd t0.val θ0) := by
  let k := filledDoublingScale d t0.val
  let S := filledDoublingComplexEndDomain d k (t0.val,θ0)
  let D := {z : ℂ | z∈S ∧ 0≤z.im ∧ z.im≤2*Real.pi*k}
  let K := physicalCylinderLogWeight k (t0.val,θ0) x
  let w : ℂ → ℝ := fun z => filledDoublingPhysicalAreaWeight hd0 hd t0.val θ0 z
  have hk : 0<k := filledDoublingScale_pos hd0 hd t0.property
  have hS : MeasurableSet S := by
    have he : S={z : ℂ | k*(filledDoublingA d-t0.val)≤z.re} :=
      Set.ext (fun z => mem_filledDoublingComplexEndDomain_iff hk (t0.val,θ0) z)
    rw [he]
    exact measurableSet_le measurable_const Complex.continuous_re.measurable
  have hD : MeasurableSet D := hS.inter
    ((measurableSet_le measurable_const Complex.continuous_im.measurable).inter
      (measurableSet_le Complex.continuous_im.measurable measurable_const))
  have hiw := (filledDoublingPhysicalAreaMeasure_integrable_iff hd0 hd t0.val θ0 hS
    (fun z => K z*|values q z|)).mp hi
  have hig : IntegrableOn (fun z => (w z*K z)*|values q z|) S volume := by
    simpa only [mul_assoc] using hiw
  have hw : Measurable w := (continuous_filledDoublingPhysicalAreaWeight hd0 hd t0.val θ0).subtype_val.measurable
  obtain ⟨hip,hbound⟩ := verticalPeriodization_strip_weighted_mass_le
    (filledDoubling_physical_angular_period_ge_three hd0 hd t0) (values q) (values q).continuous hq S hS
    (by intro n z; simp only [S,mem_filledDoublingComplexEndDomain_iff hk,Complex.add_re,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero])
    (fun z => w z*K z) (hw.mul (measurable_physicalCylinderLogWeight k (t0.val,θ0) x))
    (fun z => mul_nonneg (filledDoublingPhysicalAreaWeight hd0 hd t0.val θ0 z).property
      (physicalCylinderLogWeight_nonneg k (t0.val,θ0) x z))
    (by
      intro n z
      dsimp only [w,K]
      rw [filledDoublingPhysicalAreaWeight_formula,filledDoublingPhysicalAreaWeight_formula,
        physicalCylinderLogWeight_shift hk.ne']
      simp) hig
  rw [quotient_periodized_log_area_eq hd0 hd t0 θ0 q hq x,
    filledDoublingPhysicalAreaMeasure_integral hd0 hd t0.val θ0 hD,
    filledDoublingPhysicalAreaMeasure_integral hd0 hd t0.val θ0 hS]
  simpa only [D,S,w,K,k,mul_assoc] using hbound

end Steklov.Realization.Analytic
