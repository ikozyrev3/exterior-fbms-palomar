module

public import SteklovLean.Realization.Analytic.FilledDoublingPhysicalAreaMeasure
public import SteklovLean.Realization.Analytic.PhysicalCylinderLogWeight
public import SteklovLean.Realization.Analytic.PhysicalPeriodizedIntegralTransport
public import SteklovLean.Realization.Analytic.VerticalPeriodizationSeparation
public import SteklovLean.Realization.Analytic.VerticalPeriodizationWeightedMass

@[expose] public section

/-! Genuine integrability of the periodized cylinder logarithmic potential. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck MeasureTheory Set

theorem physical_periodized_log_area_integrable {d : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (t0 : Ici (filledDoublingA d)) (θ0 : ℝ)
    (q : Source ℂ α) (hq : ∀ z, 4≤‖z‖ → values q z=0)
    (x : ℝ×AddCircle (2*Real.pi))
    (hi : IntegrableOn (fun z => physicalCylinderLogWeight (filledDoublingScale d t0.val)
      (t0.val,θ0) x z*|values q z|)
      (filledDoublingComplexEndDomain d (filledDoublingScale d t0.val) (t0.val,θ0))
      (filledDoublingPhysicalAreaMeasure hd0 hd t0.val θ0)) :
    let k := filledDoublingScale d t0.val
    let D := {z : ℂ | z∈filledDoublingComplexEndDomain d k (t0.val,θ0) ∧
      0≤z.im ∧ z.im≤2*Real.pi*k}
    IntegrableOn (fun z => physicalCylinderLogWeight k (t0.val,θ0) x z*
      |verticalPeriodization (2*Real.pi*k) (values q) z|) D
      (filledDoublingPhysicalAreaMeasure hd0 hd t0.val θ0) := by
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
  apply (filledDoublingPhysicalAreaMeasure_integrable_iff hd0 hd t0.val θ0 hD
    (fun z => K z*|verticalPeriodization (2*Real.pi*k) (values q) z|)).mpr
  simpa only [D,S,w,K,k,mul_assoc] using hip

theorem quotient_periodized_log_area_integrable {d : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (t0 : Ici (filledDoublingA d)) (θ0 : ℝ)
    (q : Source ℂ α) (hq : ∀ z, 4≤‖z‖ → values q z=0)
    (x : ℝ×AddCircle (2*Real.pi))
    (hi : IntegrableOn (fun z => physicalCylinderLogWeight (filledDoublingScale d t0.val)
      (t0.val,θ0) x z*|values q z|)
      (filledDoublingComplexEndDomain d (filledDoublingScale d t0.val) (t0.val,θ0))
      (filledDoublingPhysicalAreaMeasure hd0 hd t0.val θ0)) :
    Integrable (fun p : ℝ×AddCircle (2*Real.pi) =>
      (filledDoublingScale d p.1)^2*|Real.log (dist x p)| *
        |physicalCentreQuotientPeriodization (filledDoublingScale d t0.val) (t0.val,θ0) (values q) p|)
      ((volume.restrict (Ici (filledDoublingA d))).prod volume) := by
  let k := filledDoublingScale d t0.val
  let base := (t0.val,θ0)
  let K := physicalCylinderLogWeight k base x
  let D := {z : ℂ | z∈filledDoublingComplexEndDomain d k base ∧
    0≤z.im ∧ z.im≤2*Real.pi*k}
  have hk : 0<k := filledDoublingScale_pos hd0 hd t0.property
  have hD : MeasurableSet D := by
    dsimp only [D]
    simp only [mem_filledDoublingComplexEndDomain_iff hk]
    exact (measurableSet_le measurable_const Complex.continuous_re.measurable).inter
      ((measurableSet_le measurable_const Complex.continuous_im.measurable).inter
        (measurableSet_le Complex.continuous_im.measurable measurable_const))
  have hiP := physical_periodized_log_area_integrable hd0 hd t0 θ0 q hq x hi
  have hiw := (filledDoublingPhysicalAreaMeasure_integrable_iff hd0 hd t0.val θ0 hD
    (fun z => K z*|verticalPeriodization (2*Real.pi*k) (values q) z|)).mp hiP
  have hiG : IntegrableOn (fun z : ℂ => (filledDoublingScale d (base.1+z.re/k))^2*
      (K z*|verticalPeriodization (2*Real.pi*k) (values q) z|)) D volume := by
    have h := hiw.const_mul (k^2)
    change IntegrableOn _ D volume at h
    convert h using 1
    funext z
    rw [filledDoublingPhysicalAreaWeight_formula]
    dsimp only [base,k]
    field_simp [(filledDoublingScale_pos hd0 hd t0.property).ne']
  have hscale : Continuous (filledDoublingScale d) := by unfold filledDoublingScale; fun_prop
  have hP := continuous_physicalCentreQuotientPeriodization hk base (values q) (values q).continuous hq
  have hW : Measurable (fun p : ℝ×AddCircle (2*Real.pi) => |Real.log (dist x p)|) :=
    ((continuous_const.dist continuous_id).measurable.log).norm
  apply physicalCentre_quotient_end_integrable hk base _
    ((((hscale.comp continuous_fst).pow 2).measurable.mul hW).mul hP.abs.measurable) _ hiG
  intro p
  have hr : base.1+(physicalCentreMeasureCoordinates k base p).re/k=p.1 := by
    change base.1+k*(p.1-base.1)/k=p.1
    field_simp [hk.ne']
    ring
  dsimp only [K,physicalCylinderLogWeight]
  rw [physicalCentreCylinderProjection_coordinates hk.ne',hr]
  change (filledDoublingScale d p.1)^2*|Real.log (dist x (cylinderQuotientProjection p))| *
      |physicalCentreQuotientPeriodization k base (values q) (cylinderQuotientProjection p)|=
    (filledDoublingScale d p.1)^2*(|Real.log (dist x (cylinderQuotientProjection p))| *
      |verticalPeriodization (2*Real.pi*k) (values q) (physicalCentreMeasureCoordinates k base p)|)
  rw [mul_assoc]
  rfl

end Steklov.Realization.Analytic
