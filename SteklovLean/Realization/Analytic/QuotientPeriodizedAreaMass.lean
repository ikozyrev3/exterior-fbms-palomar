module

public import SteklovLean.Realization.Analytic.PeriodizedPhysicalAreaMass
public import SteklovLean.Realization.Analytic.PhysicalPeriodizedIntegralTransport

@[expose] public section

/-! The true physical area mass equals the lambda-squared weighted quotient
mass: the two affine scale factors cancel explicitly. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck MeasureTheory Set

theorem quotient_periodized_area_mass_eq {d : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (t0 : Ici (filledDoublingA d)) (θ0 : ℝ)
    (q : Source ℂ α) (hq : ∀ z, 4≤‖z‖ → values q z=0) :
    let k := filledDoublingScale d t0.val
    let S := filledDoublingComplexEndDomain d k (t0.val,θ0)
    let D := {z : ℂ | z∈S ∧ 0≤z.im ∧ z.im≤2*Real.pi*k}
    (∫ p : ℝ×AddCircle (2*Real.pi), (filledDoublingScale d p.1)^2*
      |physicalCentreQuotientPeriodization k (t0.val,θ0) (values q) p|
      ∂(volume.restrict (Ici (filledDoublingA d))).prod volume)=
      ∫ z in D, |verticalPeriodization (2*Real.pi*k) (values q) z|
        ∂filledDoublingPhysicalAreaMeasure hd0 hd t0.val θ0 := by
  let k := filledDoublingScale d t0.val
  have hk : 0<k := filledDoublingScale_pos hd0 hd t0.property
  have hS : MeasurableSet (filledDoublingComplexEndDomain d k (t0.val,θ0)) := by
    have he : filledDoublingComplexEndDomain d k (t0.val,θ0)=
        {z : ℂ | k*(filledDoublingA d-t0.val)≤z.re} :=
      Set.ext (fun z => mem_filledDoublingComplexEndDomain_iff hk (t0.val,θ0) z)
    rw [he]
    exact measurableSet_le measurable_const Complex.continuous_re.measurable
  have hD : MeasurableSet {z : ℂ | z∈filledDoublingComplexEndDomain d k (t0.val,θ0) ∧
      0≤z.im ∧ z.im≤2*Real.pi*k} := hS.inter
    ((measurableSet_le measurable_const Complex.continuous_im.measurable).inter
      (measurableSet_le Complex.continuous_im.measurable measurable_const))
  dsimp only
  rw [physicalCentre_quotient_periodized_mass_integral hk (t0.val,θ0) (values q) (values q).continuous hq
    (fun t => (filledDoublingScale d t)^2) (by unfold filledDoublingScale; fun_prop),
    filledDoublingPhysicalAreaMeasure_integral hd0 hd t0.val θ0 hD,← integral_const_mul]
  apply setIntegral_congr_fun hD
  intro z hz
  dsimp only
  rw [filledDoublingPhysicalAreaWeight_formula]
  have halg (a b P : ℝ) (hb : b≠0) : (b⁻¹)^2*(a^2*P)=(a^2/b^2)*P := by
    field_simp
  exact halg _ _ _ hk.ne'

theorem quotient_periodized_area_mass_integrable {d : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (t0 : Ici (filledDoublingA d)) (θ0 : ℝ)
    (q : Source ℂ α) (hq : ∀ z, 4≤‖z‖ → values q z=0)
    (hzero : ∀ z∈filledDoublingComplexEndDomain d (filledDoublingScale d t0.val) (t0.val,θ0),
      2≤‖z‖ → values q z=0)
    (hi : IntegrableOn (fun z => |values q z|)
      (filledDoublingComplexEndDomain d (filledDoublingScale d t0.val) (t0.val,θ0)) volume) :
    Integrable (fun p : ℝ×AddCircle (2*Real.pi) => (filledDoublingScale d p.1)^2*
      |physicalCentreQuotientPeriodization (filledDoublingScale d t0.val) (t0.val,θ0) (values q) p|)
      ((volume.restrict (Ici (filledDoublingA d))).prod volume) := by
  let k := filledDoublingScale d t0.val
  let D := {z : ℂ | z∈filledDoublingComplexEndDomain d k (t0.val,θ0) ∧
    0≤z.im ∧ z.im≤2*Real.pi*k}
  have hk : 0<k := filledDoublingScale_pos hd0 hd t0.property
  have hD : MeasurableSet D := by
    dsimp only [D]
    simp only [mem_filledDoublingComplexEndDomain_iff hk]
    exact (measurableSet_le measurable_const Complex.continuous_re.measurable).inter
      ((measurableSet_le measurable_const Complex.continuous_im.measurable).inter
        (measurableSet_le Complex.continuous_im.measurable measurable_const))
  have hia := (filledPhysicalPeriodizedSource_area_strip_mass_le hd0 hd t0 θ0 q hq hzero hi).1
  have hiw := (filledDoublingPhysicalAreaMeasure_integrable_iff hd0 hd t0.val θ0 hD
    (fun z => |verticalPeriodization (2*Real.pi*k) (values q) z|)).mp hia
  have hig : IntegrableOn (fun z : ℂ =>
      (filledDoublingScale d (t0.val+z.re/k))^2*
        |verticalPeriodization (2*Real.pi*k) (values q) z|) D volume := by
    have h := hiw.const_mul (k^2)
    change IntegrableOn _ D volume at h
    convert h using 1
    funext z
    rw [filledDoublingPhysicalAreaWeight_formula]
    dsimp only [k]
    field_simp [(filledDoublingScale_pos hd0 hd t0.property).ne']
  apply physicalCentre_quotient_end_integrable hk (t0.val,θ0) _
    ((((by unfold filledDoublingScale; fun_prop) : Continuous (fun p : ℝ×AddCircle (2*Real.pi) =>
      (filledDoublingScale d p.1)^2)).mul
      (continuous_physicalCentreQuotientPeriodization hk (t0.val,θ0) (values q) (values q).continuous hq).abs).measurable)
    _ hig
  intro p
  have hr : t0.val+(physicalCentreMeasureCoordinates k (t0.val,θ0) p).re/k=p.1 := by
    change t0.val+k*(p.1-t0.val)/k=p.1
    field_simp [hk.ne']
    ring
  change (filledDoublingScale d p.1)^2*_= (filledDoublingScale d
    (t0.val+(physicalCentreMeasureCoordinates k (t0.val,θ0) p).re/k))^2*_
  rw [hr]
  rfl

theorem quotient_periodized_area_mass_le {d : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (t0 : Ici (filledDoublingA d)) (θ0 : ℝ)
    (q : Source ℂ α) (hq : ∀ z, 4≤‖z‖ → values q z=0)
    (hzero : ∀ z∈filledDoublingComplexEndDomain d (filledDoublingScale d t0.val) (t0.val,θ0),
      2≤‖z‖ → values q z=0)
    (hi : IntegrableOn (fun z => |values q z|)
      (filledDoublingComplexEndDomain d (filledDoublingScale d t0.val) (t0.val,θ0)) volume) :
    (∫ p : ℝ×AddCircle (2*Real.pi), (filledDoublingScale d p.1)^2*
      |physicalCentreQuotientPeriodization (filledDoublingScale d t0.val) (t0.val,θ0) (values q) p|
      ∂(volume.restrict (Ici (filledDoublingA d))).prod volume)≤
      (4*Real.exp 8)*(∫ z in filledDoublingComplexEndDomain d (filledDoublingScale d t0.val) (t0.val,θ0),
        |values q z| ∂volume) := by
  rw [quotient_periodized_area_mass_eq hd0 hd t0 θ0 q hq]
  exact (filledPhysicalPeriodizedSource_area_strip_mass_le hd0 hd t0 θ0 q hq hzero hi).2

end Steklov.Realization.Analytic
