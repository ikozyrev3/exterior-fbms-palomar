module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import SteklovLean.Realization.Analytic.FilledDoublingAreaIntegralBound
public import SteklovLean.Realization.Analytic.VerticalPeriodizationMass
public import SteklovLean.Realization.Analytic.VerticalPeriodizationSeparation

@[expose] public section

/-! Actual parametrized area mass of the periodized residual on a physical
fundamental strip. Quotient/affine transport is not assumed. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck MeasureTheory Set

theorem filledPhysicalPeriodizedSource_area_strip_mass_le {d : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (t0 : Ici (filledDoublingA d)) (θ0 : ℝ)
    (q : Source ℂ α) (hq : ∀ z, 4≤‖z‖ → values q z=0)
    (hzero : ∀ z∈filledDoublingComplexEndDomain d (filledDoublingScale d t0.val) (t0.val,θ0),
      2≤‖z‖ → values q z=0)
    (hi : IntegrableOn (fun z => |values q z|)
      (filledDoublingComplexEndDomain d (filledDoublingScale d t0.val) (t0.val,θ0)) volume) :
    let S := filledDoublingComplexEndDomain d (filledDoublingScale d t0.val) (t0.val,θ0)
    let L := 2*Real.pi*filledDoublingScale d t0.val
    let D := {z : ℂ | z∈S ∧ 0≤z.im ∧ z.im≤L}
    let μ := filledDoublingPhysicalAreaMeasure hd0 hd t0.val θ0
    IntegrableOn (fun z => |verticalPeriodization L (values q) z|) D μ ∧
      (∫ z in D, |verticalPeriodization L (values q) z| ∂μ)≤
        (4*Real.exp 8)*(∫ z in S, |values q z| ∂volume) := by
  let S := filledDoublingComplexEndDomain d (filledDoublingScale d t0.val) (t0.val,θ0)
  let L := 2*Real.pi*filledDoublingScale d t0.val
  let D := {z : ℂ | z∈S ∧ 0≤z.im ∧ z.im≤L}
  let w : ℂ → ℝ := fun z => filledDoublingPhysicalAreaWeight hd0 hd t0.val θ0 z
  have hk := filledDoublingScale_pos hd0 hd t0.property
  have hS : MeasurableSet S := by
    have he : S={z : ℂ | filledDoublingScale d t0.val*(filledDoublingA d-t0.val)≤z.re} :=
      Set.ext (fun z => mem_filledDoublingComplexEndDomain_iff hk (t0.val,θ0) z)
    rw [he]
    exact measurableSet_le measurable_const Complex.continuous_re.measurable
  have hD : MeasurableSet D := hS.inter
    ((measurableSet_le measurable_const Complex.continuous_im.measurable).inter
      (measurableSet_le Complex.continuous_im.measurable measurable_const))
  have hw : Continuous w := (continuous_filledDoublingPhysicalAreaWeight hd0 hd t0.val θ0).subtype_val
  have hw0 (z : ℂ) : 0≤w z := (filledDoublingPhysicalAreaWeight hd0 hd t0.val θ0 z).property
  have hwi : ∀ (z : ℂ) (n : ℤ), w (z+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I)=w z := by
    intro z n
    dsimp only [w]
    rw [filledDoublingPhysicalAreaWeight_formula,filledDoublingPhysicalAreaWeight_formula]
    simp
  obtain ⟨hia,hma⟩ := filledDoubling_area_integral_le_euclidean hd0 hd t0 θ0 hS
    (fun z => |values q z|) (values q).continuous.abs.measurable hi
    (fun z hz => abs_nonneg _) (by intro z hz hz2; rw [hzero z hz hz2,abs_zero])
  have hiw := (filledDoublingPhysicalAreaMeasure_integrable_iff hd0 hd t0.val θ0 hS
    (fun z => |values q z|)).mp hia
  have heabs : (fun z : ℂ => |w z*values q z|)=(fun z => w z*|values q z|) := by
    funext z
    rw [abs_mul,abs_of_nonneg (hw0 z)]
  have hif : IntegrableOn (fun z => |w z*values q z|) S volume := by rw [heabs]; exact hiw
  have hf : ∀ z : ℂ, 4≤‖z‖ → w z*values q z=0 := by intro z hz; rw [hq z hz,mul_zero]
  have hshift : ∀ (n : ℤ) (z : ℂ), z+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I∈S ↔ z∈S := by
    intro n z
    simp only [S,mem_filledDoublingComplexEndDomain_iff hk,Complex.add_re,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero]
  obtain ⟨hip,hmp⟩ := verticalPeriodization_strip_mass_le
    (filledDoubling_physical_angular_period_ge_three hd0 hd t0) (fun z => w z*values q z)
    (hw.mul (values q).continuous) hf S hS hshift hif
  have heP : (fun z => |verticalPeriodization L (fun x => w x*values q x) z|)=
      (fun z => w z*|verticalPeriodization L (values q) z|) := by
    funext z
    rw [verticalPeriodization_radial_multiplier L w (values q) hwi z,abs_mul,abs_of_nonneg (hw0 z)]
  rw [heP] at hip hmp
  rw [heabs] at hmp
  have hpa := (filledDoublingPhysicalAreaMeasure_integrable_iff hd0 hd t0.val θ0 hD
    (fun z => |verticalPeriodization L (values q) z|)).mpr hip
  refine ⟨hpa,?_⟩
  rw [filledDoublingPhysicalAreaMeasure_integral hd0 hd t0.val θ0 hD]
  rw [← filledDoublingPhysicalAreaMeasure_integral hd0 hd t0.val θ0 hS] at hmp
  exact hmp.trans ((mul_le_mul_of_nonneg_left hma (by norm_num : (0 : ℝ)≤4)).trans_eq (by ring))


end Steklov.Realization.Analytic
