module

public import SteklovLean.Realization.Analytic.FilledPeriodizedCylinderForcing
public import SteklovLean.Realization.Analytic.QuotientPeriodizedAreaMass

@[expose] public section

/-! Mass of the actual unconjugated cylinder forcing, including inverse Omega. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck MeasureTheory Set

theorem filledNativeToCylinderFactor_bounds {d t : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (ht : filledDoublingA d≤t) :
    0≤filledNativeToCylinderFactor d t ∧
      filledNativeToCylinderFactor d t≤3*(filledDoublingScale d t)^2 := by
  rw [filledNativeToCylinderFactor_eq hd0 hd t 0]
  have hp := filledDoublingArticleOmega_pos hd0 hd (t,0)
  have hb := (filledDoublingArticleOmega_uniform_bounds hd0 hd (t,0) ht).1
  refine ⟨div_nonneg (sq_nonneg _) hp.le, (div_le_iff₀ hp).mpr ?_⟩
  nlinarith [sq_nonneg (filledDoublingScale d t),
    mul_nonneg (sq_nonneg (filledDoublingScale d t)) (by linarith : 0≤3*filledDoublingArticleOmega d (t,0)-1)]

theorem quotient_periodized_native_mass {d : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (t0 : Ici (filledDoublingA d)) (θ0 : ℝ)
    (q : Source ℂ α) (hq : ∀ z, 4≤‖z‖ → values q z=0)
    (hzero : ∀ z∈filledDoublingComplexEndDomain d (filledDoublingScale d t0.val) (t0.val,θ0),
      2≤‖z‖ → values q z=0)
    (hi : IntegrableOn (fun z => |values q z|)
      (filledDoublingComplexEndDomain d (filledDoublingScale d t0.val) (t0.val,θ0)) volume) :
    let μ := (volume.restrict (Ici (filledDoublingA d))).prod (volume : Measure (AddCircle (2*Real.pi)))
    let P := physicalCentreQuotientPeriodization (filledDoublingScale d t0.val) (t0.val,θ0) (values q)
    Integrable (fun p => |filledNativeToCylinderFactor d p.1*P p|) μ ∧
      (∫ p, |filledNativeToCylinderFactor d p.1*P p| ∂μ)≤
        (12*Real.exp 8)*(∫ z in filledDoublingComplexEndDomain d (filledDoublingScale d t0.val) (t0.val,θ0),
          |values q z| ∂volume) := by
  let μ := (volume.restrict (Ici (filledDoublingA d))).prod (volume : Measure (AddCircle (2*Real.pi)))
  let P := physicalCentreQuotientPeriodization (filledDoublingScale d t0.val) (t0.val,θ0) (values q)
  have hk := filledDoublingScale_pos hd0 hd t0.property
  have hP : Continuous P := continuous_physicalCentreQuotientPeriodization hk (t0.val,θ0)
    (values q) (values q).continuous hq
  have hF : Continuous (fun p : ℝ×AddCircle (2*Real.pi) => filledNativeToCylinderFactor d p.1) :=
    (((by unfold filledDoublingScale; fun_prop) : Continuous (filledDoublingScale d)).pow 2).mul
      (Real.continuous_exp.comp (contDiff_filledDoublingGlobalLogWeight hd0 hd).continuous) |>.comp continuous_fst
  have ha : ∀ᵐ p ∂μ, filledDoublingA d≤p.1 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const measurable_fst)).mpr
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    exact Filter.Eventually.of_forall (fun θ => ht)
  have hdom : ∀ᵐ p ∂μ, |filledNativeToCylinderFactor d p.1*P p|≤
      3*((filledDoublingScale d p.1)^2*|P p|) := by
    filter_upwards [ha] with p hp
    have hb := filledNativeToCylinderFactor_bounds hd0 hd hp
    rw [abs_mul,abs_of_nonneg hb.1]
    nlinarith [mul_le_mul_of_nonneg_right hb.2 (abs_nonneg (P p))]
  have hi3 := (quotient_periodized_area_mass_integrable hd0 hd t0 θ0 q hq hzero hi).const_mul 3
  have hif : Integrable (fun p => |filledNativeToCylinderFactor d p.1*P p|) μ :=
    hi3.mono' (hF.mul hP).abs.measurable.aestronglyMeasurable (by simpa only [Real.norm_eq_abs,abs_abs] using hdom)
  refine ⟨hif, ?_⟩
  calc
    _ ≤ ∫ p, 3*((filledDoublingScale d p.1)^2*|P p|) ∂μ := integral_mono_ae hif hi3 hdom
    _ = 3*(∫ p, (filledDoublingScale d p.1)^2*|P p| ∂μ) := integral_const_mul _ _
    _ ≤ 3*((4*Real.exp 8)*(∫ z in filledDoublingComplexEndDomain d (filledDoublingScale d t0.val) (t0.val,θ0),
        |values q z| ∂volume)) := mul_le_mul_of_nonneg_left
          (quotient_periodized_area_mass_le hd0 hd t0 θ0 q hq hzero hi) (by norm_num)
    _ = _ := by ring

end Steklov.Realization.Analytic
