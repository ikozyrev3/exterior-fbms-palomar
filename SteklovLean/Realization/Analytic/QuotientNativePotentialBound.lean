module

public import SteklovLean.Realization.Analytic.QuotientLogPotentialIntegrability
public import SteklovLean.Realization.Analytic.QuotientPeriodizedNativeMass
public import SteklovLean.Realization.Analytic.QuotientPeriodizedPotentialBound

@[expose] public section

/-! Inverse-Omega conversion of actual weighted cylinder potentials. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck MeasureTheory Set

theorem filledNativeToCylinder_weighted_mass_le {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (P W : ℝ×AddCircle (2*Real.pi) → ℝ) (hP : Measurable P) (hW : Measurable W)
    (hW0 : ∀ p, 0≤W p)
    (hi : Integrable (fun p => (filledDoublingScale d p.1)^2*W p*|P p|)
      ((volume.restrict (Ici (filledDoublingA d))).prod volume)) :
    let μ := (volume.restrict (Ici (filledDoublingA d))).prod (volume : Measure (AddCircle (2*Real.pi)))
    Integrable (fun p => W p*|filledNativeToCylinderFactor d p.1*P p|) μ ∧
      (∫ p, W p*|filledNativeToCylinderFactor d p.1*P p| ∂μ)≤
        3*(∫ p, (filledDoublingScale d p.1)^2*W p*|P p| ∂μ) := by
  let μ := (volume.restrict (Ici (filledDoublingA d))).prod (volume : Measure (AddCircle (2*Real.pi)))
  have hF : Continuous (fun p : ℝ×AddCircle (2*Real.pi) => filledNativeToCylinderFactor d p.1) :=
    (((by unfold filledDoublingScale; fun_prop) : Continuous (filledDoublingScale d)).pow 2).mul
      (Real.continuous_exp.comp (contDiff_filledDoublingGlobalLogWeight hd0 hd).continuous) |>.comp continuous_fst
  have ha : ∀ᵐ p ∂μ, filledDoublingA d≤p.1 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const measurable_fst)).mpr
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    exact Filter.Eventually.of_forall (fun θ => ht)
  have hdom : ∀ᵐ p ∂μ, W p*|filledNativeToCylinderFactor d p.1*P p|≤
      3*((filledDoublingScale d p.1)^2*W p*|P p|) := by
    filter_upwards [ha] with p hp
    have hb := filledNativeToCylinderFactor_bounds hd0 hd hp
    calc
      _ = filledNativeToCylinderFactor d p.1*(W p*|P p|) := by
        rw [abs_mul,abs_of_nonneg hb.1]; ring
      _ ≤ (3*(filledDoublingScale d p.1)^2)*(W p*|P p|) :=
        mul_le_mul_of_nonneg_right hb.2 (mul_nonneg (hW0 p) (abs_nonneg _))
      _ = _ := by ring
  have hi3 := hi.const_mul 3
  have hif : Integrable (fun p => W p*|filledNativeToCylinderFactor d p.1*P p|) μ := by
    apply hi3.mono' (hW.mul (hF.measurable.mul hP).norm).aestronglyMeasurable
    filter_upwards [hdom] with p hp
    simpa only [Pi.mul_apply,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hW0 p) (abs_nonneg _))] using hp
  refine ⟨hif, ?_⟩
  calc
    _ ≤ ∫ p, 3*((filledDoublingScale d p.1)^2*W p*|P p|) ∂μ := integral_mono_ae hif hi3 hdom
    _ = _ := integral_const_mul _ _

theorem quotient_native_log_potential_bound {d : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (t0 : Ici (filledDoublingA d)) (θ0 : ℝ)
    (q : Source ℂ α) (hint : Integrable (fun z : ℂ => |values q z|) volume)
    {R C N M : ℝ} (hR : 0<R) (hC : 0≤C) (hN : 0≤N)
    (hq : ∀ z, |values q z|≤(C/R)*N)
    (hsupp : ∀ z, 4≤‖z‖ → values q z=0)
    (hzero : ∀ z∈filledDoublingComplexEndDomain d (filledDoublingScale d t0.val) (t0.val,θ0),
      2≤‖z‖ → values q z=0)
    (hmass : (∫ z in filledDoublingComplexEndDomain d (filledDoublingScale d t0.val) (t0.val,θ0),
      |values q z| ∂volume)≤M)
    (x : ℂ) (hx : ‖x‖≤2) :
    let k := filledDoublingScale d t0.val
    let X := physicalCentreCylinderProjection k (t0.val,θ0) x
    let P := physicalCentreQuotientPeriodization k (t0.val,θ0) (values q)
    let μ := (volume.restrict (Ici (filledDoublingA d))).prod (volume : Measure (AddCircle (2*Real.pi)))
    let B := Real.pi*C*R*(3+|Real.log R|)*N+
      (1+|Real.log R|+Real.log (4+2*Real.pi*k))*M
    let H := 3*B+(|Real.log k|+Real.log 2)*M
    Integrable (fun p => |Real.log (dist X p)| *|filledNativeToCylinderFactor d p.1*P p|) μ ∧
      (∫ p, |Real.log (dist X p)| *|filledNativeToCylinderFactor d p.1*P p| ∂μ)≤
        (12*Real.exp 8)*H := by
  let k := filledDoublingScale d t0.val
  let X := physicalCentreCylinderProjection k (t0.val,θ0) x
  let P := physicalCentreQuotientPeriodization k (t0.val,θ0) (values q)
  obtain ⟨hiA,hbound⟩ := quotient_periodized_log_potential_bound hd0 hd t0 θ0 q hint
    hR hC hN hq hsupp hzero hmass x hx
  have hiQ := quotient_periodized_log_area_integrable hd0 hd t0 θ0 q hsupp X hiA
  have hP : Measurable P := (continuous_physicalCentreQuotientPeriodization
    (filledDoublingScale_pos hd0 hd t0.property) (t0.val,θ0) (values q) (values q).continuous hsupp).measurable
  have hW : Measurable (fun p : ℝ×AddCircle (2*Real.pi) => |Real.log (dist X p)|) :=
    ((continuous_const.dist continuous_id).measurable.log).norm
  obtain ⟨hif,hf⟩ := filledNativeToCylinder_weighted_mass_le hd0 hd P _ hP hW
    (fun p => abs_nonneg _) hiQ
  refine ⟨hif, ?_⟩
  have h := hf.trans (mul_le_mul_of_nonneg_left hbound (by norm_num : (0 : ℝ)≤3))
  apply h.trans_eq
  ring

end Steklov.Realization.Analytic
