module

public import SteklovLean.Realization.Finite.GreenRemainderBound
public import SteklovLean.Realization.Finite.InteriorPolePullback

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory
open scoped Topology
namespace SteklovLean.Realization.Finite

/-- The true damped logarithm has an integrable radial logarithmic bound,
uniform in angle. No lower radial cutoff is required beyond h>0. -/
theorem dampedLogKernel_radial_log_bound {h : ℝ} (hh : 0 < h) (φ : ℝ) :
    |dampedLogKernel h φ| ≤ |Real.log h| + h + |Real.log 2| := by
  let z : ℂ := (Real.exp (-h) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)
  have hz : ‖z‖ = Real.exp (-h) := by simp [z, Complex.norm_exp, Complex.mul_re]
  have hprod : Real.exp h * Real.exp (-h) = 1 := by rw [← Real.exp_add]; simp
  have hexp := mul_le_mul_of_nonneg_right (Real.add_one_le_exp h) (Real.exp_pos (-h)).le
  rw [hprod] at hexp
  have hlo : h * Real.exp (-h) ≤ ‖1 - z‖ := by
    have hn := norm_sub_norm_le (1 : ℂ) z
    simp only [norm_one, hz] at hn
    nlinarith
  have hhi : ‖1 - z‖ ≤ 2 := by
    have hn := norm_sub_le (1 : ℂ) z
    simp only [norm_one, hz] at hn
    have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hh.le)
    linarith
  have hp : 0 < h * Real.exp (-h) := mul_pos hh (Real.exp_pos _)
  have hloglo := Real.log_le_log hp hlo
  rw [Real.log_mul (ne_of_gt hh) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at hloglo
  have hloghi := Real.log_le_log (hp.trans_le hlo) hhi
  change |Real.log ‖1 - z‖| ≤ _
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (Real.log h), abs_nonneg (Real.log 2)]
  · linarith [le_abs_self (Real.log 2), abs_nonneg (Real.log h)]

/-- Actual physical complete nonzero field is controlled by a radial
logarithm on every bounded physical strip, uniformly over all angles. -/
theorem greenAngleNonzeroSum_radial_log_majorant {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {s : ℝ} (hs : Real.artanh c < s) (R : ℝ) :
    ∃ C : ℝ, ∀ t φ : ℝ, t ∈ Icc (Real.artanh c) R → t ≠ s →
      |greenAngleNonzeroSum c t s (φ : Real.Angle)| ≤ C + |Real.log (|t - s|)| := by
  obtain ⟨B, hB⟩ := greenPositiveRemainderSum_physical_bound hc hc1 hs.le
  let L := |Real.log (1 - Real.exp (-(s - Real.artanh c)))| + |Real.log 2|
  let D := |Real.artanh c| + |R| + |s|
  refine ⟨D + |Real.log 2| + L + 2 * B, ?_⟩
  intro t φ ht hne
  have hdist : |t - s| ≤ D := by
    have htabs : |t| ≤ |Real.artanh c| + |R| := by
      rw [abs_le]
      constructor <;> linarith [neg_abs_le (Real.artanh c), le_abs_self R, abs_nonneg R,
        abs_nonneg (Real.artanh c), ht.1, ht.2]
    exact (abs_sub t s).trans (by dsimp only [D]; linarith)
  have hlog1 := dampedLogKernel_radial_log_bound (abs_pos.mpr (sub_ne_zero.mpr hne)) φ
  have hlog2 := dampedLogKernel_uniform_bound (sub_pos.mpr hs)
    (show s - Real.artanh c ≤ t + s - 2 * Real.artanh c by linarith [ht.1]) φ
  have hrem := hB t φ ht.1
  rw [greenAngleNonzeroSum_coe_log_decomposition hc hc1 ht.1 hs.le (Or.inl hne)]
  change |dampedLogKernel |t - s| φ + dampedLogKernel (t + s - 2 * Real.artanh c) φ +
    2 * greenPositiveRemainderSum c t s φ| ≤ _
  have htri := abs_add_le (dampedLogKernel |t - s| φ +
    dampedLogKernel (t + s - 2 * Real.artanh c) φ) (2 * greenPositiveRemainderSum c t s φ)
  have htri' := abs_add_le (dampedLogKernel |t - s| φ)
    (dampedLogKernel (t + s - 2 * Real.artanh c) φ)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
  dsimp only [L]
  linarith

/-- The majorant itself is genuinely integrable across the pole level. -/
theorem radial_log_majorant_intervalIntegrable (C s a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => C + |Real.log (|t - s|)|) volume a b := by
  have hlog : IntervalIntegrable (fun t : ℝ => |Real.log (|t - s|)|) volume a b := by
    simpa only [sub_add_cancel, Real.log_abs, Real.norm_eq_abs] using
      ((intervalIntegral.intervalIntegrable_log' (a := a - s) (b := b - s)).comp_sub_right s).norm
  exact intervalIntegrable_const.add hlog


/-- Product-measure integrability of the angle-independent majorant on
an arbitrary finite rectangle, including rectangles crossing t=s. -/
theorem radial_log_majorant_product_integrable (C s a b u v : ℝ) (hab : a ≤ b) :
    Integrable (fun x : ℝ × ℝ => C + |Real.log (|x.1 - s|)|)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc u v))) := by
  have hr : Integrable (fun t : ℝ => C + |Real.log (|t - s|)|) (volume.restrict (Icc a b)) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp (radial_log_majorant_intervalIntegrable C s a b)
  exact hr.comp_fst (volume.restrict (Icc u v))

/-- The COMPLETE ACTUAL I_p pullback has the same integrable radial
majorant on every bounded physical strip, including approaches from
both sides of the pole and arbitrarily small angular separation. -/
theorem interiorCylinderPolePullback_radial_log_majorant {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (p : InteriorCylinderPole c) (R : ℝ) :
    ∃ C : ℝ, ∀ t φ : ℝ, t ∈ Icc (Real.artanh c) R → t ≠ p.1.1 →
      |interiorCylinderPolePullback c p t φ| ≤ C + |Real.log (|t - p.1.1|)| := by
  obtain ⟨C, hC⟩ := greenAngleNonzeroSum_radial_log_majorant hc hc1 p.2 R
  obtain ⟨A, hA⟩ := isCompact_Icc.bddAbove_image
    ((interiorPoleZeroMode_continuous c p.1.1).abs.continuousOn :
      ContinuousOn (fun t : ℝ => |interiorPoleZeroMode c p.1.1 t|) (Icc (Real.artanh c) R))
  refine ⟨A + C, ?_⟩
  intro t φ ht hne
  have he : interiorCylinderPolePullback c p t φ = interiorPoleZeroMode c p.1.1 t +
      greenAngleNonzeroSum c t p.1.1 (φ : Real.Angle) := by
    rw [interiorCylinderPolePullback_eq_slice p ht.1 hne φ]
    dsimp only [interiorCylinderPoleField, poleAngularSlice, interiorPoleZeroMode]
    congr 1
    congr 1
    change (p.1.2 : AddCircle (2 * Real.pi)) + (φ : AddCircle (2 * Real.pi)) - p.1.2 = (φ : Real.Angle)
    abel
  rw [he]
  have hz : |interiorPoleZeroMode c p.1.1 t| ≤ A := hA (mem_image_of_mem _ ht)
  have hg := hC t φ ht hne
  exact (abs_add_le _ _).trans (by linarith)


/-- Measurability of the actual conditional source sum; this does not
assert convergence where the physical construction has not proved it. -/
theorem greenAngleNonzeroSum_measurable_real (c s : ℝ) :
    Measurable (fun x : ℝ × ℝ => greenAngleNonzeroSum c x.1 s (x.2 : Real.Angle)) := by
  have he : (fun x : ℝ × ℝ => greenAngleNonzeroSum c x.1 s (x.2 : Real.Angle)) =
      fun x : ℝ × ℝ => ∑'[SummationFilter.conditional ℕ] k : ℕ,
        2 * robinGreenCoefficient c (k + 1) x.1 s * Real.cos (((k + 1 : ℕ) : ℝ) * x.2) := by
    funext x
    exact greenAngleNonzeroSum_coe c x.1 s x.2
  rw [he]
  apply Measurable.tsum
  intro k
  exact ((continuous_const.mul ((robinGreenCoefficient_continuous_section c (k + 1) s).comp continuous_fst)).mul
    (Real.continuous_cos.comp (continuous_const.mul continuous_snd))).measurable

/-- Genuine two-dimensional L1 integrability of the COMPLETE actual I_p
on every finite physical rectangle, including rectangles through the pole.
Only the proved null radial level is omitted in the majorant comparison. -/
theorem interiorCylinderPolePullback_integrable_rectangle {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (p : InteriorCylinderPole c) (R u v : ℝ) (hR : Real.artanh c ≤ R) :
    Integrable (fun x : ℝ × ℝ => interiorCylinderPolePullback c p x.1 x.2)
      ((volume.restrict (Icc (Real.artanh c) R)).prod (volume.restrict (Icc u v))) := by
  let μ := volume.restrict (Icc (Real.artanh c) R)
  let ν := volume.restrict (Icc u v)
  have htAE : ∀ᵐ x : ℝ × ℝ ∂μ.prod ν, x.1 ∈ Icc (Real.artanh c) R := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage measurable_fst)).2
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact Filter.Eventually.of_forall (fun _ => ht)
  have hnAE : ∀ᵐ x : ℝ × ℝ ∂μ.prod ν, x.1 ≠ (p.1.1 : ℝ) := by
    apply (Measure.ae_prod_iff_ae_ae (isOpen_ne_fun continuous_fst continuous_const).measurableSet).2
    have hn : ∀ᵐ t : ℝ ∂volume, t ≠ (p.1.1 : ℝ) := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_of_ae hn] with t ht
    exact Filter.Eventually.of_forall (fun _ => ht)
  have he : (fun x : ℝ × ℝ => interiorCylinderPolePullback c p x.1 x.2) =ᵐ[μ.prod ν]
      (fun x : ℝ × ℝ => interiorPoleZeroMode c p.1.1 x.1 + greenAngleNonzeroSum c x.1 p.1.1 (x.2 : Real.Angle)) := by
    filter_upwards [htAE, hnAE] with x ht hn
    rw [interiorCylinderPolePullback_eq_slice p ht.1 hn x.2]
    dsimp only [interiorCylinderPoleField, poleAngularSlice, interiorPoleZeroMode]
    congr 1
    congr 1
    change (p.1.2 : AddCircle (2 * Real.pi)) + (x.2 : AddCircle (2 * Real.pi)) - p.1.2 = (x.2 : Real.Angle)
    abel
  have hmeas : AEStronglyMeasurable (fun x : ℝ × ℝ => interiorCylinderPolePullback c p x.1 x.2) (μ.prod ν) :=
    ((((interiorPoleZeroMode_continuous c p.1.1).comp continuous_fst).measurable.add
      (greenAngleNonzeroSum_measurable_real c p.1.1)).aestronglyMeasurable).congr he.symm
  obtain ⟨C, hC⟩ := interiorCylinderPolePullback_radial_log_majorant hc hc1 p R
  apply (radial_log_majorant_product_integrable C p.1.1 (Real.artanh c) R u v hR).mono' hmeas
  filter_upwards [htAE, hnAE] with x ht hn
  simpa only [Real.norm_eq_abs] using hC x.1 x.2 ht hn


/-- Multiplication by ANY continuous two-variable weight preserves the
actual complete-field L1 pairing on every finite physical rectangle. -/
theorem interiorCylinderPolePullback_integrable_continuous_weight {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (p : InteriorCylinderPole c) (R u v : ℝ) (hR : Real.artanh c ≤ R)
    {w : ℝ × ℝ → ℝ} (hw : Continuous w) :
    Integrable (fun x : ℝ × ℝ => interiorCylinderPolePullback c p x.1 x.2 * w x)
      ((volume.restrict (Icc (Real.artanh c) R)).prod (volume.restrict (Icc u v))) := by
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image
    (hw.norm.continuousOn : ContinuousOn (fun x => ‖w x‖) (Icc (Real.artanh c) R ×ˢ Icc u v))
  have hxAE : ∀ᵐ x : ℝ × ℝ ∂(volume.restrict (Icc (Real.artanh c) R)).prod (volume.restrict (Icc u v)),
      x ∈ Icc (Real.artanh c) R ×ˢ Icc u v := by
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
  apply (interiorCylinderPolePullback_integrable_rectangle hc hc1 p R u v hR).mul_bdd hw.aestronglyMeasurable
  filter_upwards [hxAE] with x hx
  exact hB (mem_image_of_mem _ hx)

/-- Actual product integral and both iterated orders agree for the
complete field against every continuous weight, including through the pole. -/
theorem interiorCylinderPolePullback_weighted_fubini {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (p : InteriorCylinderPole c) (R u v : ℝ) (hR : Real.artanh c ≤ R)
    {w : ℝ × ℝ → ℝ} (hw : Continuous w) :
    ((∫ x : ℝ × ℝ, interiorCylinderPolePullback c p x.1 x.2 * w x
      ∂((volume.restrict (Icc (Real.artanh c) R)).prod (volume.restrict (Icc u v)))) =
      ∫ t in Icc (Real.artanh c) R, ∫ φ in Icc u v, interiorCylinderPolePullback c p t φ * w (t, φ)) ∧
    ((∫ t in Icc (Real.artanh c) R, ∫ φ in Icc u v, interiorCylinderPolePullback c p t φ * w (t, φ)) =
      ∫ φ in Icc u v, ∫ t in Icc (Real.artanh c) R, interiorCylinderPolePullback c p t φ * w (t, φ)) := by
  have hi := interiorCylinderPolePullback_integrable_continuous_weight hc hc1 p R u v hR hw
  exact ⟨integral_prod _ hi, integral_integral_swap hi⟩

end SteklovLean.Realization.Finite


