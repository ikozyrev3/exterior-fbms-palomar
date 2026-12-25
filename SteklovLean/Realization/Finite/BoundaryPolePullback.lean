module

public import SteklovLean.Realization.Finite.AngularFourierCoefficients
public import SteklovLean.Realization.Finite.PoleLogMajorant

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory
open scoped Topology Distributions ContDiff
namespace SteklovLean.Realization.Finite
open FraserSargentProperEmbedding (HalfCylinder)

/-- Actual source boundary field, extended at its single omitted pole solely
for integration. Every other point retains its native field value. -/
def boundaryCylinderPoleFieldExtension (c : ℝ) (ϑ : AddCircle (2 * Real.pi))
    (q : HalfCylinder (Real.artanh c)) : ℝ := by
  classical
  exact if h : q = boundaryCylinderPoint c ϑ then 0 else boundaryCylinderPoleField c ϑ ⟨q, h⟩

/-- Pullback of the ACTUAL boundary field based at its native pole angle. -/
def boundaryCylinderPolePullback (c : ℝ) (ϑ : AddCircle (2 * Real.pi)) (t φ : ℝ) : ℝ := by
  classical
  exact if ht : Real.artanh c ≤ t then
    boundaryCylinderPoleFieldExtension c ϑ (⟨t, ht⟩, ϑ + (φ : AddCircle (2 * Real.pi))) else 0

theorem boundaryCylinderPolePullback_eq_slice {c : ℝ} (ϑ : AddCircle (2 * Real.pi))
    {t : ℝ} (ht : Real.artanh c < t) (φ : ℝ) :
    boundaryCylinderPolePullback c ϑ t φ = boundaryCylinderPoleField c ϑ
      (poleAngularSlice (boundaryCylinderPoint c ϑ) ⟨t, ht.le⟩ (ne_of_gt ht) φ) := by
  have hq : (⟨t, ht.le⟩, ϑ + (φ : AddCircle (2 * Real.pi))) ≠ boundaryCylinderPoint c ϑ := by
    intro he
    exact (ne_of_gt ht) (congrArg (fun q : HalfCylinder (Real.artanh c) => (q.1 : ℝ)) he)
  rw [boundaryCylinderPolePullback, dite_eq_left ht.le, boundaryCylinderPoleFieldExtension,
    dite_eq_right hq]
  rfl

theorem boundaryCylinderPolePullback_periodic (c : ℝ) (ϑ : AddCircle (2 * Real.pi)) (t : ℝ) :
    Function.Periodic (boundaryCylinderPolePullback c ϑ t) (2 * Real.pi) := by
  intro φ
  have hcircle : ((φ + 2 * Real.pi : ℝ) : AddCircle (2 * Real.pi)) = (φ : AddCircle (2 * Real.pi)) := by
    change ((φ + 2 * Real.pi : ℝ) : Real.Angle) = (φ : Real.Angle)
    rw [Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]
  unfold boundaryCylinderPolePullback
  split_ifs <;> simp only [hcircle]

/-- Exact coefficient normalization, derived from the convergent ACTUAL
source series; criticality need not be nonzero for this algebraic identity. -/
theorem boundaryCylinderPolePullback_formula {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (ϑ : AddCircle (2 * Real.pi)) {t : ℝ} (ht : Real.artanh c < t) (φ : ℝ) :
    boundaryCylinderPolePullback c ϑ t φ = radialW t / (2 * criticality c) +
      (1 / 2 : ℝ) * greenAngleNonzeroSum c t (Real.artanh c) (φ : Real.Angle) := by
  rw [boundaryCylinderPolePullback_eq_slice ϑ ht φ, boundaryCylinderPoleField,
    (boundaryCylinderPoleField_modes_hasSum hc hc1 ϑ _).tsum_eq]
  dsimp only [poleAngularSlice, boundaryCylinderPoint]
  have ha : (ϑ + (φ : AddCircle (2 * Real.pi)) : AddCircle (2 * Real.pi)) - ϑ =
      (φ : Real.Angle) := by abel
  rw [ha]
  ring

theorem boundaryCylinderPolePullback_continuous_angle {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (ϑ : AddCircle (2 * Real.pi)) {t : ℝ} (ht : Real.artanh c < t) :
    Continuous (boundaryCylinderPolePullback c ϑ t) := by
  have he := funext (boundaryCylinderPolePullback_formula hc hc1 ϑ ht)
  rw [he]
  exact continuous_const.add (continuous_const.mul
    (greenAngleNonzeroSum_continuous_real hc hc1 ht.le le_rfl (ne_of_gt ht)))

/-- At a boundary source the direct and reflected logarithms coincide.
Their factor two cancels the actual boundary-field factor one half. -/
theorem boundaryCylinderPolePullback_log_decomposition {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (ϑ : AddCircle (2 * Real.pi)) {t : ℝ} (ht : Real.artanh c < t) (φ : ℝ) :
    boundaryCylinderPolePullback c ϑ t φ = radialW t / (2 * criticality c) +
      dampedLogKernel (t - Real.artanh c) φ +
      greenPositiveRemainderSum c t (Real.artanh c) φ := by
  rw [boundaryCylinderPolePullback_formula hc hc1 ϑ ht φ,
    greenAngleNonzeroSum_coe_log_decomposition hc hc1 ht.le le_rfl (Or.inl (ne_of_gt ht)),
    abs_of_pos (sub_pos.mpr ht)]
  have he : t + Real.artanh c - 2 * Real.artanh c = t - Real.artanh c := by ring
  rw [he]
  unfold greenPositiveRemainderSum
  ring

/-- Integrable logarithmic control on the COMPLETE actual field, uniformly
in ALL angular representatives and arbitrarily close to the boundary pole. -/
theorem boundaryCylinderPolePullback_radial_log_majorant {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (ϑ : AddCircle (2 * Real.pi)) (R : ℝ) :
    ∃ C : ℝ, ∀ t φ : ℝ, t ∈ Icc (Real.artanh c) R → Real.artanh c < t →
      |boundaryCylinderPolePullback c ϑ t φ| ≤ C + |Real.log (|t - Real.artanh c|)| := by
  obtain ⟨B, hB⟩ := greenPositiveRemainderSum_physical_bound hc hc1 (s := Real.artanh c) le_rfl
  obtain ⟨A, hA⟩ := isCompact_Icc.bddAbove_image
    (((radialW_contDiff.continuous.div_const (2 * criticality c)).abs).continuousOn :
      ContinuousOn (fun t : ℝ => |radialW t / (2 * criticality c)|) (Icc (Real.artanh c) R))
  refine ⟨A + (R - Real.artanh c) + |Real.log 2| + B, ?_⟩
  intro t φ ht hpos
  rw [boundaryCylinderPolePullback_log_decomposition hc hc1 ϑ hpos φ,
    abs_of_pos (sub_pos.mpr hpos)]
  have hz := hA (mem_image_of_mem _ ht)
  have hl := dampedLogKernel_radial_log_bound (sub_pos.mpr hpos) φ
  have hr := hB t φ ht.1
  have htri := (abs_add_le (radialW t / (2 * criticality c) +
    dampedLogKernel (t - Real.artanh c) φ) (greenPositiveRemainderSum c t (Real.artanh c) φ))
  have htri' := abs_add_le (radialW t / (2 * criticality c)) (dampedLogKernel (t - Real.artanh c) φ)
  linarith [ht.2]

/-- Genuine two-dimensional L1 integrability on every finite physical
rectangle, including the boundary pole. The only omitted comparison level
is t=t0, proved null for the actual product Lebesgue measure. -/
theorem boundaryCylinderPolePullback_integrable_rectangle {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (ϑ : AddCircle (2 * Real.pi)) (R u v : ℝ) (hR : Real.artanh c ≤ R) :
    Integrable (fun x : ℝ × ℝ => boundaryCylinderPolePullback c ϑ x.1 x.2)
      ((volume.restrict (Icc (Real.artanh c) R)).prod (volume.restrict (Icc u v))) := by
  let μ := volume.restrict (Icc (Real.artanh c) R)
  let ν := volume.restrict (Icc u v)
  have htAE : ∀ᵐ x : ℝ × ℝ ∂μ.prod ν, x.1 ∈ Icc (Real.artanh c) R := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage measurable_fst)).2
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact Filter.Eventually.of_forall (fun _ => ht)
  have hnAE : ∀ᵐ x : ℝ × ℝ ∂μ.prod ν, x.1 ≠ Real.artanh c := by
    apply (Measure.ae_prod_iff_ae_ae (isOpen_ne_fun continuous_fst continuous_const).measurableSet).2
    have hn : ∀ᵐ t : ℝ ∂volume, t ≠ Real.artanh c := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_of_ae hn] with t ht
    exact Filter.Eventually.of_forall (fun _ => ht)
  have he : (fun x : ℝ × ℝ => boundaryCylinderPolePullback c ϑ x.1 x.2) =ᵐ[μ.prod ν]
      (fun x : ℝ × ℝ => radialW x.1 / (2 * criticality c) +
        (1 / 2 : ℝ) * greenAngleNonzeroSum c x.1 (Real.artanh c) (x.2 : Real.Angle)) := by
    filter_upwards [htAE, hnAE] with x ht hn
    exact boundaryCylinderPolePullback_formula hc hc1 ϑ (lt_of_le_of_ne ht.1 hn.symm) x.2
  have hmeas : AEStronglyMeasurable (fun x : ℝ × ℝ => boundaryCylinderPolePullback c ϑ x.1 x.2)
      (μ.prod ν) :=
    ((((radialW_contDiff.continuous.comp continuous_fst).div_const _).measurable.add
      (measurable_const.mul (greenAngleNonzeroSum_measurable_real c (Real.artanh c)))).aestronglyMeasurable).congr he.symm
  obtain ⟨C, hC⟩ := boundaryCylinderPolePullback_radial_log_majorant hc hc1 ϑ R
  apply (radial_log_majorant_product_integrable C (Real.artanh c) (Real.artanh c) R u v hR).mono' hmeas
  filter_upwards [htAE, hnAE] with x ht hn
  simpa only [Real.norm_eq_abs] using hC x.1 x.2 ht (lt_of_le_of_ne ht.1 hn.symm)

/-- Every continuous two-variable weight gives an actual L1 pairing with
the COMPLETE boundary field on each compact physical rectangle. -/
theorem boundaryCylinderPolePullback_integrable_continuous_weight {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (ϑ : AddCircle (2 * Real.pi)) (R u v : ℝ) (hR : Real.artanh c ≤ R)
    {w : ℝ × ℝ → ℝ} (hw : Continuous w) :
    Integrable (fun x : ℝ × ℝ => boundaryCylinderPolePullback c ϑ x.1 x.2 * w x)
      ((volume.restrict (Icc (Real.artanh c) R)).prod (volume.restrict (Icc u v))) := by
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image
    (hw.norm.continuousOn : ContinuousOn (fun x => ‖w x‖) (Icc (Real.artanh c) R ×ˢ Icc u v))
  have hxAE : ∀ᵐ x : ℝ × ℝ ∂(volume.restrict (Icc (Real.artanh c) R)).prod (volume.restrict (Icc u v)),
      x ∈ Icc (Real.artanh c) R ×ˢ Icc u v := by
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
  apply (boundaryCylinderPolePullback_integrable_rectangle hc hc1 ϑ R u v hR).mul_bdd hw.aestronglyMeasurable
  filter_upwards [hxAE] with x hx
  exact hB (mem_image_of_mem _ hx)

/-- Fubini for the actual field, including its boundary singularity, with
both iterated orders and the literal product measure explicit. -/
theorem boundaryCylinderPolePullback_weighted_fubini {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (ϑ : AddCircle (2 * Real.pi)) (R u v : ℝ) (hR : Real.artanh c ≤ R)
    {w : ℝ × ℝ → ℝ} (hw : Continuous w) :
    ((∫ x : ℝ × ℝ, boundaryCylinderPolePullback c ϑ x.1 x.2 * w x
      ∂((volume.restrict (Icc (Real.artanh c) R)).prod (volume.restrict (Icc u v)))) =
      ∫ t in Icc (Real.artanh c) R, ∫ φ in Icc u v, boundaryCylinderPolePullback c ϑ t φ * w (t, φ)) ∧
    ((∫ t in Icc (Real.artanh c) R, ∫ φ in Icc u v, boundaryCylinderPolePullback c ϑ t φ * w (t, φ)) =
      ∫ φ in Icc u v, ∫ t in Icc (Real.artanh c) R, boundaryCylinderPolePullback c ϑ t φ * w (t, φ)) := by
  have hi := boundaryCylinderPolePullback_integrable_continuous_weight hc hc1 ϑ R u v hR hw
  exact ⟨integral_prod _ hi, integral_integral_swap hi⟩

/-- Exact positive cos projection of the COMPLETE actual boundary field. -/
theorem boundaryCylinderPolePullback_cos_projection {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (ϑ : AddCircle (2 * Real.pi)) {t : ℝ} (ht : Real.artanh c < t) (n : ℕ) :
    (∫ φ : ℝ in 0..2 * Real.pi, boundaryCylinderPolePullback c ϑ t φ *
      Real.cos (((n + 1 : ℕ) : ℝ) * φ)) = Real.pi * robinGreenCoefficient c (n + 1) t (Real.artanh c) := by
  have hw : Continuous (fun φ : ℝ => Real.cos (((n + 1 : ℕ) : ℝ) * φ)) := by fun_prop
  have hzero : IntervalIntegrable (fun φ : ℝ => radialW t / (2 * criticality c) *
      Real.cos (((n + 1 : ℕ) : ℝ) * φ)) volume 0 (2 * Real.pi) :=
    (continuous_const.mul hw).intervalIntegrable _ _
  have hsum : IntervalIntegrable (fun φ : ℝ => (1 / 2 : ℝ) *
      (greenAngleNonzeroSum c t (Real.artanh c) (φ : Real.Angle) *
        Real.cos (((n + 1 : ℕ) : ℝ) * φ))) volume 0 (2 * Real.pi) :=
    (continuous_const.mul ((greenAngleNonzeroSum_continuous_real hc hc1 ht.le le_rfl
      (ne_of_gt ht)).mul hw)).intervalIntegrable _ _
  have he : (fun φ : ℝ => boundaryCylinderPolePullback c ϑ t φ *
      Real.cos (((n + 1 : ℕ) : ℝ) * φ)) = fun φ : ℝ =>
      radialW t / (2 * criticality c) * Real.cos (((n + 1 : ℕ) : ℝ) * φ) +
        (1 / 2 : ℝ) * (greenAngleNonzeroSum c t (Real.artanh c) (φ : Real.Angle) *
          Real.cos (((n + 1 : ℕ) : ℝ) * φ)) := by
    funext φ
    rw [boundaryCylinderPolePullback_formula hc hc1 ϑ ht φ]
    ring
  rw [he, intervalIntegral.integral_add hzero hsum, intervalIntegral.integral_const_mul,
    positive_cosine_full_turn_integral, mul_zero, zero_add,
    intervalIntegral.integral_const_mul, greenAngleNonzeroSum_cosine_projection hc hc1 ht.le le_rfl (ne_of_gt ht)]
  ring

/-- Exact positive sin projection of the COMPLETE actual boundary field. -/
theorem boundaryCylinderPolePullback_sin_projection {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (ϑ : AddCircle (2 * Real.pi)) {t : ℝ} (ht : Real.artanh c < t) (n : ℕ) :
    (∫ φ : ℝ in 0..2 * Real.pi, boundaryCylinderPolePullback c ϑ t φ *
      Real.sin (((n + 1 : ℕ) : ℝ) * φ)) = 0 := by
  have hw : Continuous (fun φ : ℝ => Real.sin (((n + 1 : ℕ) : ℝ) * φ)) := by fun_prop
  have hzero : IntervalIntegrable (fun φ : ℝ => radialW t / (2 * criticality c) *
      Real.sin (((n + 1 : ℕ) : ℝ) * φ)) volume 0 (2 * Real.pi) :=
    (continuous_const.mul hw).intervalIntegrable _ _
  have hsum : IntervalIntegrable (fun φ : ℝ => (1 / 2 : ℝ) *
      (greenAngleNonzeroSum c t (Real.artanh c) (φ : Real.Angle) *
        Real.sin (((n + 1 : ℕ) : ℝ) * φ))) volume 0 (2 * Real.pi) :=
    (continuous_const.mul ((greenAngleNonzeroSum_continuous_real hc hc1 ht.le le_rfl
      (ne_of_gt ht)).mul hw)).intervalIntegrable _ _
  have he : (fun φ : ℝ => boundaryCylinderPolePullback c ϑ t φ *
      Real.sin (((n + 1 : ℕ) : ℝ) * φ)) = fun φ : ℝ =>
      radialW t / (2 * criticality c) * Real.sin (((n + 1 : ℕ) : ℝ) * φ) +
        (1 / 2 : ℝ) * (greenAngleNonzeroSum c t (Real.artanh c) (φ : Real.Angle) *
          Real.sin (((n + 1 : ℕ) : ℝ) * φ)) := by
    funext φ
    rw [boundaryCylinderPolePullback_formula hc hc1 ϑ ht φ]
    ring
  rw [he, intervalIntegral.integral_add hzero hsum, intervalIntegral.integral_const_mul,
    positive_sine_full_turn_integral, mul_zero, zero_add,
    intervalIntegral.integral_const_mul, greenAngleNonzeroSum_sine_projection]
  ring

/-- Exact zero-mode normalization of the actual boundary field at every
interior height, obtained by its full-circle Lebesgue integral. -/
theorem boundaryCylinderPolePullback_zero_projection {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (ϑ : AddCircle (2 * Real.pi)) {t : ℝ} (ht : Real.artanh c < t) :
    (∫ φ : ℝ in 0..2 * Real.pi, boundaryCylinderPolePullback c ϑ t φ) =
      (2 * Real.pi) * (radialW t / (2 * criticality c)) := by
  have hi : IntervalIntegrable (fun φ : ℝ => greenAngleNonzeroSum c t (Real.artanh c)
      (φ : Real.Angle)) volume 0 (2 * Real.pi) :=
    (greenAngleNonzeroSum_continuous_real hc hc1 ht.le le_rfl (ne_of_gt ht)).intervalIntegrable
      0 (2 * Real.pi)
  have he := funext (boundaryCylinderPolePullback_formula hc hc1 ϑ ht)
  rw [he, intervalIntegral.integral_add intervalIntegrable_const (hi.const_mul _),
    intervalIntegral.integral_const_mul,
    greenAngleNonzeroSum_full_turn_integral hc hc1 ht.le le_rfl (ne_of_gt ht),
    mul_zero, add_zero, intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul]

/-- The actual two-dimensional operator pairing on a positive cos test. -/
theorem boundaryCylinderPolePullback_cos_operator_pairing {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (ϑ : AddCircle (2 * Real.pi)) {t : ℝ} (ht : Real.artanh c < t) (n : ℕ) (ψ : ℝ → ℝ) :
    (∫ φ : ℝ in 0..2 * Real.pi, boundaryCylinderPolePullback c ϑ t φ *
      cylinderJacobi (fun r θ => ψ r * Real.cos (((n + 1 : ℕ) : ℝ) * θ)) t φ) =
      Real.pi * (robinGreenCoefficient c (n + 1) t (Real.artanh c) *
        fourierJacobi ((n + 1 : ℕ) : ℝ) ψ t) := by
  simp_rw [cylinderJacobi_cosine_separation]
  have he : (fun φ : ℝ => boundaryCylinderPolePullback c ϑ t φ *
      (fourierJacobi ((n + 1 : ℕ) : ℝ) ψ t * Real.cos (((n + 1 : ℕ) : ℝ) * φ))) =
      fun φ : ℝ => (boundaryCylinderPolePullback c ϑ t φ * Real.cos (((n + 1 : ℕ) : ℝ) * φ)) *
        fourierJacobi ((n + 1 : ℕ) : ℝ) ψ t := by funext φ; ring
  rw [he, intervalIntegral.integral_mul_const, boundaryCylinderPolePullback_cos_projection hc hc1 ϑ ht]
  ring

/-- The actual two-dimensional operator pairing on a positive sin test. -/
theorem boundaryCylinderPolePullback_sin_operator_pairing {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (ϑ : AddCircle (2 * Real.pi)) {t : ℝ} (ht : Real.artanh c < t) (n : ℕ) (ψ : ℝ → ℝ) :
    (∫ φ : ℝ in 0..2 * Real.pi, boundaryCylinderPolePullback c ϑ t φ *
      cylinderJacobi (fun r θ => ψ r * Real.sin (((n + 1 : ℕ) : ℝ) * θ)) t φ) =
      0 := by
  simp_rw [cylinderJacobi_sine_separation]
  have he : (fun φ : ℝ => boundaryCylinderPolePullback c ϑ t φ *
      (fourierJacobi ((n + 1 : ℕ) : ℝ) ψ t * Real.sin (((n + 1 : ℕ) : ℝ) * φ))) =
      fun φ : ℝ => (boundaryCylinderPolePullback c ϑ t φ * Real.sin (((n + 1 : ℕ) : ℝ) * φ)) *
        fourierJacobi ((n + 1 : ℕ) : ℝ) ψ t := by funext φ; ring
  rw [he, intervalIntegral.integral_mul_const, boundaryCylinderPolePullback_sin_projection hc hc1 ϑ ht]
  ring

/-- Correct zero-mode operator pairing, retaining the actual boundary
Green coefficient and its normalization π. -/
theorem boundaryCylinderPolePullback_zero_operator_pairing {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (ϑ : AddCircle (2 * Real.pi)) {t : ℝ} (ht : Real.artanh c < t) (ψ : ℝ → ℝ) :
    (∫ φ : ℝ in 0..2 * Real.pi, boundaryCylinderPolePullback c ϑ t φ *
      cylinderJacobi (fun r _ => ψ r) t φ) =
      Real.pi * (robinGreenCoefficient c 0 t (Real.artanh c) * fourierJacobi 0 ψ t) := by
  simp_rw [cylinderJacobi_radial_test]
  rw [intervalIntegral.integral_mul_const, boundaryCylinderPolePullback_zero_projection hc hc1 ϑ ht,
    robinGreenCoefficient_boundaryPole_zero hc hc1 ht.le]
  ring

/-- Native compact tests in the OPEN half-line vanish at its boundary.
The source Green identity therefore gives zero interior mass there. -/
theorem robinGreenCoefficient_boundary_test_zero {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hd : criticality c ≠ 0) (n : ℕ)
    (ψ : 𝓓(⟨Ioi (Real.artanh c), isOpen_Ioi⟩, ℝ)) :
    (∫ t in Ioi (Real.artanh c), robinGreenCoefficient c n t (Real.artanh c) *
      fourierJacobi (n : ℝ) ψ t) = 0 := by
  have hw := robinGreenCoefficient_testFunction_set_delta hc hc1 hd n (Real.artanh c) ψ
  rw [Distribution.delta_apply] at hw
  have hz : ψ (Real.artanh c) = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => (lt_irrefl (Real.artanh c)) (ψ.tsupport_subset h))
  exact hw.trans hz

/-- L P=0 for every native separated radial/cosine/sine compact test in
the open half-cylinder, with ACTUAL full-field pairing integrability. -/
theorem boundaryPole_separatedTest_weak_zero {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hd : criticality c ≠ 0) (ϑ : AddCircle (2 * Real.pi))
    (ψ : 𝓓(⟨Ioi (Real.artanh c), isOpen_Ioi⟩, ℝ)) (kind : Option (Bool × ℕ)) :
    IntegrableOn (fun t : ℝ => ∫ φ : ℝ in 0..2 * Real.pi,
      boundaryCylinderPolePullback c ϑ t φ * cylinderJacobi (cylinderSeparatedTest ψ kind) t φ)
      (Ioi (Real.artanh c)) ∧
    (∫ t in Ioi (Real.artanh c), ∫ φ : ℝ in 0..2 * Real.pi,
      boundaryCylinderPolePullback c ϑ t φ * cylinderJacobi (cylinderSeparatedTest ψ kind) t φ) = 0 := by
  have hm (n : ℕ) : IntegrableOn (fun t => Real.pi *
      (robinGreenCoefficient c n t (Real.artanh c) * fourierJacobi (n : ℝ) ψ t))
      (Ioi (Real.artanh c)) ∧
      (∫ t in Ioi (Real.artanh c), Real.pi *
        (robinGreenCoefficient c n t (Real.artanh c) * fourierJacobi (n : ℝ) ψ t)) = 0 := by
    refine ⟨((robinGreenCoefficient_testFunction_integrable c n (Real.artanh c) ψ).const_mul
      Real.pi).restrict, ?_⟩
    rw [integral_const_mul, robinGreenCoefficient_boundary_test_zero hc hc1 hd, mul_zero]
  cases kind with
  | none =>
    have he : (fun t : ℝ => ∫ φ : ℝ in 0..2 * Real.pi,
        boundaryCylinderPolePullback c ϑ t φ * cylinderJacobi (cylinderSeparatedTest ψ none) t φ) =ᵐ[
          volume.restrict (Ioi (Real.artanh c))]
        (fun t => Real.pi * (robinGreenCoefficient c 0 t (Real.artanh c) * fourierJacobi 0 ψ t)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact boundaryCylinderPolePullback_zero_operator_pairing hc hc1 ϑ ht ψ
    have hm0 := hm 0
    simp only [Nat.cast_zero] at hm0
    exact ⟨hm0.1.congr he.symm, (integral_congr_ae he).trans hm0.2⟩
  | some bn =>
    rcases bn with ⟨b, n⟩
    cases b
    · have he : (fun t : ℝ => ∫ φ : ℝ in 0..2 * Real.pi,
          boundaryCylinderPolePullback c ϑ t φ * cylinderJacobi (cylinderSeparatedTest ψ (some (false, n))) t φ) =ᵐ[
            volume.restrict (Ioi (Real.artanh c))]
          (fun t => Real.pi * (robinGreenCoefficient c (n + 1) t (Real.artanh c) *
            fourierJacobi ((n + 1 : ℕ) : ℝ) ψ t)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact boundaryCylinderPolePullback_cos_operator_pairing hc hc1 ϑ ht n ψ
      exact ⟨(hm (n + 1)).1.congr he.symm, (integral_congr_ae he).trans (hm (n + 1)).2⟩
    · have he : (fun t : ℝ => ∫ φ : ℝ in 0..2 * Real.pi,
          boundaryCylinderPolePullback c ϑ t φ * cylinderJacobi (cylinderSeparatedTest ψ (some (true, n))) t φ) =ᵐ[
            volume.restrict (Ioi (Real.artanh c))] (fun _ => (0 : ℝ)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact boundaryCylinderPolePullback_sin_operator_pairing hc hc1 ϑ ht n ψ
      refine ⟨(integrable_zero ℝ ℝ _).congr he.symm, ?_⟩
      rw [integral_congr_ae he, integral_zero]

/-- Every finite combination of native separated tests has zero interior
mass for the ACTUAL boundary field, with genuine pairing integrability. -/
theorem boundaryPole_finiteFourierTest_weak_zero {ι : Type*} {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hd : criticality c ≠ 0) (ϑ : AddCircle (2 * Real.pi)) (S : Finset ι)
    (ψ : ι → 𝓓(⟨Ioi (Real.artanh c), isOpen_Ioi⟩, ℝ)) (kind : ι → Option (Bool × ℕ)) :
    IntegrableOn (fun t : ℝ => ∫ φ : ℝ in 0..2 * Real.pi,
      boundaryCylinderPolePullback c ϑ t φ *
        cylinderJacobi (finiteCylinderTest S (fun i => (ψ i : ℝ → ℝ)) kind) t φ)
      (Ioi (Real.artanh c)) ∧
    (∫ t in Ioi (Real.artanh c), ∫ φ : ℝ in 0..2 * Real.pi,
      boundaryCylinderPolePullback c ϑ t φ *
        cylinderJacobi (finiteCylinderTest S (fun i => (ψ i : ℝ → ℝ)) kind) t φ) =
      0 := by
  let u : ι → ℝ → ℝ → ℝ := fun i => cylinderSeparatedTest (ψ i) (kind i)
  let F : ι → ℝ → ℝ := fun i t => ∫ φ : ℝ in 0..2 * Real.pi,
    boundaryCylinderPolePullback c ϑ t φ * cylinderJacobi (u i) t φ
  have hmass (i : ι) := boundaryPole_separatedTest_weak_zero hc hc1 hd ϑ (ψ i) (kind i)
  have hr : ∀ i ∈ S, ∀ θ, ContDiff ℝ ∞ (fun t => u i t θ) :=
    fun i _ θ => cylinderSeparatedTest_radial_smooth (ψ i).contDiff (kind i) θ
  have hθ : ∀ i ∈ S, ∀ t, ContDiff ℝ ∞ (u i t) :=
    fun i _ t => cylinderSeparatedTest_angular_smooth (ψ i) (kind i) t
  have he : (fun t : ℝ => ∫ φ : ℝ in 0..2 * Real.pi,
      boundaryCylinderPolePullback c ϑ t φ *
        cylinderJacobi (finiteCylinderTest S (fun i => (ψ i : ℝ → ℝ)) kind) t φ) =ᵐ[volume.restrict (Ioi (Real.artanh c))]
      (fun t : ℝ => ∑ i ∈ S, F i t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hI : ∀ i ∈ S, IntervalIntegrable (fun φ =>
        boundaryCylinderPolePullback c ϑ t φ * cylinderJacobi (u i) t φ) volume 0 (2 * Real.pi) := by
      intro i hi
      exact ((boundaryCylinderPolePullback_continuous_angle hc hc1 ϑ ht).mul
        (cylinderSeparatedTest_operator_continuous_angle (ψ i) (kind i) t)).intervalIntegrable _ _
    have hint : (fun φ : ℝ => boundaryCylinderPolePullback c ϑ t φ *
        cylinderJacobi (finiteCylinderTest S (fun i => (ψ i : ℝ → ℝ)) kind) t φ) = fun φ : ℝ =>
          ∑ i ∈ S, boundaryCylinderPolePullback c ϑ t φ * cylinderJacobi (u i) t φ := by
      funext φ
      change boundaryCylinderPolePullback c ϑ t φ * cylinderJacobi (fun r θ => ∑ i ∈ S, u i r θ) t φ = _
      rw [cylinderJacobi_finset_sum S u hr hθ]
      exact Finset.mul_sum _ _ _
    rw [hint]
    exact intervalIntegral.integral_finsetSum hI
  have hi : Integrable (fun t : ℝ => ∑ i ∈ S, F i t) (volume.restrict (Ioi (Real.artanh c))) :=
    integrable_finsetSum S (fun i _ => (hmass i).1)
  refine ⟨hi.congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_finsetSum S (fun i _ => (hmass i).1)]
  exact Finset.sum_eq_zero (fun i _ => (hmass i).2)

/-- Each concrete Fourier partial sum of an arbitrary jointly smooth test
has zero interior mass against the COMPLETE actual boundary field. -/
theorem boundaryPole_angularFourierPartialSum_weak_zero {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hd : criticality c ≠ 0) (ϑ : AddCircle (2 * Real.pi))
    (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (K : Set ℝ) (hK : IsCompact K)
    (hKT : K ⊆ Ioi (Real.artanh c)) (hz : ∀ t ∉ K, ∀ θ, f (t, θ) = 0) (N : ℕ) :
    IntegrableOn (fun t : ℝ => ∫ φ : ℝ in 0..2 * Real.pi,
      boundaryCylinderPolePullback c ϑ t φ * cylinderJacobi (angularFourierPartialSum f N) t φ)
      (Ioi (Real.artanh c)) ∧
    (∫ t in Ioi (Real.artanh c), ∫ φ : ℝ in 0..2 * Real.pi,
      boundaryCylinderPolePullback c ϑ t φ * cylinderJacobi (angularFourierPartialSum f N) t φ) = 0 :=
  boundaryPole_finiteFourierTest_weak_zero hc hc1 hd ϑ (angularFourierModes N)
    (nativeAngularFourierCoefficient f hf K hK hKT hz) id

end SteklovLean.Realization.Finite


