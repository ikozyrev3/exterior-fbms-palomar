module

public import SteklovLean.Realization.Analytic.FilledGreenAngularMoments
public import SteklovLean.Realization.Analytic.NeckDNLemma

@[expose] public section

/-! The radial fields `c Z + c♯ Z♯` on a full and a half neck, as compatible jets: homogeneous equation with no source, zero gauges,
norm at most `12 (|c| + (1 + S) |c♯|)`, and the end traces. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set MeasureTheory Interface
local instance localInstance_3f96e6fc_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- `c Z + c♯ Z♯` and its derivative. -/
def radialMode (c b σ : ℝ) : ℝ := c * zeroField σ + b * sharpField σ
def radialModeDeriv (c b σ : ℝ) : ℝ := c * neckPotential σ + b * sharpDerivative σ

theorem hasDerivAt_radialMode (c b σ : ℝ) : HasDerivAt (radialMode c b) (radialModeDeriv c b σ) σ :=
  ((hasDerivAt_zeroField σ).const_mul c).add ((hasDerivAt_sharpField σ).const_mul b)

theorem hasDerivAt_radialModeDeriv (c b σ : ℝ) :
    HasDerivAt (radialModeDeriv c b) (-2 * neckPotential σ * radialMode c b σ) σ := by
  refine (((hasDerivAt_neckPotential σ).const_mul c).add ((hasDerivAt_sharpDerivative σ).const_mul b)).congr_deriv ?_
  unfold radialMode
  ring

theorem radialMode_bounds {S : ℝ} (c b : ℝ) {σ : ℝ} (hσ : |σ| ≤ S) :
    |radialMode c b σ| ≤ |c| + (1 + S) * |b| ∧ |radialModeDeriv c b σ| ≤ |c| + (1 + S) * |b| := by
  have hS : 0 ≤ S := (abs_nonneg σ).trans hσ
  have h1 : |zeroField σ| ≤ 1 := (Real.abs_tanh_lt_one σ).le
  have h2 := abs_neckPotential_le σ
  have h3 : |sharpField σ| ≤ 1 + S := by
    have h : |σ * zeroField σ| ≤ S * 1 := by rw [abs_mul]; exact mul_le_mul hσ h1 (abs_nonneg _) hS
    have h' := abs_sub (σ * zeroField σ) 1
    rw [abs_one] at h'
    exact h'.trans (by linarith)
  have h4 : |sharpDerivative σ| ≤ 1 + S := by
    have h : |σ * neckPotential σ| ≤ S * 1 := by rw [abs_mul]; exact mul_le_mul hσ h2 (abs_nonneg _) hS
    exact (abs_add_le _ _).trans (by linarith)
  constructor
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    linarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg c), mul_le_mul_of_nonneg_left h3 (abs_nonneg b)]
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    linarith [mul_le_mul_of_nonneg_left h2 (abs_nonneg c), mul_le_mul_of_nonneg_left h4 (abs_nonneg b)]

theorem intervalIntegralCLM_of_hasDerivAt {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : Continuous g) (G : BoundedContinuousFunction (Icc a b) ℝ) (hG : ∀ t : Icc a b, G t = g t.val) (x y : Icc a b) :
    f y.val - f x.val = intervalIntegralCLM hab x.val y.val G := by
  change _ = ∫ t in x.val..y.val, intervalExtension hab G t
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hf t) (hg.intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun t ht => ?_
  have hm : t ∈ Icc a b := by
    obtain ⟨h1, h2⟩ := ht
    exact ⟨(le_min x.property.1 y.property.1).trans h1, h2.trans (max_le x.property.2 y.property.2)⟩
  exact ((intervalExtension_on_interval hab G ⟨t, hm⟩).trans (hG ⟨t, hm⟩)).symm

/-- A solution of `f'' = -2 V f` on the neck, as an interval jet, with norm at most six times a bound for `f` and `f'`. -/
theorem exists_radial_intervalJet {S K : ℝ} (hS : 0 ≤ S) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) {f g : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : ∀ t, HasDerivAt g (-2 * neckPotential t * f t) t) (hK : ∀ t ∈ Icc (-S) S, |f t| ≤ K ∧ |g t| ≤ K) :
    ∃ J : IntervalJet (show -S ≤ S by linarith) α, (∀ t, J.val.1 t = f t.val) ∧ (∀ t, J.val.2.1 t = g t.val) ∧
      (∀ t, values J.val.2.2 t = -2 * neckPotential t.val * f t.val) ∧ ‖J‖ ≤ 6 * K := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0 ⟨by linarith, hS⟩).1
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  have cg : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  have cV : Continuous neckPotential := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_neckPotential t).continuousAt
  let h : ℝ → ℝ := fun t => -2 * neckPotential t * f t
  have ch : Continuous h := (continuous_const.mul cV).mul cf
  have hd (t : ℝ) : HasDerivAt h (-2 * (-2 * zeroField t * neckPotential t) * f t + -2 * neckPotential t * g t) t :=
    ((hasDerivAt_neckPotential t).const_mul (-2)).mul (hf t)
  have hV (t : ℝ) : |neckPotential t| ≤ 1 := abs_neckPotential_le t
  have hZ (t : ℝ) : |zeroField t| ≤ 1 := (Real.abs_tanh_lt_one t).le
  have hb (t) (ht : t ∈ Icc (-S) S) : |h t| ≤ 2 * K := by
    change |-2 * neckPotential t * f t| ≤ _
    rw [abs_mul, abs_mul, abs_neg, abs_two]
    exact mul_le_mul (by linarith [hV t]) (hK t ht).1 (abs_nonneg _) zero_le_two
  have hdb (t) (ht : t ∈ Icc (-S) S) : ‖-2 * (-2 * zeroField t * neckPotential t) * f t + -2 * neckPotential t * g t‖ ≤ 6 * K := by
    rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans ?_
    have h1 : |-2 * (-2 * zeroField t * neckPotential t) * f t| ≤ 4 * K := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_two]
      refine mul_le_mul ?_ (hK t ht).1 (abs_nonneg _) (by norm_num)
      have := mul_le_mul (hZ t) (hV t) (abs_nonneg _) zero_le_one
      linarith
    have h2 : |-2 * neckPotential t * g t| ≤ 2 * K := by
      rw [abs_mul, abs_mul, abs_neg, abs_two]
      exact mul_le_mul (by linarith [hV t]) (hK t ht).2 (abs_nonneg _) zero_le_two
    linarith
  let F0 : BoundedContinuousFunction (Icc (-S) S) ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun t => f t.val)
    (cf.comp continuous_subtype_val) K fun t => (hK t.val t.property).1
  let F1 : BoundedContinuousFunction (Icc (-S) S) ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun t => g t.val)
    (cg.comp continuous_subtype_val) K fun t => (hK t.val t.property).2
  have hlip (x y : Icc (-S) S) : |h x.val - h y.val| ≤ 6 * K * dist x y :=
    (convex_Icc (-S) S).norm_image_sub_le_of_norm_hasDerivWithin_le (fun t _ => (hd t).hasDerivWithinAt) hdb y.property x.property
  let F2 : Source (Icc (-S) S) α := boundedLipschitzHolderSource hα1 ⟨fun t => h t.val, ch.comp continuous_subtype_val⟩ (2 * K) (6 * K)
    (fun t => hb t.val t.property) (by positivity) hlip
  have hF2 (t) : values F2 t = h t.val := rfl
  refine ⟨⟨(F0, (F1, F2)), fun x y => ⟨intervalIntegralCLM_of_hasDerivAt _ hf cg F1 (fun _ => rfl) x y,
    intervalIntegralCLM_of_hasDerivAt _ hg ch (values F2) hF2 x y⟩⟩, fun _ => rfl, fun _ => rfl, hF2, ?_⟩
  refine max_le ?_ (max_le ?_ ?_)
  · exact (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hK0 fun t => (hK t.val t.property).1).trans (by linarith)
  · exact (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hK0 fun t => (hK t.val t.property).2).trans (by linarith)
  · exact (norm_boundedLipschitzHolderSource_le hα1 _ (2 * K) (6 * K) (by positivity) _ (by positivity) hlip).trans
      (max_le (by linarith) le_rfl)

/-- **The radial field on a full neck.** -/
theorem exists_radial_neck {S : ℝ} (hS : 0 < S) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (χ : ForceProfileCutoff) (c b : ℝ) :
    ∃ U : NeckC2HolderJet hS.le α, (∀ p : AngularCylinder S, values U.val.1 p = radialMode c b p.1.val) ∧
      (∀ p : AngularCylinder S, values U.val.2.1 p = radialModeDeriv c b p.1.val) ∧ IsFullNeckHomogeneous χ hS U (0, 0) ∧
      ‖U‖ ≤ 12 * (|c| + (1 + S) * |b|) := by
  obtain ⟨J, h0, h1, h2, h3⟩ := exists_radial_intervalJet (α := α) hS.le hα1 (hasDerivAt_radialMode c b) (hasDerivAt_radialModeDeriv c b)
    (fun t ht => radialMode_bounds c b (abs_le.mpr ht))
  have hv (p : AngularCylinder S) : values (neckRadialCompatibleJet hS.le hα1 J).val.1 p = radialMode c b p.1.val := h0 p.1
  refine ⟨neckRadialCompatibleJet hS.le hα1 J, hv, fun p => h1 p.1, ⟨fun t _ θ => ?_, fun sine => ?_⟩,
    (norm_neckRadialCompatibleJet_le hS.le hα1 J).trans (by linarith)⟩
  · change values J.val.2.2 t + 0 + (2 * neckPotential t.val) * J.val.1 t = _
    rw [h2, h0]
    ring
  · have h := angularMoment_const_zero (C := radialMode c b 0) (m := 1) one_pos sine
    have e : fullNeckGauge hS (neckRadialCompatibleJet hS.le hα1 J) sine =
        2 * angularMoment (2 * Real.pi) (fun _ : AddCircle (2 * Real.pi) => radialMode c b 0) sine ((1 : ℕ) : ℤ) :=
      congrArg (fun f : AddCircle (2 * Real.pi) → ℝ => 2 * angularMoment (2 * Real.pi) f sine ((1 : ℕ) : ℤ))
        (funext fun θ => hv (⟨0, by linarith, hS.le⟩, θ))
    rw [e, h, mul_zero]

set_option maxHeartbeats 1600000 in
/-- **The radial field on a half neck.** -/
theorem exists_radial_half_neck {S : ℝ} (hS : 0 < S) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (χ : ForceProfileCutoff) (c b : ℝ) :
    ∃ U : neckAngularInvariantJetSubmodule hS.le α, (∀ p : AngularCylinder S, values U.val.val.1 p = radialMode c b p.1.val) ∧
      (∀ p : AngularCylinder S, values U.val.val.2.1 p = radialModeDeriv c b p.1.val) ∧ IsHalfNeckHomogeneous χ hS U 0 ∧
      ‖U‖ ≤ 12 * (|c| + (1 + S) * |b|) := by
  obtain ⟨U, h0, h1, h2, h3⟩ := exists_radial_neck hS hα1 χ c b
  have hm : U ∈ neckAngularInvariantJetSubmodule hS.le α := by
    refine (mem_neckAngularInvariantJetSubmodule_iff hS.le α U).mpr (neckC2HolderJet_ext_value hS _ _ fun p => ?_)
    exact (h0 (p.1, (Real.pi : AddCircle (2 * Real.pi)) - p.2)).trans (h0 p).symm
  refine ⟨⟨U, hm⟩, h0, h1, ⟨fun t ht x => ?_, ?_⟩, h3⟩
  · refine (h2.equation t ht _).trans ?_
    ring
  · have e : halfNeckGauge hS U = (2 / Real.pi) * ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), Real.sin θ * radialMode c b 0 := by
      unfold halfNeckGauge
      congr 1
      exact intervalIntegral.integral_congr fun θ _ => congrArg (Real.sin θ * ·) (h0 _)
    rw [e, intervalIntegral.integral_mul_const, integral_sin, Real.cos_neg, sub_self, zero_mul, mul_zero]


end Steklov.Realization.Analytic.Neck
