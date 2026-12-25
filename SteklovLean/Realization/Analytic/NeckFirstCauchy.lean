module

public import SteklovLean.Realization.Analytic.NeckCoreSource

@[expose] public section

/-! # Zero-Cauchy first-mode source fields
Variation of parameters with waist-based integrals constructs the field W of
realization lines 1663–1668. Its equation, genuine C² regularity, zero Cauchy
data and parity are derived here, together with the exact positive-tail
expansion and positivity beyond the source support. Trace estimates remain.
-/

open scoped ContDiff
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Interface

@[simp] theorem firstField_neg (t : ℝ) : firstField (-t) = firstField t := by
  simp [firstField]

@[simp] theorem firstGrowing_neg (t : ℝ) : firstGrowing (-t) = -firstGrowing t := by
  simp [firstGrowing]
  ring

def firstCauchyA (q : ℝ → ℝ) (σ : ℝ) : ℝ := ∫ t in (0 : ℝ)..σ, firstField t * q t
def firstCauchyB (q : ℝ → ℝ) (σ : ℝ) : ℝ := ∫ t in (0 : ℝ)..σ, firstGrowing t * q t

def firstCauchy (q : ℝ → ℝ) (σ : ℝ) : ℝ :=
  (firstGrowing σ * firstCauchyA q σ - firstField σ * firstCauchyB q σ) / 2

def firstCauchyDerivative (q : ℝ → ℝ) (σ : ℝ) : ℝ :=
  (firstGrowingDerivative σ * firstCauchyA q σ - firstDerivative σ * firstCauchyB q σ) / 2

theorem continuous_firstField_cauchy : Continuous firstField :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_firstField t).continuousAt
theorem continuous_firstGrowing_cauchy : Continuous firstGrowing :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_firstGrowing t).continuousAt

theorem hasDerivAt_firstCauchyA {q : ℝ → ℝ} (hq : Continuous q) (σ : ℝ) :
    HasDerivAt (firstCauchyA q) (firstField σ * q σ) σ := by
  have hc := continuous_firstField_cauchy.mul hq
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (μ := MeasureTheory.volume) _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem hasDerivAt_firstCauchyB {q : ℝ → ℝ} (hq : Continuous q) (σ : ℝ) :
    HasDerivAt (firstCauchyB q) (firstGrowing σ * q σ) σ := by
  have hc := continuous_firstGrowing_cauchy.mul hq
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (μ := MeasureTheory.volume) _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem hasDerivAt_firstCauchy {q : ℝ → ℝ} (hq : Continuous q) (σ : ℝ) :
    HasDerivAt (firstCauchy q) (firstCauchyDerivative q σ) σ := by
  apply ((((hasDerivAt_firstGrowing σ).mul (hasDerivAt_firstCauchyA hq σ)).sub
    ((hasDerivAt_firstField σ).mul (hasDerivAt_firstCauchyB hq σ))).div_const 2).congr_deriv
  dsimp [firstCauchyDerivative]
  ring

theorem hasDerivAt_firstCauchyDerivative {q : ℝ → ℝ} (hq : Continuous q) (σ : ℝ) :
    HasDerivAt (firstCauchyDerivative q)
      (q σ + (1 - 2 * neckPotential σ) * firstCauchy q σ) σ := by
  apply ((((hasDerivAt_firstGrowingDerivative σ).mul (hasDerivAt_firstCauchyA hq σ)).sub
    ((hasDerivAt_firstDerivative σ).mul (hasDerivAt_firstCauchyB hq σ))).div_const 2).congr_deriv
  have hw := congrArg (fun x : ℝ => x * q σ) (first_wronskian σ)
  dsimp [firstCauchy]
  nlinarith only [hw]


@[simp] theorem firstCauchy_waist (q : ℝ → ℝ) : firstCauchy q 0 = 0 := by
  simp [firstCauchy, firstCauchyA, firstCauchyB]

theorem firstCauchy_deriv_waist {q : ℝ → ℝ} (hq : Continuous q) :
    deriv (firstCauchy q) 0 = 0 := by
  rw [(hasDerivAt_firstCauchy hq 0).deriv]
  simp [firstCauchyDerivative, firstCauchyA, firstCauchyB]

theorem contDiff_two_firstCauchy {q : ℝ → ℝ} (hq : Continuous q) :
    ContDiff ℝ 2 (firstCauchy q) := by
  have hd : deriv (firstCauchy q) = firstCauchyDerivative q :=
    funext fun t => (hasDerivAt_firstCauchy hq t).deriv
  have hdd : deriv (firstCauchyDerivative q) =
      fun t => q t + (1 - 2 * neckPotential t) * firstCauchy q t :=
    funext fun t => (hasDerivAt_firstCauchyDerivative hq t).deriv
  have hu : Continuous (firstCauchy q) := continuous_iff_continuousAt.mpr
    fun t => (hasDerivAt_firstCauchy hq t).continuousAt
  have hn : Continuous neckPotential := continuous_iff_continuousAt.mpr
    fun t => (hasDerivAt_neckPotential t).continuousAt
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t => (hasDerivAt_firstCauchy hq t).differentiableAt, by simp, ?_⟩
  rw [hd, contDiff_one_iff_deriv]
  refine ⟨fun t => (hasDerivAt_firstCauchyDerivative hq t).differentiableAt, ?_⟩
  rw [hdd]
  exact hq.add ((continuous_const.sub (continuous_const.mul hn)).mul hu)

theorem firstCauchyA_neg {q : ℝ → ℝ} (hq : Function.Even q) (σ : ℝ) :
    firstCauchyA q (-σ) = -firstCauchyA q σ := by
  have hq' : ∀ t, q (-t) = q t := hq
  have h := intervalIntegral.integral_comp_neg (fun t => firstField t * q t) (a := 0) (b := σ)
  simp only [firstField_neg, hq', neg_zero] at h
  rw [intervalIntegral.integral_symm 0 (-σ)] at h
  dsimp [firstCauchyA]
  linarith

theorem firstCauchyB_neg {q : ℝ → ℝ} (hq : Function.Even q) (σ : ℝ) :
    firstCauchyB q (-σ) = firstCauchyB q σ := by
  have hq' : ∀ t, q (-t) = q t := hq
  have h := intervalIntegral.integral_comp_neg (fun t => firstGrowing t * q t) (a := 0) (b := σ)
  simp only [firstGrowing_neg, hq', neg_mul, intervalIntegral.integral_neg, neg_zero] at h
  rw [intervalIntegral.integral_symm 0 (-σ)] at h
  dsimp [firstCauchyB]
  linarith

theorem firstCauchy_even {q : ℝ → ℝ} (hq : Function.Even q) : Function.Even (firstCauchy q) := by
  intro σ
  simp only [firstCauchy, firstGrowing_neg, firstField_neg, firstCauchyA_neg hq, firstCauchyB_neg hq]
  ring

theorem fullCoreSource_even (χ : ForceProfileCutoff) : Function.Even (fullCoreSource χ) := by
  intro σ
  simp only [fullCoreSource, χ.even σ, firstField_neg]

/-- The even source field W in the first-mode end-value construction. -/
def firstCoreCauchy (χ : ForceProfileCutoff) : ℝ → ℝ := firstCauchy (fullCoreSource χ)


theorem firstCoreCauchy_c2 (χ : ForceProfileCutoff) : ContDiff ℝ 2 (firstCoreCauchy χ) :=
  contDiff_two_firstCauchy (continuous_fullCoreSource χ)

theorem firstCoreCauchy_waist (χ : ForceProfileCutoff) :
    firstCoreCauchy χ 0 = 0 ∧ deriv (firstCoreCauchy χ) 0 = 0 :=
  ⟨firstCauchy_waist _, firstCauchy_deriv_waist (continuous_fullCoreSource χ)⟩

theorem firstCoreCauchy_even (χ : ForceProfileCutoff) : Function.Even (firstCoreCauchy χ) :=
  firstCauchy_even (fullCoreSource_even χ)


theorem support_fullCoreSource_subset (χ : ForceProfileCutoff) :
    Function.support (fullCoreSource χ) ⊆ Set.Ioo (-1) 1 := by
  intro t ht
  have hp : fullCoreSource χ t ≠ 0 := ht
  have hc : χ.χ t ≠ 0 := by
    intro hz
    exact hp (by simp [fullCoreSource, hz])
  exact χ.tsupport_subset (subset_closure hc)

theorem fullCoreSource_zero_of_one_le (χ : ForceProfileCutoff) {t : ℝ} (ht : 1 ≤ t) :
    fullCoreSource χ t = 0 := by
  by_contra h
  have hm := support_fullCoreSource_subset χ h
  linarith [hm.2]

theorem firstCauchyA_core_one (χ : ForceProfileCutoff) :
    firstCauchyA (fullCoreSource χ) 1 = 1 / (2 * Real.pi) := by
  let f := fun t => firstField t * fullCoreSource χ t
  have hc : Continuous f := continuous_firstField_cauchy.mul (continuous_fullCoreSource χ)
  have hs : Function.support f ⊆ Set.Ioc (-1) 1 := by
    intro t ht
    have hp : fullCoreSource χ t ≠ 0 := (mul_ne_zero_iff.mp ht).2
    have hm := support_fullCoreSource_subset χ hp
    exact ⟨hm.1, hm.2.le⟩
  have hfull : (∫ t in (-1 : ℝ)..1, f t) = 1 / Real.pi :=
    (intervalIntegral.integral_eq_integral_of_support_subset hs).trans (firstPairing_fullCoreSource χ)
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := MeasureTheory.volume) (-1) 0) (hc.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
  have hneg := firstCauchyA_neg (fullCoreSource_even χ) 1
  have hsymm := intervalIntegral.integral_symm (μ := MeasureTheory.volume) (f := f) 0 (-1)
  change (∫ t in (0 : ℝ)..-1, f t) = -(∫ t in (0 : ℝ)..1, f t) at hneg
  change (∫ t in (0 : ℝ)..1, f t) = _
  have heq : 2 * (∫ t in (0 : ℝ)..1, f t) = 1 / Real.pi := by
    linarith only [hadd, hneg, hsymm, hfull]
  calc
    (∫ t in (0 : ℝ)..1, f t) = (1 / Real.pi) / 2 := by linarith only [heq]
    _ = 1 / (2 * Real.pi) := by ring

theorem waistIntegral_constant_tail {f : ℝ → ℝ} (hf : Continuous f)
    (hz : ∀ t : ℝ, 1 ≤ t → f t = 0) {σ : ℝ} (hσ : 1 ≤ σ) :
    (∫ t in (0 : ℝ)..σ, f t) = ∫ t in (0 : ℝ)..1, f t := by
  have hi : (∫ t in (1 : ℝ)..σ, f t) = 0 := by
    calc
      _ = ∫ t in (1 : ℝ)..σ, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le hσ] at ht
        exact hz t ht.1
      _ = 0 := by simp
  have h := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := MeasureTheory.volume) 0 1) (hf.intervalIntegrable (μ := MeasureTheory.volume) 1 σ)
  linarith only [h, hi]

theorem firstCauchyA_core_tail (χ : ForceProfileCutoff) {σ : ℝ} (hσ : 1 ≤ σ) :
    firstCauchyA (fullCoreSource χ) σ = 1 / (2 * Real.pi) := by
  have hc := continuous_firstField_cauchy.mul (continuous_fullCoreSource χ)
  exact (waistIntegral_constant_tail hc (fun t ht => by
    change firstField t * fullCoreSource χ t = 0
    rw [fullCoreSource_zero_of_one_le χ ht, mul_zero]) hσ).trans (firstCauchyA_core_one χ)

theorem firstCauchyB_core_tail (χ : ForceProfileCutoff) {σ : ℝ} (hσ : 1 ≤ σ) :
    firstCauchyB (fullCoreSource χ) σ = firstCauchyB (fullCoreSource χ) 1 := by
  exact waistIntegral_constant_tail
    (continuous_firstGrowing_cauchy.mul (continuous_fullCoreSource χ))
    (fun t ht => by
      change firstGrowing t * fullCoreSource χ t = 0
      rw [fullCoreSource_zero_of_one_le χ ht, mul_zero]) hσ

/-- Exact positive-tail expansion; its growing coefficient is strictly positive. -/
theorem firstCoreCauchy_tail (χ : ForceProfileCutoff) {σ : ℝ} (hσ : 1 ≤ σ) :
    firstCoreCauchy χ σ = (1 / (4 * Real.pi)) * firstGrowing σ -
      (firstCauchyB (fullCoreSource χ) 1 / 2) * firstField σ := by
  unfold firstCoreCauchy firstCauchy
  rw [firstCauchyA_core_tail χ hσ, firstCauchyB_core_tail χ hσ]
  ring

theorem firstCoreCauchy_derivative_tail (χ : ForceProfileCutoff) {σ : ℝ} (hσ : 1 ≤ σ) :
    deriv (firstCoreCauchy χ) σ = (1 / (4 * Real.pi)) * firstGrowingDerivative σ -
      (firstCauchyB (fullCoreSource χ) 1 / 2) * firstDerivative σ := by
  change deriv (firstCauchy (fullCoreSource χ)) σ = _
  rw [(hasDerivAt_firstCauchy (continuous_fullCoreSource χ) σ).deriv]
  unfold firstCauchyDerivative
  rw [firstCauchyA_core_tail χ hσ, firstCauchyB_core_tail χ hσ]
  ring


/-- Ratio of the growing field to the positive decaying field. -/
def firstGrowingRatio (t : ℝ) : ℝ := Real.sinh t * Real.cosh t + t

theorem firstGrowing_eq_ratio (t : ℝ) :
    firstGrowing t = firstGrowingRatio t * firstField t := by
  dsimp [firstGrowing, firstGrowingRatio, firstField]
  field_simp

theorem firstGrowingRatio_strictMono : StrictMono firstGrowingRatio := by
  apply strictMono_of_deriv_pos
  intro t
  have hd : HasDerivAt firstGrowingRatio (Real.cosh t ^ 2 + Real.sinh t ^ 2 + 1) t := by
    apply (((Real.hasDerivAt_sinh t).mul (Real.hasDerivAt_cosh t)).add (hasDerivAt_id t)).congr_deriv
    ring
  rw [hd.deriv]
  positivity

theorem fullCoreSource_nonneg (χ : ForceProfileCutoff) (t : ℝ) : 0 ≤ fullCoreSource χ t :=
  div_nonneg (mul_nonneg (χ.nonneg t) (firstField_pos t).le)
    (mul_pos Real.pi_pos (coreMass_pos χ)).le

theorem firstCauchyB_core_le (χ : ForceProfileCutoff) :
    firstCauchyB (fullCoreSource χ) 1 ≤ firstGrowingRatio 1 / (2 * Real.pi) := by
  have hcA : Continuous (fun t => firstGrowingRatio 1 * (firstField t * fullCoreSource χ t)) :=
    (continuous_firstField_cauchy.mul (continuous_fullCoreSource χ)).const_mul _
  have hcB : Continuous (fun t => firstGrowing t * fullCoreSource χ t) :=
    continuous_firstGrowing_cauchy.mul (continuous_fullCoreSource χ)
  have hi := intervalIntegral.integral_mono_on (show (0 : ℝ) ≤ 1 by norm_num)
    (hcB.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
    (hcA.intervalIntegrable (μ := MeasureTheory.volume) 0 1) (fun t ht => by
      rw [firstGrowing_eq_ratio]
      have hm := mul_le_mul_of_nonneg_right (firstGrowingRatio_strictMono.monotone ht.2)
        (mul_nonneg (firstField_pos t).le (fullCoreSource_nonneg χ t))
      nlinarith only [hm])
  rw [intervalIntegral.integral_const_mul] at hi
  change firstCauchyB (fullCoreSource χ) 1 ≤
    firstGrowingRatio 1 * firstCauchyA (fullCoreSource χ) 1 at hi
  rw [firstCauchyA_core_one] at hi
  simpa only [div_eq_mul_inv, one_mul] using hi

/-- In particular, the denominator needed for equal end values is nonzero.
The strict length hypothesis avoids an endpoint positivity assumption. -/
theorem firstCoreCauchy_pos (χ : ForceProfileCutoff) {σ : ℝ} (hσ : 1 < σ) :
    0 < firstCoreCauchy χ σ := by
  have hA : 0 < 1 / (2 * Real.pi) := by positivity
  have hratio := firstGrowingRatio_strictMono hσ
  have hfield := firstField_pos σ
  have hg : firstGrowingRatio 1 * firstField σ < firstGrowing σ := by
    rw [firstGrowing_eq_ratio]
    exact mul_lt_mul_of_pos_right hratio hfield
  have hprod := mul_lt_mul_of_pos_right hg hA
  have hb := mul_le_mul_of_nonneg_left (firstCauchyB_core_le χ) hfield.le
  have hw : firstCoreCauchy χ σ =
      (firstGrowing σ * (1 / (2 * Real.pi)) -
        firstField σ * firstCauchyB (fullCoreSource χ) 1) / 2 := by
    unfold firstCoreCauchy firstCauchy
    rw [firstCauchyA_core_tail χ hσ.le, firstCauchyB_core_tail χ hσ.le]
  rw [hw]
  simp only [div_eq_mul_inv, one_mul] at hprod hb ⊢
  nlinarith only [hprod, hb]

end Steklov.Realization.Analytic.Neck
