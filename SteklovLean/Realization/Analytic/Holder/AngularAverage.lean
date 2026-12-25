module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import SteklovLean.Realization.Analytic.Holder.Source

@[expose] public section

/-! # Angular averaging of genuine Hölder sources
A probability average with a bounded continuous real weight is a contraction
from the complete product-domain Hölder carrier to the base-domain carrier.
No Fourier summability or extra regularity is required of the source.
-/

open scoped BoundedContinuousFunction NNReal
noncomputable section
namespace Steklov.Realization.Analytic.Holder
open MeasureTheory

variable {X Y : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace Y] [CompactSpace Y]
  [MeasurableSpace Y] [BorelSpace Y]
variable (μ : Measure Y) [IsProbabilityMeasure μ] (k : Y → ℝ)
  (hk : Continuous k) (hb : ∀ y, |k y| ≤ 1)

/-- Scalar integration against an actual fixed angular weight. -/
def angularAverage {α : ℝ≥0} (q : Source (X × Y) α) (x : X) : ℝ :=
  ∫ y, k y * values q (x, y) ∂μ

include hk hb

omit hk [CompactSpace X] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem integrand_bound {α : ℝ≥0} (q : Source (X × Y) α) (x : X) (y : Y) :
    |k y * values q (x, y)| ≤ ‖q‖ := by
  rw [abs_mul]
  exact (mul_le_mul (hb y) (abs_values_le_norm q (x, y)) (abs_nonneg _) (by norm_num)).trans_eq
    (one_mul _)

omit [CompactSpace X] [CompactSpace Y] in
theorem integrable_angularAverage {α : ℝ≥0} (q : Source (X × Y) α) (x : X) :
    Integrable (fun y => k y * values q (x, y)) μ := by
  have hc : Continuous (fun y => k y * values q (x, y)) :=
    hk.mul ((values q).continuous.comp (continuous_const.prodMk continuous_id))
  exact Integrable.of_bound hc.aestronglyMeasurable ‖q‖
    (Filter.Eventually.of_forall (fun y => by simpa only [Real.norm_eq_abs] using integrand_bound k hb q x y))

omit hb in
theorem continuous_angularAverage {α : ℝ≥0} (q : Source (X × Y) α) :
    Continuous (angularAverage μ k q) := by
  have hc : Continuous (Function.uncurry (fun x : X => fun y : Y => k y * values q (x, y))) :=
    (hk.comp continuous_snd).mul (values q).continuous
  change Continuous (fun x : X => ∫ y, k y * values q (x, y) ∂μ)
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ := μ) hc isCompact_univ

omit hk [CompactSpace X] [CompactSpace Y] [BorelSpace Y] in
theorem abs_angularAverage_le {α : ℝ≥0} (q : Source (X × Y) α) (x : X) :
    |angularAverage μ k q x| ≤ ‖q‖ := by
  have h := norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun y => k y * values q (x, y)) (C := ‖q‖)
    (Filter.Eventually.of_forall (fun y => by
      simpa only [Real.norm_eq_abs] using integrand_bound k hb q x y))
  simpa only [angularAverage, Real.norm_eq_abs, probReal_univ, mul_one] using h

omit [CompactSpace X] [CompactSpace Y] in
theorem angularAverage_holder {α : ℝ≥0} (q : Source (X × Y) α) (x x' : X) :
    |angularAverage μ k q x - angularAverage μ k q x'| ≤ ‖q‖ * dist x x' ^ (α : ℝ) := by
  have heq : angularAverage μ k q x - angularAverage μ k q x' =
      ∫ y, k y * (values q (x, y) - values q (x', y)) ∂μ := by
    rw [angularAverage, angularAverage, ← integral_sub
      (integrable_angularAverage μ k hk hb q x) (integrable_angularAverage μ k hk hb q x')]
    congr 1
    funext y
    ring
  rw [heq]
  have h := norm_integral_le_of_norm_le_const (μ := μ) (C := ‖q‖ * dist x x' ^ (α : ℝ))
    (Filter.Eventually.of_forall (fun y => by
      rw [Real.norm_eq_abs, abs_mul]
      have hq := values_holder_bound q (x, y) (x', y)
      simp only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] at hq
      exact (mul_le_mul (hb y) hq (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)))
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using h

/-- The averaged values, with their proved Hölder bound, in the complete carrier. -/
def angularAverageSource {α : ℝ≥0} (q : Source (X × Y) α) : Source X α :=
  ofBounded (BoundedContinuousFunction.mkOfCompact
    ⟨angularAverage μ k q, continuous_angularAverage μ k hk q⟩) ‖q‖ (angularAverage_holder μ k hk hb q)

@[simp] theorem angularAverageSource_apply {α : ℝ≥0} (q : Source (X × Y) α) (x : X) :
    values (angularAverageSource μ k hk hb q) x = angularAverage μ k q x := rfl

theorem norm_angularAverageSource_le {α : ℝ≥0} (q : Source (X × Y) α) :
    ‖angularAverageSource μ k hk hb q‖ ≤ ‖q‖ := by
  apply (norm_ofBounded_le _ (norm_nonneg q) _).trans
  apply max_le _ le_rfl
  exact (BoundedContinuousFunction.norm_le (norm_nonneg q)).2 (abs_angularAverage_le μ k hb q)

theorem angularAverageSource_add {α : ℝ≥0} (q r : Source (X × Y) α) :
    angularAverageSource μ k hk hb (q + r) =
      angularAverageSource μ k hk hb q + angularAverageSource μ k hk hb r := by
  apply source_ext
  intro x
  change (∫ y, k y * (values q (x, y) + values r (x, y)) ∂μ) =
    (∫ y, k y * values q (x, y) ∂μ) + ∫ y, k y * values r (x, y) ∂μ
  simp_rw [mul_add]
  exact integral_add (integrable_angularAverage μ k hk hb q x) (integrable_angularAverage μ k hk hb r x)

theorem angularAverageSource_smul {α : ℝ≥0} (c : ℝ) (q : Source (X × Y) α) :
    angularAverageSource μ k hk hb (c • q) = c • angularAverageSource μ k hk hb q := by
  apply source_ext
  intro x
  change (∫ y, k y * (c * values q (x, y)) ∂μ) = c * ∫ y, k y * values q (x, y) ∂μ
  have heq : (fun y => k y * (c * values q (x, y))) =
      (fun y => c * (k y * values q (x, y))) := by funext y; ring
  rw [heq, integral_const_mul]


def angularAverageLinear (α : ℝ≥0) : Source (X × Y) α →ₗ[ℝ] Source X α where
  toFun := angularAverageSource μ k hk hb
  map_add' := angularAverageSource_add μ k hk hb
  map_smul' := angularAverageSource_smul μ k hk hb

def angularAverageCLM (α : ℝ≥0) : Source (X × Y) α →L[ℝ] Source X α :=
  LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ) (E := Source (X × Y) α) (F := Source X α)
    (angularAverageLinear μ k hk hb α) 1 (by
      intro q
      change ‖angularAverageSource μ k hk hb q‖ ≤ 1 * ‖q‖
      simpa only [one_mul] using norm_angularAverageSource_le μ k hk hb q)

@[simp] theorem angularAverageCLM_apply (α : ℝ≥0) (q : Source (X × Y) α) (x : X) :
    values (angularAverageCLM μ k hk hb α q) x = ∫ y, k y * values q (x, y) ∂μ := rfl

instance angularAverageOperatorNorm (α : ℝ≥0) : Norm (Source (X × Y) α →L[ℝ] Source X α) :=
  ContinuousLinearMap.hasOpNorm (𝕜 := ℝ) (𝕜₂ := ℝ) (E := Source (X × Y) α)
    (F := Source X α) (σ₁₂ := RingHom.id ℝ)

theorem norm_angularAverageCLM_le (α : ℝ≥0) : ‖angularAverageCLM (X := X) μ k hk hb α‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro q
  change ‖angularAverageSource μ k hk hb q‖ ≤ 1 * ‖q‖
  simpa only [one_mul] using norm_angularAverageSource_le μ k hk hb q

end Steklov.Realization.Analytic.Holder
