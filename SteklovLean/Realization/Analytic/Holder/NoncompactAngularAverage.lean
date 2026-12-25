module

public import SteklovLean.Realization.Analytic.Holder.AngularAverage
public import SteklovLean.Realization.Analytic.Holder.SourceHolderNorm

@[expose] public section

/-! Angular averaging on a general metric base, without compactness of that
base. Positive Holder exponent supplies continuity of the actual average. -/
noncomputable section
open scoped NNReal BoundedContinuousFunction
namespace Steklov.Realization.Analytic.Holder
open MeasureTheory
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
variable (μ : Measure Y) [IsProbabilityMeasure μ] (k : Y → ℝ)
  (hk : Continuous k) (hb : ∀ y, |k y|≤1)

include hk hb

theorem noncompact_angularAverage_continuous {α : ℝ≥0} (hα : 0<(α : ℝ))
    (q : Source (X × Y) α) : Continuous (angularAverage μ k q) := by
  have hh : HolderWith ‖q‖₊ α (angularAverage μ k q) :=
    holderWith_of_real_bound _ (angularAverage_holder μ k hk hb q)
  exact hh.continuous (by exact_mod_cast hα)

def noncompactAngularAverageValues {α : ℝ≥0} (hα : 0<(α : ℝ))
    (q : Source (X × Y) α) : X →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (angularAverage μ k q)
    (noncompact_angularAverage_continuous μ k hk hb hα q) ‖q‖
    (fun x => by simpa only [Real.norm_eq_abs] using abs_angularAverage_le μ k hb q x)

def noncompactAngularAverageSource {α : ℝ≥0} (hα : 0<(α : ℝ))
    (q : Source (X × Y) α) : Source X α :=
  ofBounded (noncompactAngularAverageValues μ k hk hb hα q) ‖q‖
    (angularAverage_holder μ k hk hb q)


theorem norm_noncompactAngularAverageSource_le {α : ℝ≥0} (hα : 0<(α : ℝ))
    (q : Source (X × Y) α) : ‖noncompactAngularAverageSource μ k hk hb hα q‖≤‖q‖ := by
  apply (norm_ofBounded_le _ (norm_nonneg q) _).trans
  apply max_le _ le_rfl
  apply (BoundedContinuousFunction.norm_le (norm_nonneg q)).mpr
  intro x
  simpa only [Real.norm_eq_abs] using! abs_angularAverage_le μ k hb q x


end Steklov.Realization.Analytic.Holder
