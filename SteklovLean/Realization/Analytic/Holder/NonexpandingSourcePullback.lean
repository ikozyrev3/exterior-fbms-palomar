module

public import SteklovLean.Realization.Analytic.Holder.Source

@[expose] public section

/-! Norm-contracting genuine Hölder pullback by a nonexpanding map. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

def nonexpandingSourcePullback {α : ℝ≥0} (φ : C(X,Y)) (hφ : LipschitzWith 1 φ)
    (q : Source Y α) : Source X α :=
  ofBounded ((values q).compContinuous φ) ‖q‖ (fun x y => by
    apply (values_holder_bound q (φ x) (φ y)).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg q)
    apply Real.rpow_le_rpow dist_nonneg _ α.coe_nonneg
    simpa only [NNReal.coe_one,one_mul] using hφ.dist_le_mul x y)

@[simp] theorem nonexpandingSourcePullback_values {α : ℝ≥0} (φ : C(X,Y)) (hφ : LipschitzWith 1 φ)
    (q : Source Y α) (x : X) : values (nonexpandingSourcePullback φ hφ q) x = values q (φ x) := rfl

theorem norm_nonexpandingSourcePullback_le {α : ℝ≥0} (φ : C(X,Y)) (hφ : LipschitzWith 1 φ)
    (q : Source Y α) : ‖nonexpandingSourcePullback φ hφ q‖ ≤ ‖q‖ := by
  apply (norm_ofBounded_le _ (norm_nonneg q) _).trans
  apply max_le
  · exact (BoundedContinuousFunction.norm_le (norm_nonneg q)).mpr (fun x => abs_values_le_norm q (φ x))
  · exact le_refl _

def nonexpandingSourcePullbackLinear (α : ℝ≥0) (φ : C(X,Y)) (hφ : LipschitzWith 1 φ) :
    Source Y α →ₗ[ℝ] Source X α where
  toFun := nonexpandingSourcePullback φ hφ
  map_add' := by intro u v; apply source_ext; intro x; rfl
  map_smul' := by intro c u; apply source_ext; intro x; rfl

def nonexpandingSourcePullbackCLM (α : ℝ≥0) (φ : C(X,Y)) (hφ : LipschitzWith 1 φ) :
    Source Y α →L[ℝ] Source X α :=
  (nonexpandingSourcePullbackLinear α φ hφ).mkContinuous 1 (fun q => by
    simpa only [one_mul] using! norm_nonexpandingSourcePullback_le φ hφ q)


end Steklov.Realization.Analytic.Holder
