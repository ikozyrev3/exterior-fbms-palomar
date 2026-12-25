module

public import SteklovLean.Realization.Analytic.Holder.Source

@[expose] public section

/-! # Actual norm-nonincreasing Hölder pullback between distinct metric carriers -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

def isometricPullbackSource {α : ℝ≥0} (φ : C(X,Y)) (hφ : Isometry φ) (q : Source Y α) : Source X α :=
  ofBounded ((values q).compContinuous φ) ‖q‖ (fun x z => by
    exact (values_holder_bound q (φ x) (φ z)).trans_eq (by rw [hφ.dist_eq]))

@[simp] theorem isometricPullbackSource_values {α : ℝ≥0} (φ : C(X,Y)) (hφ : Isometry φ)
    (q : Source Y α) (x : X) : values (isometricPullbackSource φ hφ q) x = values q (φ x) := rfl

theorem norm_isometricPullbackSource_le {α : ℝ≥0} (φ : C(X,Y)) (hφ : Isometry φ) (q : Source Y α) :
    ‖isometricPullbackSource φ hφ q‖ ≤ ‖q‖ := by
  apply (norm_ofBounded_le _ (norm_nonneg q) _).trans
  apply max_le
  · apply (BoundedContinuousFunction.norm_le (norm_nonneg q)).mpr
    intro x
    exact abs_values_le_norm q (φ x)
  · exact le_refl _

def isometricPullbackLinear (α : ℝ≥0) (φ : C(X,Y)) (hφ : Isometry φ) : Source Y α →ₗ[ℝ] Source X α where
  toFun := isometricPullbackSource φ hφ
  map_add' := by intro q r; apply source_ext; intro x; rfl
  map_smul' := by intro c q; apply source_ext; intro x; rfl

def isometricPullbackCLM (α : ℝ≥0) (φ : C(X,Y)) (hφ : Isometry φ) : Source Y α →L[ℝ] Source X α :=
  (isometricPullbackLinear α φ hφ).mkContinuous 1 (by
    intro q
    simpa only [one_mul] using! norm_isometricPullbackSource_le φ hφ q)

@[simp] theorem isometricPullbackCLM_values (α : ℝ≥0) (φ : C(X,Y)) (hφ : Isometry φ)
    (q : Source Y α) (x : X) : values (isometricPullbackCLM α φ hφ q) x = values q (φ x) := rfl


end Steklov.Realization.Analytic.Holder
