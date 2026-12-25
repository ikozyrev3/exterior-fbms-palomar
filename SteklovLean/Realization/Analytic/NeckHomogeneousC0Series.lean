module

public import SteklovLean.Realization.Analytic.Holder.CircleC2Coefficients
public import SteklovLean.Realization.Analytic.NeckAngularC0
public import SteklovLean.Realization.Analytic.NeckFiniteDirichletError
public import SteklovLean.Realization.Analytic.NeckHarmonicDirichlet
public import SteklovLean.Realization.Analytic.NeckHomogeneousMaximum

@[expose] public section

/-! # Actual uniformly convergent homogeneous higher angular heights
The scalar fields solve the homogeneous equation and carry the original
boundary coefficients. Only C⁰ reconstruction is asserted in this module.
-/
open scoped NNReal
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder

def homogeneousHigherTerm {S : ℝ} {α : ℝ≥0} (f g : CircleC2Jet α) (sine : Bool) (k : ℕ) :
    C(AngularCylinder S, ℝ) :=
  ⟨fun p => harmonicDirichlet (k + 2) S (circleC2RealCoefficient f sine (k + 2))
      (circleC2RealCoefficient g sine (k + 2)) sine (p.1, p.2),
    (harmonicDirichlet (k + 2) S (circleC2RealCoefficient f sine (k + 2))
      (circleC2RealCoefficient g sine (k + 2)) sine).continuous.comp
      (continuous_subtype_val.prodMap continuous_id)⟩

theorem homogeneousHigherTerm_norm_bound {S : ℝ} (hS : 0 < S) {α : ℝ≥0} (hα : (α : ℝ) ≤ 1)
    (f g : CircleC2Jet α) (sine : Bool) (k : ℕ) :
    ‖homogeneousHigherTerm (S := S) f g sine k‖ ≤ Real.pi * (‖f‖ + ‖g‖) / ((k + 2 : ℕ) : ℝ) ^ 2 := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro p
  rw [Real.norm_eq_abs]
  change |modeDirichlet ((k + 2 : ℕ) : ℝ) S (circleC2RealCoefficient f sine (k + 2))
    (circleC2RealCoefficient g sine (k + 2)) p.1 * realAngularMode (2 * Real.pi) sine ((k + 2 : ℕ) : ℤ) p.2| ≤ _
  rw [abs_mul]
  calc
    _ ≤ |modeDirichlet ((k + 2 : ℕ) : ℝ) S (circleC2RealCoefficient f sine (k + 2))
        (circleC2RealCoefficient g sine (k + 2)) p.1| := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (abs_realAngularMode_le_one _ _ _) (abs_nonneg _)
    _ ≤ max |circleC2RealCoefficient f sine (k + 2)| |circleC2RealCoefficient g sine (k + 2)| :=
      abs_modeDirichlet_le_endMax (by exact_mod_cast (show 2 ≤ k + 2 by omega)) hS _ _ p.1
    _ ≤ |circleC2RealCoefficient f sine (k + 2)| + |circleC2RealCoefficient g sine (k + 2)| :=
      max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _)
    _ ≤ Real.pi * ‖f‖ / ((k + 2 : ℕ) : ℝ) ^ 2 + Real.pi * ‖g‖ / ((k + 2 : ℕ) : ℝ) ^ 2 :=
      add_le_add (circleC2RealCoefficient_quadratic_bound hα f sine _ (by omega))
        (circleC2RealCoefficient_quadratic_bound hα g sine _ (by omega))
    _ = _ := by ring

theorem summable_norm_homogeneousHigherTerm {S : ℝ} (hS : 0 < S) {α : ℝ≥0} (hα : (α : ℝ) ≤ 1)
    (f g : CircleC2Jet α) (sine : Bool) : Summable (fun k => ‖homogeneousHigherTerm (S := S) f g sine k‖) := by
  have hs : Summable (fun k : ℕ => 1 / ((k + 2 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num))
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (hs.mul_left (Real.pi * (‖f‖ + ‖g‖)))
  intro k
  simpa only [mul_one_div] using homogeneousHigherTerm_norm_bound hS hα f g sine k

def homogeneousHigherSum (S : ℝ) {α : ℝ≥0} (f g : CircleC2Jet α) (sine : Bool) : C(AngularCylinder S, ℝ) :=
  ∑' k, homogeneousHigherTerm (S := S) f g sine k

theorem hasSum_homogeneousHigherTerm {S : ℝ} (hS : 0 < S) {α : ℝ≥0} (hα : (α : ℝ) ≤ 1)
    (f g : CircleC2Jet α) (sine : Bool) :
    HasSum (homogeneousHigherTerm (S := S) f g sine) (homogeneousHigherSum S f g sine) :=
  (Summable.of_norm (summable_norm_homogeneousHigherTerm hS hα f g sine)).hasSum


end Steklov.Realization.Analytic.Neck
