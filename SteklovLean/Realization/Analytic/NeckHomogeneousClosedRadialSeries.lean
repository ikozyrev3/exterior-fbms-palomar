module

public import SteklovLean.Realization.Analytic.Holder.CircleC2FirstMoment
public import SteklovLean.Realization.Analytic.NeckHomogeneousGlobalDerivative
public import SteklovLean.Realization.Analytic.NeckHomogeneousRadialDifferentiation

@[expose] public section

/-! # A continuous radial first derivative on the entire closed cylinder
Positive Hölder exponent is explicit. Norm summability follows from actual
boundary coefficient decay and the global O(k) scalar derivative estimate.
-/
open scoped NNReal
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder

def homogeneousHigherRadialTerm (S : ℝ) {α : ℝ≥0} (f g : CircleC2Jet α) (sine : Bool) (k : ℕ) :
    C(AngularCylinder S, ℝ) :=
  ⟨fun p => harmonicDirichletRadial (k + 2) S (circleC2RealCoefficient f sine (k + 2))
      (circleC2RealCoefficient g sine (k + 2)) sine (p.1, p.2),
    (harmonicDirichletRadial (k + 2) S (circleC2RealCoefficient f sine (k + 2))
      (circleC2RealCoefficient g sine (k + 2)) sine).continuous.comp (continuous_subtype_val.prodMap continuous_id)⟩

theorem homogeneousHigherRadialTerm_norm_bound {S : ℝ} (hS : 1 ≤ S)
    {α : ℝ≥0} (f g : CircleC2Jet α) (sine : Bool) (k : ℕ) :
    ‖homogeneousHigherRadialTerm S f g sine k‖ ≤ 3 * ((k + 2 : ℕ) : ℝ) *
      (|circleC2RealCoefficient f sine (k + 2)| + |circleC2RealCoefficient g sine (k + 2)|) := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro p
  change ‖modeDirichletDerivative ((k + 2 : ℕ) : ℝ) S _ _ p.1 *
    realAngularMode (2 * Real.pi) sine ((k + 2 : ℕ) : ℤ) p.2‖ ≤ _
  rw [Real.norm_eq_abs, abs_mul, ← (hasDerivAt_modeDirichlet ((k + 2 : ℕ) : ℝ) S _ _ p.1).deriv]
  apply (show |deriv (modeDirichlet ((k + 2 : ℕ) : ℝ) S _ _) p.1| *
      |realAngularMode (2 * Real.pi) sine ((k + 2 : ℕ) : ℤ) p.2| ≤
      |deriv (modeDirichlet ((k + 2 : ℕ) : ℝ) S _ _) p.1| from
    by simpa only [mul_one] using mul_le_mul_of_nonneg_left (abs_realAngularMode_le_one _ _ _) (abs_nonneg _)).trans
  exact abs_deriv_modeDirichlet_global (by exact_mod_cast (show 2 ≤ k + 2 by omega)) hS p.1.property _ _

theorem summable_norm_homogeneousHigherRadialTerm {S : ℝ} (hS : 1 ≤ S)
    {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα : (α : ℝ) ≤ 1) (f g : CircleC2Jet α) (sine : Bool) :
    Summable (fun k => ‖homogeneousHigherRadialTerm S f g sine k‖) := by
  have hs := ((summable_circleC2RealCoefficient_first_moment hα0 hα f sine).add
    (summable_circleC2RealCoefficient_first_moment hα0 hα g sine)).mul_left 3
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (homogeneousHigherRadialTerm_norm_bound hS f g sine)
  convert! hs using 1
  ext k
  ring

def homogeneousHigherRadialSum (S : ℝ) {α : ℝ≥0} (f g : CircleC2Jet α) (sine : Bool) :
    C(AngularCylinder S, ℝ) := ∑' k, homogeneousHigherRadialTerm S f g sine k

theorem hasSum_homogeneousHigherRadialTerm {S : ℝ} (hS : 1 ≤ S)
    {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα : (α : ℝ) ≤ 1) (f g : CircleC2Jet α) (sine : Bool) :
    HasSum (homogeneousHigherRadialTerm S f g sine) (homogeneousHigherRadialSum S f g sine) :=
  (Summable.of_norm (summable_norm_homogeneousHigherRadialTerm hS hα0 hα f g sine)).hasSum

theorem homogeneousFirstRadialLift_eq_closed_sum {S : ℝ} (hS : 1 ≤ S)
    {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα : (α : ℝ) ≤ 1) (f g : CircleC2Jet α) (sine : Bool)
    (t : Set.Icc (-S) S) (θ : AddCircle (2 * Real.pi)) :
    homogeneousFirstRadialLift S f g sine θ t = homogeneousHigherRadialSum S f g sine (t, θ) := by
  have hs := (ContinuousMap.evalCLM ℝ (t, θ)).hasSum (hasSum_homogeneousHigherRadialTerm hS hα0 hα f g sine)
  change HasSum (fun k : ℕ => harmonicDirichletRadial (k + 2) S
    (circleC2RealCoefficient f sine (k + 2)) (circleC2RealCoefficient g sine (k + 2)) sine ((t : ℝ), θ))
    (homogeneousHigherRadialSum S f g sine (t, θ)) at hs
  exact hs.tsum_eq

end Steklov.Realization.Analytic.Neck
