module

public import SteklovLean.Realization.Analytic.Holder.CircleHigherC1Carrier
public import SteklovLean.Realization.Analytic.NeckHigherDtNOperator
public import SteklovLean.Realization.Analytic.NeckHigherModeMomentSeries

@[expose] public section

/-! # Genuine higher DtN, principal and error operators preserve the higher spectrum -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder
local instance localInstance_eeda0224_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem homogeneousHigherRadialSum_low_moment {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (f g : CircleC2Jet α) (sine read : Bool)
    (t : Set.Icc (-S) S) (n : Fin 2) :
    cylinderMomentCLM t read (n.val : ℤ) (homogeneousHigherRadialSum S f g sine) = 0 := by
  have hs := (cylinderMomentCLM t read (n.val : ℤ)).hasSum
    (hasSum_homogeneousHigherRadialTerm hS hα0 hα1.le f g sine)
  have hz (k : ℕ) : cylinderMomentCLM t read (n.val : ℤ) (homogeneousHigherRadialTerm S f g sine k) = 0 := by
    change angularMoment (2 * Real.pi) (fun θ =>
      modeDirichletDerivative ((k+2 : ℕ) : ℝ) S (circleC2RealCoefficient f sine (k+2))
        (circleC2RealCoefficient g sine (k+2)) t.val *
          realAngularMode (2 * Real.pi) sine ((k+2 : ℕ) : ℤ) θ) read (n.val : ℤ) = 0
    exact angularMoment_higher_mode_low _ sine read (by omega) n
  have hs0 : HasSum (fun _ : ℕ => (0 : ℝ))
      (cylinderMomentCLM t read (n.val : ℤ) (homogeneousHigherRadialSum S f g sine)) := by
    simpa only [hz] using! hs
  exact hs0.unique hasSum_zero


set_option maxHeartbeats 800000 in
theorem higherCircleAbsDerivativeCLM_mem_higher {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (f : CircleHigherC2Jet α) :
    higherCircleAbsDerivativeCLM hα0 hα1 f ∈ circleHigherC1Submodule α := by
  let a (sine : Bool) (k : ℕ) := ((k+2 : ℕ) : ℝ)*circleC2RealCoefficient f.val sine (k+2)
  have ha (sine : Bool) : Summable (fun k => |a sine k|) := by
    apply (summable_circleC2RealCoefficient_first_moment hα0 hα1.le f.val sine).congr
    intro k
    simp only [a,abs_mul,abs_of_nonneg (show 0 ≤ ((k+2 : ℕ) : ℝ) by positivity)]
  have he : sourceToContinuousCLM α (higherCircleAbsDerivativeCLM hα0 hα1 f).val.1 =
      continuousHigherModeSum (a false) false + continuousHigherModeSum (a true) true := by
    ext θ
    rw [ContinuousMap.add_apply,continuousHigherModeSum_value (ha false),continuousHigherModeSum_value (ha true)]
    exact higherCircleAbsDerivativeCLM_value hα0 hα1 f θ
  apply (mem_circleHigherC1Submodule_iff _).mpr
  intro read n
  change continuousAngularMomentCLM read (n.val : ℤ)
    (sourceToContinuousCLM α (higherCircleAbsDerivativeCLM hα0 hα1 f).val.1) = 0
  rw [he,map_add]
  change angularMoment (2 * Real.pi) (continuousHigherModeSum (a false) false) read (n.val : ℤ) +
    angularMoment (2 * Real.pi) (continuousHigherModeSum (a true) true) read (n.val : ℤ) = 0
  rw [continuousHigherModeSum_low_moment (ha false),continuousHigherModeSum_low_moment (ha true),add_zero]


end Steklov.Realization.Analytic.Neck
