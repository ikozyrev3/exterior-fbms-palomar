module

public import SteklovLean.Realization.Analytic.NeckContinuousMoments
public import SteklovLean.Realization.Analytic.NeckNonconstantNormalTrace

@[expose] public section

/-! # Genuine zero first waist gauge of the combined height
Bounded angular readings pass through the actual uniformly convergent higher
height series. No missing first moments are assumed for the solution.
-/
open scoped NNReal
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder Interface

theorem homogeneousHigherTerm_first_moment_zero {S : ℝ} {α : ℝ≥0} (f g : CircleC2Jet α)
    (t : Set.Icc (-S) S) (sine read : Bool) (k : ℕ) :
    cylinderMomentCLM t read 1 (homogeneousHigherTerm (S := S) f g sine k) = 0 := by
  change angularMoment (2 * Real.pi)
    (fun θ => modeDirichlet ((k + 2 : ℕ) : ℝ) S (circleC2RealCoefficient f sine (k + 2))
      (circleC2RealCoefficient g sine (k + 2)) t * realAngularMode (2 * Real.pi) sine ((k + 2 : ℕ) : ℤ) θ) read 1 = 0
  exact angularMoment_higher_mode_first _ sine read (by omega)

theorem homogeneousHigherSum_first_moment_zero {S : ℝ} (hS : 0 < S) {α : ℝ≥0}
    (hα : (α : ℝ) ≤ 1) (f g : CircleC2Jet α) (t : Set.Icc (-S) S) (sine read : Bool) :
    cylinderMomentCLM t read 1 (homogeneousHigherSum S f g sine) = 0 := by
  have hs := (cylinderMomentCLM t read 1).hasSum (hasSum_homogeneousHigherTerm hS hα f g sine)
  change HasSum (fun k => cylinderMomentCLM t read 1 (homogeneousHigherTerm (S := S) f g sine k))
    (cylinderMomentCLM t read 1 (homogeneousHigherSum S f g sine)) at hs
  have hz : HasSum (fun _ : ℕ => (0 : ℝ)) (cylinderMomentCLM t read 1 (homogeneousHigherSum S f g sine)) := by
    simpa only [homogeneousHigherTerm_first_moment_zero] using hs
  exact hz.unique hasSum_zero

theorem homogeneousHigherSumAll_first_moment_zero {S : ℝ} (hS : 0 < S) {α : ℝ≥0}
    (hα : (α : ℝ) ≤ 1) (f g : CircleC2Jet α) (t : Set.Icc (-S) S) (read : Bool) :
    cylinderMomentCLM t read 1 (homogeneousHigherSumAll S f g) = 0 := by
  rw [homogeneousHigherSumAll, map_add, homogeneousHigherSum_first_moment_zero hS hα,
    homogeneousHigherSum_first_moment_zero hS hα, add_zero]

theorem nonconstantDirichletHeight_waist_gauge (χ : ForceProfileCutoff) {S : ℝ} (hS : 0 < S)
    {α : ℝ≥0} (hα : (α : ℝ) ≤ 1) (f g : CircleC2Jet α) (read : Bool) :
    angularMoment (2 * Real.pi)
      (fun θ => nonconstantDirichletHeight χ S f g (⟨0, by linarith, by linarith⟩, θ)) read 1 = 0 := by
  let t : Set.Icc (-S) S := ⟨0, by linarith, by linarith⟩
  have hf : cylinderSliceCLM t (restrictRealCylinder (firstDirichletClassicalField χ S f g).value) = 0 := by
    ext θ
    exact firstAngularClassicalPair_waist χ S _ _ _ _ θ
  have hz : cylinderMomentCLM t read 1 (restrictRealCylinder (firstDirichletClassicalField χ S f g).value) = 0 := by
    change continuousAngularMomentCLM read 1 (cylinderSliceCLM t (restrictRealCylinder (firstDirichletClassicalField χ S f g).value)) = 0
    rw [hf, map_zero]
  change cylinderMomentCLM t read 1 (nonconstantDirichletHeight χ S f g) = 0
  rw [nonconstantDirichletHeight, map_add, hz, homogeneousHigherSumAll_first_moment_zero hS hα, add_zero]

end Steklov.Realization.Analytic.Neck
