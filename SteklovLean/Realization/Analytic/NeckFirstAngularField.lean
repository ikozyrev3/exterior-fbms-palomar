module

public import SteklovLean.Realization.Analytic.NeckFirstEndValues
public import SteklovLean.Realization.Analytic.NeckSeparatedClassicalField

@[expose] public section

/-! # Actual first angular homogeneous-with-source fields
The cutoff `ForceProfileCutoff` is an argument. A cutoff is constructed in `Analytic.ForceProfileCutoffExists`. The construction has genuine
coordinate derivatives, zero waist gauge, and prescribed endpoint values.
-/
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder Interface

def firstEndValueMap (χ : ForceProfileCutoff) (S a b : ℝ) : C(ℝ, ℝ) :=
  ⟨firstEndSolution χ S a b, (firstEndSolution_c2 χ S a b).continuous⟩

def firstEndRadialMap (χ : ForceProfileCutoff) (S a b : ℝ) : C(ℝ, ℝ) :=
  ⟨firstEndSolutionDerivative χ S a b, continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_firstEndSolutionDerivative χ S a b t).continuousAt⟩

def firstEndSecondMap (χ : ForceProfileCutoff) (S a b : ℝ) : C(ℝ, ℝ) :=
  ⟨fun t => firstEndCoefficient χ S a b * fullCoreSource χ t +
    (1 - 2 * neckPotential t) * firstEndSolution χ S a b t, by
    have hp : Continuous neckPotential := continuous_iff_continuousAt.mpr
      fun t => (hasDerivAt_neckPotential t).continuousAt
    exact (continuous_const.mul (continuous_fullCoreSource χ)).add
      ((continuous_const.sub (continuous_const.mul hp)).mul (firstEndSolution_c2 χ S a b).continuous)⟩

def firstHarmonicClassicalField (χ : ForceProfileCutoff) (S a b : ℝ) (sine : Bool) : ClassicalCylinderField :=
  separatedClassicalCylinderField (firstEndValueMap χ S a b) (firstEndRadialMap χ S a b)
    (firstEndSecondMap χ S a b) (hasDerivAt_firstEndSolution χ S a b)
    (hasDerivAt_firstEndSolutionDerivative χ S a b) sine 1

theorem firstHarmonicClassicalField_jacobi (χ : ForceProfileCutoff) (S a b t : ℝ)
    (sine : Bool) (θ : AddCircle (2 * Real.pi)) :
    classicalCylinderJacobiSlice (firstHarmonicClassicalField χ S a b sine) t θ =
      firstEndCoefficient χ S a b * fullCoreSource χ t * realAngularMode (2 * Real.pi) sine 1 θ := by
  calc
    _ = (firstEndSecondMap χ S a b t + (2 * neckPotential t - ((1 : ℕ) : ℝ)^2) *
        firstEndValueMap χ S a b t) * realAngularMode (2 * Real.pi) sine ((1 : ℕ) : ℤ) θ :=
      separatedClassicalCylinderField_jacobi _ _ _ _ _ sine 1 t θ
    _ = _ := by
      simp only [firstEndSecondMap, firstEndValueMap, ContinuousMap.coe_mk, Nat.cast_one]
      ring

theorem firstHarmonicClassicalField_left (χ : ForceProfileCutoff) {S : ℝ} (hS : 1 < S)
    (a b : ℝ) (sine : Bool) (θ : AddCircle (2 * Real.pi)) :
    (firstHarmonicClassicalField χ S a b sine).value (-S, θ) =
      a * realAngularMode (2 * Real.pi) sine 1 θ := by
  change firstEndSolution χ S a b (-S) * _ = _
  simpa only [Nat.cast_one] using congrArg
    (fun x : ℝ => x * realAngularMode (2 * Real.pi) sine ((1 : ℕ) : ℤ) θ) (firstEndSolution_left χ hS a b)

theorem firstHarmonicClassicalField_right (χ : ForceProfileCutoff) {S : ℝ} (hS : 1 < S)
    (a b : ℝ) (sine : Bool) (θ : AddCircle (2 * Real.pi)) :
    (firstHarmonicClassicalField χ S a b sine).value (S, θ) =
      b * realAngularMode (2 * Real.pi) sine 1 θ := by
  change firstEndSolution χ S a b S * _ = _
  simpa only [Nat.cast_one] using congrArg
    (fun x : ℝ => x * realAngularMode (2 * Real.pi) sine ((1 : ℕ) : ℤ) θ) (firstEndSolution_right χ hS a b)

theorem firstHarmonicClassicalField_waist (χ : ForceProfileCutoff) (S a b : ℝ)
    (sine : Bool) (θ : AddCircle (2 * Real.pi)) :
    (firstHarmonicClassicalField χ S a b sine).value (0, θ) = 0 := by
  change firstEndSolution χ S a b 0 * _ = _
  rw [firstEndSolution_waist, zero_mul]

theorem firstHarmonicClassicalField_radial (χ : ForceProfileCutoff) (S a b t : ℝ)
    (sine : Bool) (θ : AddCircle (2 * Real.pi)) :
    (firstHarmonicClassicalField χ S a b sine).radial (t, θ) =
      deriv (firstEndSolution χ S a b) t * realAngularMode (2 * Real.pi) sine 1 θ := by
  rw [(hasDerivAt_firstEndSolution χ S a b t).deriv]
  change firstEndSolutionDerivative χ S a b t * realAngularMode (2 * Real.pi) sine ((1 : ℕ) : ℤ) θ = _
  simp only [Nat.cast_one]

end Steklov.Realization.Analytic.Neck
