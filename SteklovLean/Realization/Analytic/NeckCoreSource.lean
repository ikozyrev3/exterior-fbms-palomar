module

public import SteklovLean.Realization.Analytic.Interface.ForceProfileCutoff
public import SteklovLean.Realization.Analytic.NeckCollarSource
public import SteklovLean.Realization.Analytic.NeckFirstTailBounds

@[expose] public section

/-!
# Exact normalization of the force-profile core sources

For any cutoff satisfying the named §6 interface, derive the positive mass
Iχ = ∫χ sech² and the exact weighted pairings 1/π and 2/π. No positivity or
normalization conclusion is assumed as part of the interface.
-/

noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Interface

variable (χ : ForceProfileCutoff)

def coreDensity (t : ℝ) : ℝ := χ.χ t * firstField t ^ 2

def coreMass : ℝ := ∫ t : ℝ, coreDensity χ t

def fullCoreSource (t : ℝ) : ℝ := χ.χ t * firstField t / (Real.pi * coreMass χ)

def halfCoreSource (t : ℝ) : ℝ := 2 * fullCoreSource χ t

theorem continuous_firstField_core : Continuous firstField :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_firstField t).continuousAt

theorem hasCompactSupport_cutoff : HasCompactSupport χ.χ := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
  exact (subset_tsupport χ.χ).trans (χ.tsupport_subset.trans Set.Ioo_subset_Icc_self)

theorem continuous_coreDensity : Continuous (coreDensity χ) :=
  χ.smooth.continuous.mul (continuous_firstField_core.pow 2)

theorem hasCompactSupport_coreDensity : HasCompactSupport (coreDensity χ) :=
  (hasCompactSupport_cutoff χ).mul_right

theorem integrable_coreDensity : MeasureTheory.Integrable (coreDensity χ) :=
  (continuous_coreDensity χ).integrable_of_hasCompactSupport (hasCompactSupport_coreDensity χ)

theorem coreMass_pos : 0 < coreMass χ := by
  obtain ⟨t, ht⟩ := χ.nonzero
  apply MeasureTheory.integral_pos_of_integrable_nonneg_nonzero
    (continuous_coreDensity χ) (integrable_coreDensity χ)
    (fun x => mul_nonneg (χ.nonneg x) (sq_nonneg _))
  exact mul_ne_zero ht (pow_ne_zero _ (firstField_pos t).ne')

theorem continuous_fullCoreSource : Continuous (fullCoreSource χ) :=
  (χ.smooth.continuous.mul continuous_firstField_core).div_const _

theorem hasCompactSupport_fullCoreSource : HasCompactSupport (fullCoreSource χ) := by
  have h : HasCompactSupport ((χ.χ * firstField) *
      (fun _ : ℝ => (Real.pi * coreMass χ)⁻¹)) :=
    ((hasCompactSupport_cutoff χ).mul_right).mul_right
  unfold fullCoreSource
  simp_rw [div_eq_mul_inv]
  exact h

theorem integrable_firstField_fullCoreSource :
    MeasureTheory.Integrable (fun t => firstField t * fullCoreSource χ t) :=
  (continuous_firstField_core.mul (continuous_fullCoreSource χ)).integrable_of_hasCompactSupport
    ((hasCompactSupport_fullCoreSource χ).mul_left)

/-- The angular cos²/sin² integral π supplies the remaining normalization. -/
theorem firstPairing_fullCoreSource : firstPairing (fullCoreSource χ) = 1 / Real.pi := by
  have heq : (fun t => firstField t * fullCoreSource χ t) =
      fun t => coreDensity χ t / (Real.pi * coreMass χ) := by
    funext t
    dsimp [fullCoreSource, coreDensity]
    ring
  unfold firstPairing
  rw [heq, MeasureTheory.integral_div]
  change coreMass χ / (Real.pi * coreMass χ) = 1 / Real.pi
  have hm := (coreMass_pos χ).ne'
  field_simp

theorem firstPairing_fullCoreSource_ne_zero : firstPairing (fullCoreSource χ) ≠ 0 := by
  rw [firstPairing_fullCoreSource]
  exact div_ne_zero one_ne_zero Real.pi_ne_zero


/-- A uniform bound for the scalar weighted projection, using both tails. -/
theorem abs_firstPairing_le {q : ℝ → ℝ} {Q : ℝ} (hQ : 0 ≤ Q)
    (hq : ∀ t, |q t| ≤ Q)
    (hi : MeasureTheory.Integrable (fun t => firstField t * q t)) :
    |firstPairing q| ≤ 4 * Q := by
  rw [← firstLeftTail_add_rightTail hi 0]
  have ht := abs_add_le (firstLeftTail q 0) (firstRightTail q 0)
  have hl := abs_firstLeftTail_le hQ hq 0
  have hr := abs_firstRightTail_le hQ hq 0
  simp only [neg_zero, Real.exp_zero, mul_one] at hl hr
  linarith

theorem abs_fullSourceCoefficient_le {q : ℝ → ℝ} {Q : ℝ} (hQ : 0 ≤ Q)
    (hq : ∀ t, |q t| ≤ Q)
    (hi : MeasureTheory.Integrable (fun t => firstField t * q t)) :
    |firstSourceCoefficient q (fullCoreSource χ)| ≤ 4 * Real.pi * Q := by
  have heq : firstSourceCoefficient q (fullCoreSource χ) = -Real.pi * firstPairing q := by
    rw [firstSourceCoefficient, firstPairing_fullCoreSource]
    field_simp
  rw [heq, abs_mul, abs_neg, abs_of_pos Real.pi_pos]
  have h := mul_le_mul_of_nonneg_left (abs_firstPairing_le hQ hq hi) Real.pi_pos.le
  nlinarith


/-- The finite-neck continuation and normalized full source satisfy the
compatibility condition, without assuming it as a separate hypothesis. -/
theorem firstPairing_corrected_collar_full {S : ℝ} (hS : 0 ≤ S)
    {q : Set.Icc (-S) S → ℝ} (hq : Continuous q) :
    firstPairing (correctedFirstSource (collarSource hS q) (fullCoreSource χ)) = 0 :=
  firstPairing_corrected_eq_zero (integrable_firstField_collarSource hS hq)
    (integrable_firstField_fullCoreSource χ) (firstPairing_fullCoreSource_ne_zero χ)


end Steklov.Realization.Analytic.Neck
