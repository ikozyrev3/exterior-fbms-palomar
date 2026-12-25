module

public import SteklovLean.Realization.Analytic.NeckCoreSource
public import SteklovLean.Realization.Analytic.NeckFirstBounds

@[expose] public section

/-! # Scalar first-mode finite-neck solution with normalized full source
The construction joins the collar continuation, proved core normalization,
compatibility, gauged potential and C² estimates. The fixed cutoff is an
explicit interface input; no inverse or source-compatibility conclusion is
assumed. Full angular Hölder and transmission statements remain open.
-/

noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Interface

variable (χ : ForceProfileCutoff)

/-- A bound depending only on the fixed core cutoff, not the neck length. -/
theorem exists_fullCoreSource_bound : ∃ P : ℝ, 0 ≤ P ∧ ∀ t, |fullCoreSource χ t| ≤ P := by
  have hc := (continuous_fullCoreSource χ).abs
  have hs := (hasCompactSupport_fullCoreSource χ).abs
  obtain ⟨P, hP⟩ := hc.bddAbove_range_of_hasCompactSupport hs
  have h0 : |fullCoreSource χ 0| ≤ P := hP (Set.mem_range_self 0)
  exact ⟨P, (abs_nonneg _).trans h0, fun t => hP (Set.mem_range_self t)⟩

def finiteFirstCorrected {S : ℝ} (hS : 0 ≤ S) (q : Set.Icc (-S) S → ℝ) : ℝ → ℝ :=
  correctedFirstSource (collarSource hS q) (fullCoreSource χ)

def finiteFirstCoefficient {S : ℝ} (hS : 0 ≤ S) (q : Set.Icc (-S) S → ℝ) : ℝ :=
  firstSourceCoefficient (collarSource hS q) (fullCoreSource χ)

def finiteFirstSolution {S : ℝ} (hS : 0 ≤ S) (q : Set.Icc (-S) S → ℝ) (g : ℝ) : ℝ → ℝ :=
  gaugedFirstPotential (finiteFirstCorrected χ hS q) g

theorem continuous_finiteFirstCorrected {S : ℝ} (hS : 0 ≤ S)
    {q : Set.Icc (-S) S → ℝ} (hq : Continuous q) : Continuous (finiteFirstCorrected χ hS q) :=
  (continuous_collarSource hS hq).add ((continuous_fullCoreSource χ).const_mul _)

theorem integrable_firstField_finiteFirstCorrected {S : ℝ} (hS : 0 ≤ S)
    {q : Set.Icc (-S) S → ℝ} (hq : Continuous q) :
    MeasureTheory.Integrable (fun t => firstField t * finiteFirstCorrected χ hS q t) :=
  integrable_correctedFirstSource (integrable_firstField_collarSource hS hq)
    (integrable_firstField_fullCoreSource χ)

theorem firstPairing_finiteFirstCorrected {S : ℝ} (hS : 0 ≤ S)
    {q : Set.Icc (-S) S → ℝ} (hq : Continuous q) : firstPairing (finiteFirstCorrected χ hS q) = 0 :=
  firstPairing_corrected_collar_full χ hS hq

theorem abs_finiteFirstCoefficient_le {S Q : ℝ} (hS : 0 ≤ S) (hQ : 0 ≤ Q)
    {q : Set.Icc (-S) S → ℝ} (hq : Continuous q) (hbound : ∀ t, |q t| ≤ Q) :
    |finiteFirstCoefficient χ hS q| ≤ 4 * Real.pi * Q :=
  abs_fullSourceCoefficient_le χ hQ (abs_collarSource_le hS hbound)
    (integrable_firstField_collarSource hS hq)

theorem abs_finiteFirstCorrected_le {P S Q : ℝ} (_hP : 0 ≤ P)
    (hp : ∀ t, |fullCoreSource χ t| ≤ P) (hS : 0 ≤ S) (hQ : 0 ≤ Q)
    {q : Set.Icc (-S) S → ℝ} (hq : Continuous q) (hbound : ∀ t, |q t| ≤ Q) (t : ℝ) :
    |finiteFirstCorrected χ hS q t| ≤ (1 + 4 * Real.pi * P) * Q := by
  have ht := abs_add_le (collarSource hS q t)
    (finiteFirstCoefficient χ hS q * fullCoreSource χ t)
  rw [abs_mul] at ht
  have hm := mul_le_mul (abs_finiteFirstCoefficient_le χ hS hQ hq hbound) (hp t)
    (abs_nonneg _) (by positivity)
  change |collarSource hS q t + finiteFirstCoefficient χ hS q * fullCoreSource χ t| ≤ _
  nlinarith [abs_collarSource_le hS hbound t]

theorem finiteFirstSolution_equation {S : ℝ} (hS : 0 ≤ S)
    {q : Set.Icc (-S) S → ℝ} (hq : Continuous q) (g : ℝ) (t : Set.Icc (-S) S) :
    firstJacobi (finiteFirstSolution χ hS q g) t -
      finiteFirstCoefficient χ hS q * fullCoreSource χ t = q t := by
  rw [finiteFirstSolution, firstJacobi_gaugedFirstPotential
    (continuous_finiteFirstCorrected χ hS hq)]
  change correctedFirstSource (collarSource hS q) (fullCoreSource χ) t -
    firstSourceCoefficient (collarSource hS q) (fullCoreSource χ) * fullCoreSource χ t = q t
  rw [correctedFirstSource_sub, collarSource_on_neck]

@[simp] theorem finiteFirstSolution_waist {S : ℝ} (hS : 0 ≤ S)
    (q : Set.Icc (-S) S → ℝ) (g : ℝ) : finiteFirstSolution χ hS q g 0 = g :=
  gaugedFirstPotential_waist _ _

theorem contDiff_two_finiteFirstSolution {S : ℝ} (hS : 0 ≤ S)
    {q : Set.Icc (-S) S → ℝ} (hq : Continuous q) (g : ℝ) :
    ContDiff ℝ 2 (finiteFirstSolution χ hS q g) :=
  contDiff_two_gaugedFirstPotential (continuous_finiteFirstCorrected χ hS hq) g

theorem finiteFirstSolution_c2_bound {P S Q : ℝ} (hP : 0 ≤ P)
    (hp : ∀ t, |fullCoreSource χ t| ≤ P) (hS : 0 ≤ S) (hQ : 0 ≤ Q)
    {q : Set.Icc (-S) S → ℝ} (hq : Continuous q) (hbound : ∀ t, |q t| ≤ Q)
    (g : ℝ) (t : Set.Icc (-S) S) :
    |finiteFirstSolution χ hS q g t| + |deriv (finiteFirstSolution χ hS q g) t| +
      |deriv (deriv (finiteFirstSolution χ hS q g)) t| ≤
        6 * (1 + S) * ((1 + 4 * Real.pi * P) * Q + |g|) :=
  gaugedFirstPotential_c2_bound (by positivity) hS (continuous_finiteFirstCorrected χ hS hq)
    (abs_finiteFirstCorrected_le χ hP hp hS hQ hq hbound)
    (integrable_firstField_finiteFirstCorrected χ hS hq)
    (firstPairing_finiteFirstCorrected χ hS hq) g t.property


end Steklov.Realization.Analytic.Neck
