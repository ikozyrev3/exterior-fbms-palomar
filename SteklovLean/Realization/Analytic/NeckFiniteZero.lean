module

public import SteklovLean.Realization.Analytic.NeckZeroSolution

@[expose] public section

/-!
# A zero-mode solution from a source on the closed finite neck

A source is a function on the subtype [-S,S], with its subspace topology.
Clamping the argument gives a continuous extension and preserves every uniform
source bound. The resulting ambient C² solution solves the specified source
up to both endpoints. This supplies only the zero angular mode of lem:neckpart.
-/

noncomputable section
namespace Steklov.Realization.Analytic.Neck

/-- Constant continuation past both ends of the scalar neck. -/
def extendNeckSource {S : ℝ} (hS : 0 ≤ S) (q : Set.Icc (-S) S → ℝ) : ℝ → ℝ :=
  q ∘ Set.projIcc (-S) S (by linarith)

theorem continuous_extendNeckSource {S : ℝ} (hS : 0 ≤ S)
    {q : Set.Icc (-S) S → ℝ} (hq : Continuous q) :
    Continuous (extendNeckSource hS q) :=
  hq.comp continuous_projIcc

@[simp] theorem extendNeckSource_on_neck {S : ℝ} (hS : 0 ≤ S)
    (q : Set.Icc (-S) S → ℝ) (σ : Set.Icc (-S) S) :
    extendNeckSource hS q σ = q σ := by
  unfold extendNeckSource
  simp only [Function.comp_apply, Set.projIcc_of_mem (show -S ≤ S by linarith) σ.property]

theorem abs_extendNeckSource_le {S Q : ℝ} (hS : 0 ≤ S)
    {q : Set.Icc (-S) S → ℝ} (hq : ∀ t, |q t| ≤ Q) (σ : ℝ) :
    |extendNeckSource hS q σ| ≤ Q := hq _

/-- The constructed solution, defined on ℝ so ordinary derivatives are meaningful
at the boundary as well as in the interior. -/
def finiteZeroSolution {S : ℝ} (hS : 0 ≤ S) (q : Set.Icc (-S) S → ℝ) : ℝ → ℝ :=
  zeroPotential (extendNeckSource hS q)

theorem finiteZeroSolution_equation {S : ℝ} (hS : 0 ≤ S)
    {q : Set.Icc (-S) S → ℝ} (hq : Continuous q) (σ : Set.Icc (-S) S) :
    zeroJacobi (finiteZeroSolution hS q) σ = q σ := by
  rw [finiteZeroSolution, zeroJacobi_zeroPotential (continuous_extendNeckSource hS hq),
    extendNeckSource_on_neck]

theorem contDiff_two_finiteZeroSolution {S : ℝ} (hS : 0 ≤ S)
    {q : Set.Icc (-S) S → ℝ} (hq : Continuous q) :
    ContDiff ℝ 2 (finiteZeroSolution hS q) :=
  contDiff_two_zeroPotential (continuous_extendNeckSource hS hq)

@[simp] theorem finiteZeroSolution_waist {S : ℝ} (hS : 0 ≤ S)
    (q : Set.Icc (-S) S → ℝ) : finiteZeroSolution hS q 0 = 0 := by
  exact zeroPotential_waist _

theorem finiteZeroSolution_deriv_waist {S : ℝ} (hS : 0 ≤ S)
    {q : Set.Icc (-S) S → ℝ} (hq : Continuous q) :
    deriv (finiteZeroSolution hS q) 0 = 0 := by
  exact (hasDerivAt_zeroPotential (continuous_extendNeckSource hS hq) 0).deriv.trans
    (zeroPotentialDerivative_waist _)

theorem abs_finiteZeroSolution_le {S Q : ℝ} (hS : 0 ≤ S) (hQ : 0 ≤ Q)
    {q : Set.Icc (-S) S → ℝ} (hq : ∀ t, |q t| ≤ Q) (σ : Set.Icc (-S) S) :
    |finiteZeroSolution hS q σ| ≤ (2 * S + 2) * Q * S := by
  apply abs_zeroPotential_le hS hQ σ.property
  intro t _
  exact abs_extendNeckSource_le hS hq t


end Steklov.Realization.Analytic.Neck
