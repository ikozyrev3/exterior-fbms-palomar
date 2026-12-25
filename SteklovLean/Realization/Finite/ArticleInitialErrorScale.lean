module

public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-! Exact scale bookkeeping for the matching annuli and force profiles in
the proof of `prop:initialerror` (source lines 932 and 1370--1377). -/

noncomputable section
namespace SteklovLean.Realization.Finite

/-- The article's bridge matching scale. -/
def articleInitialErrorRho (τ : ℝ) : ℝ := Real.sqrt τ

/-- The article's outer matching radius `R = 5ρ/2`. -/
def articleInitialErrorMatchingRadius (τ : ℝ) : ℝ :=
  (5 / 2 : ℝ) * articleInitialErrorRho τ

theorem articleInitialErrorRho_sq {τ : ℝ} (hτ : 0 ≤ τ) :
    articleInitialErrorRho τ ^ 2 = τ := by
  simp [articleInitialErrorRho, Real.sq_sqrt hτ]


end SteklovLean.Realization.Finite


