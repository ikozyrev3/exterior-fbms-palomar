module

public import SteklovLean.Realization.Analytic.GluedChart
public import SteklovLean.Realization.Nonlinear.CollarRegular

@[expose] public section

/-! **The properties of the collar charts of one sheet** that the free boundary condition uses: comparison with the critical catenoid, and at the half centres orthogonality to the sphere and two derivatives up to the edge. -/
noncomputable section
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Collar
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph
set_option autoImplicit false

/-- The charts `Z j` of the collars of the sheet `O` with centres `(t j, θ j)`. -/
def CollarPieces {J : Type} (ε c R : ℝ) (t θ : J → ℝ) (O : ℝ × ℝ → ExteriorAmbient) (Z : J → ℂ → ExteriorAmbient) : Prop :=
  ∀ j, ChartPiece (1 / 20) ε (Real.artanh c) c (t j) (θ j) (annulusRadius c (t j)) R O (Z j) ∧ (t j = Real.artanh c ∧ EdgeOrthogonal R (Z j) ∧ EdgeSmooth R (Z j) ∨ Real.artanh c + 1 ≤ t j)
end Steklov.Realization.Nonlinear
