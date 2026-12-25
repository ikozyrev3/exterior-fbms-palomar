module

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import SteklovLean.Realization.Finite.ArticleBridgeDefinitions

@[expose] public section

noncomputable section
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Finite

/-- The first-angular-mode correction `a r 𝔞(φ)` in the half-centre tail. -/
def articleBridgeHalfTailCorrection (a r φ : ℝ) : ℝ :=
  a * r * articleBridgeHalfA φ


end SteklovLean.Realization.Finite


