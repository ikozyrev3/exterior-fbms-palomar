module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import SteklovLean.Realization.Analytic.HolePhysicalAnnulusGeometry

@[expose] public section

/-! Restrict actual residuals to the true end and glue adjacent physical annuli. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory
local instance localInstance_ed3540f7_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def holeAnnularEndInclusion (S : Set ℂ) {s : ℝ} (hs : 0<s) :
    C({z : ℂ // z∈S ∧ s≤‖z‖ ∧ ‖z‖≤2*s}, HolePhysicalAnnulus s) where
  toFun z := ⟨z.val, by
    change z.val∈Set.range (holePolarMap s)
    rw [holePhysicalAnnulus_eq hs]
    exact z.property.2⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

theorem holeAnnularEndInclusion_lipschitz (S : Set ℂ) {s : ℝ} (hs : 0<s) :
    LipschitzWith 1 (holeAnnularEndInclusion S hs) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist x.val y.val ≤ (1 : ℝ≥0) * dist x.val y.val
  simp

def holeAnnularEndSource (S : Set ℂ) {s : ℝ} (hs : 0<s) {α : ℝ≥0}
    (u : Source (HolePhysicalAnnulus s) α) :
    Source {z : ℂ // z∈S ∧ s≤‖z‖ ∧ ‖z‖≤2*s} α :=
  nonexpandingSourcePullback (holeAnnularEndInclusion S hs)
    (holeAnnularEndInclusion_lipschitz S hs) u


theorem norm_holeAnnularEndSource_le (S : Set ℂ) {s : ℝ} (hs : 0<s) {α : ℝ≥0}
    (u : Source (HolePhysicalAnnulus s) α) : ‖holeAnnularEndSource S hs u‖≤‖u‖ :=
  norm_nonexpandingSourcePullback_le _ _ _


end Steklov.Realization.Analytic
