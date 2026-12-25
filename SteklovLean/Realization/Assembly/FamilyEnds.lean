module

public import SteklovLean.Realization.Assembly.HeightOnEnds

@[expose] public section

/-! **The ends of the three families.** Far out the chart of a sheet is the parametrization of the end of `M` used in thm:existence, so `IsHeightOf.onEnd` applies to it. -/
noncomputable section
open scoped NNReal ContDiff Topology
open Set Filter Metric Function
namespace SteklovLean.Realization.Assembly
open Steklov.Realization.Nonlinear
open Steklov.Realization.Analytic Steklov.Realization.Analytic.Holder Steklov.Realization.Analytic.Neck Steklov.Realization.Analytic.Collar Steklov.Realization.Analytic.Jets Steklov.Realization.Analytic.Interface
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.FreeBoundary
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.StackOuter hiding planeC
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option autoImplicit false
local instance localInstance_d383fd1c_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩


/-- The ends of a doubling. -/
theorem doubling_end {γ b : ℕ} [NeZero γ] [NeZero b] {r d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1 / 2) (X : DoublingData γ b r d) (F : IndependentDoublingForces γ b) (χ ψ : ℝ → ℝ) (ZF : Bool → Fin γ → ℂ → ExteriorAmbient) (ZH : Bool → Fin b → ℂ → ExteriorAmbient) (κ G) (s : Bool) :
    ∃ S₁ : ℝ, ∀ q : ℝ × ℝ, S₁ ≤ q.1 → (matchedCharts hd hd1 X.hu X.hu1 F X.z X.h X.a χ ψ X.B X.gap X.V X.v ZF ZH κ G).X s q =
      outerSheet (realizationCriticalParameter d) (doublingSheets (referenceWaist γ b d) d X.A (sideSheet (endSign s))) (StackOuter.cylinderPoint (Real.artanh (realizationCriticalParameter d)) q) :=
  gluedChart_end (ρ := 5 / 2 * Real.sqrt (referenceWaist γ b d)) (t := sheetTau (β := b) (matchedHeights X.A)) (θ := mixAngle (matchedFullAngles X.A) (matchedHalfAngles X.A)) (O := doublingOuter d (referenceWaist γ b d) X.A (sideSheet (endSign s))) (Z := Sum.elim (ZF s) (ZH s))
    fun j => annulusRadius_pos X.hu X.hu1 (sheetTau (β := b) (matchedHeights X.A) j)


/-- The ends of a stacking. -/
theorem stacking_end {gamma B m : ℕ} {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (v : (i : ℕ) → Fin (stackingPhaseCountExcess gamma B i + 1) → Real.Angle) (y : StackingNormalizedHeightInput (stackingPhaseCountExcess gamma B) m) (q τ : ℝ) (χ ψ : ℝ → ℝ)
    (V : (i : ℕ) → Fin (stackingHeightSourceCount (stackingPhaseCountExcess gamma B) i) → ℝ → ℝ → ℝ) (gap : (i : ℕ) → Fin (stackingHeightSourceCount (stackingPhaseCountExcess gamma B) i) → ℂ → ℝ) (O : (i : ℕ) → Fin (stackingHeightSourceCount (stackingPhaseCountExcess gamma B) i) → ℝ → ℝ × ℝ → ℝ)
    (Z : StackBridge (stackingPhaseCountExcess gamma B) m × Bool → ℂ → ExteriorAmbient) (κ G) (i : Fin (m + 2)) :
    let n := stackingPhaseCountExcess gamma B
    let h := stackingPhysicalRadialGrowth (m + 2) (fun r => q ^ (r - 1)) (stackingPhysicalHeightOffset n m v y) |Real.log τ|
    ∃ S₁ : ℝ, ∀ x : ℝ × ℝ, S₁ ≤ x.1 → (stackingCharts hα hα1 hδ hδ1 v y q τ χ ψ V gap O Z κ G).X i x =
      outerSheet (4 / 5) (stackingSheetField (m + 2) (stackingHeightSourceCount n) (stackingPhysicalAngle n m v y) (stackingPhysicalWaist n m v q τ y) h (i.val + 1)) (StackOuter.cylinderPoint (Real.artanh (4 / 5)) x) := by
  intro n h
  let a := stackingPhysicalAngle n m v y
  let u := stackingSheetField (m + 2) (stackingHeightSourceCount n) a (stackingPhysicalWaist n m v q τ y) h
  let Zi : stackMarks (m + 2) (stackingHeightSourceCount n) (i.val + 1) → ℂ → ExteriorAmbient := fun k => Z (holeEnd n m i ((holeMark n m i).symm k))
  exact gluedChart_end (ρ := 5 / 2 * Real.sqrt τ) (t := fun _ => Real.artanh (4 / 5)) (θ := markAngle (ell := m + 2) (k := i.val + 1) a) (l := fun _ => 4 / 5) (O := fun x => outerSheet (4 / 5) (u (i.val + 1)) (StackOuter.cylinderPoint (Real.artanh (4 / 5)) x)) (Z := Zi) fun _ => by norm_num


end SteklovLean.Realization.Assembly
