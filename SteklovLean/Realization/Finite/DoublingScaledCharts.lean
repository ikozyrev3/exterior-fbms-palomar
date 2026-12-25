module

public import Batteries.Tactic.OpenPrivate
public import SteklovLean.Realization.Finite.DoublingChart
public import SteklovLean.Realization.Finite.ScaledSurfaceChart

@[expose] public section

/-!
# Charts of bounded geometry at all points of a doubling

`scaledCharts M R C`: at every point `X` of `M` there is a chart of `M` with the constant `C` at the scale `R X`. A point of a
doubling is on an end, on a sheet outside the seams, or on a bridge (`doubling_cases`): the points of the sheets on the
seams belong to the bridges.
-/

noncomputable section
open Set Filter Metric Topology Function
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.StackOuter
open BridgeScale BridgeCurvature InitialError FreeBoundary
open FraserSargentProperEmbedding (HalfCylinder)
variable {U V : Type} [Fintype U] [Fintype V]

/-- At every point of `M` there is a chart with the constant `C` at the scale `R`. -/
def scaledCharts (M : Set ExteriorAmbient) (R : ExteriorAmbient → ℝ) (C : ℝ) : Prop :=
  ∀ X ∈ M, ∃ Φ D y, surfaceChart M Φ D y ∧ Φ y = X ∧ chartScale Φ y (R X) C

/-- **The points of a doubling.** -/
theorem doubling_cases {d τ : ℝ} {A : FiniteDoublingData (realizationCriticalParameter d) U V}
    {P : U ⊕ V → Set ExteriorAmbient} (H : doublingSetting A τ d P)
    (hc : 0 < realizationCriticalParameter d) (hc1 : realizationCriticalParameter d < 1)
    (hn : 1/4 ≤ neckScale (realizationCriticalParameter d)) (hρ : 0 < Real.sqrt τ) (hρ1 : Real.sqrt τ ≤ 1/10000000)
    (seam : ∀ e, seamCharted A τ d P e) {p : ExteriorAmbient → Prop}
    (ends : ∀ i, ∀ q ∈ verticalSheets A τ d i, realizationCriticalHeight d+2 ≤ (q.1 : ℝ) →
      p (outerSheet (realizationCriticalParameter d) (doublingSheets τ d A i) q))
    (sheet : ∀ i, ∀ q ∈ verticalSheets A τ d i, (q.1 : ℝ) ≤ realizationCriticalHeight d+2 →
      (∀ e, centreDistance (seamPole A e) q ≤ 40*Real.sqrt τ →
        4*Real.sqrt τ < centreRadius A e (outerSheet (realizationCriticalParameter d) (doublingSheets τ d A i) q)) →
      p (outerSheet (realizationCriticalParameter d) (doublingSheets τ d A i) q))
    (patch : ∀ e, ∀ X ∈ P e, p X) : ∀ X ∈ doublingSurface A τ d P, p X := by
  intro X hX
  rcases hX with hX | hX
  swap
  · obtain ⟨e,he⟩ := mem_iUnion.mp hX
    exact patch e X he
  obtain ⟨i,q,hq,rfl⟩ := mem_iUnion.mp hX
  rcases le_total (realizationCriticalHeight d+2) (q.1 : ℝ) with top | top
  · exact ends i q hq top
  let X := outerSheet (realizationCriticalParameter d) (doublingSheets τ d A i) q
  by_cases far : ∀ e, centreDistance (seamPole A e) q ≤ 40*Real.sqrt τ → 4*Real.sqrt τ < centreRadius A e X
  · exact sheet i q hq top far
  push Not at far
  obtain ⟨e,h₁,h₂⟩ := far
  have h₃ : centreDistance (seamPole A e) q < 16*Real.sqrt τ := by
    by_contra! h
    have : 5*Real.sqrt τ ≤ centreRadius A e X := H.radius_lower hc hc1 hn hρ hρ1 i hq.1 (by linarith) e h h₁
    linarith
  obtain ⟨dom,κ,g,F,T,_⟩ := seam e i
  obtain ⟨m,eq⟩ := T.unique q hq h₃ (by rw [T.radius]; change centreRadius A e X ≤ _; linarith)
  have r : flatRadius (κ X) = 4*Real.sqrt τ := le_antisymm (by rw [T.radius]; exact h₂) m.2.1
  have mem := T.inner_mem (κ X) ⟨m.1,by rw [r]; linarith,r.le⟩
  rw [T.rim _ m.1 r] at mem
  refine patch e _ ?_
  have : outerSheet (realizationCriticalParameter d) (doublingSheets τ d A i) q =
      outerSheet (realizationCriticalParameter d) (doublingSheets τ d A i) (g (κ X)) :=
    congrArg (outerSheet (realizationCriticalParameter d) (doublingSheets τ d A i)) eq
  rw [this]
  exact mem

end SteklovLean.Realization.Finite.StackOuter
