module

public import Mathlib.NumberTheory.Harmonic.Bounds
public import SteklovLean.Realization.Finite.BridgeRegularCoordinates

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Realization.Finite.ForceBallField
end SteklovLean.Realization.Finite.ForceBallField

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)
open ForceBallField
set_option backward.isDefEq.respectTransparency false

/-- The exact moving chart evaluated at native pole coordinates is the
original regular field, for any real lift of the pole angle. -/
theorem full_chart_eq_native_coordinates {I J : Type*} [Fintype I] [Fintype J]
    (d : ℝ) (A : FiniteDoublingData (realizationCriticalParameter d) I J) (i : I)
    (α : ℝ) (hα : (A.fullPole i).1.2 = (α : AddCircle (2*Real.pi)))
    (q : HalfCylinder (Real.artanh (realizationCriticalParameter d))) :
    let p := (A.fullPole i).1
    let h := cylinderPoleCoordinates p q
    finiteDoublingFullRegularPartChartLift d A i
      (((p.1 : ℝ)-realizationCriticalHeight d)+h.1,α+h.2) =
        finiteDoublingFullRegularPart d A i q := by
  intro p h
  let x : ℝ × ℝ := (((p.1 : ℝ)-realizationCriticalHeight d),α)
  have hx : ((A.fullPole i).1.1 : ℝ) = realizationCriticalHeight d+x.1 := by dsimp [x,p]; ring
  have ha : (A.fullPole i).1.2 = (x.2 : AddCircle (2*Real.pi)) := hα
  have hc := full_chart_lift_eq A i x ha hx h
  have hangle : ((h.2 : ℝ) : Real.Angle) = (q.2 : Real.Angle)-(p.2 : Real.Angle) := Real.Angle.coe_toReal _
  have hrep : finiteDoublingFullRegularLift d A i (p.1+h.1) h.2 =
      finiteDoublingFullRegularPart d A i q := by
    unfold finiteDoublingFullRegularLift
    have hfloor : Real.artanh (realizationCriticalParameter d) ≤ p.1+h.1 := by
      have he : (p.1 : ℝ)+h.1 = (q.1 : ℝ) := by dsimp [h,cylinderPoleCoordinates]; ring
      rw [he]; exact q.1.2
    rw [dite_eq_left hfloor]
    congr 1
    apply Prod.ext
    · apply Subtype.ext
      simp [h,cylinderPoleCoordinates]
    · change p.2 + (h.2 : AddCircle (2*Real.pi)) = q.2
      change (h.2 : AddCircle (2*Real.pi)) = q.2-p.2 at hangle
      rw [hangle]; abel
  have he : x+h = (((p.1 : ℝ)-realizationCriticalHeight d)+h.1,α+h.2) := by ext <;> simp [x]
  rw [he] at hc
  exact hc.trans hrep


end SteklovLean.Realization.Finite.BridgeScale


