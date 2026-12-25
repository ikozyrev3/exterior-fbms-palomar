module

public import SteklovLean.Realization.Finite.DoublingFieldRegularization
public import SteklovLean.Realization.Finite.InteriorTraceDifferentiability

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace SteklovLean.Realization.Finite
open FraserSargentProperEmbedding (HalfCylinder)
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 400000

/-- Original P at an arbitrary native interior chart point equals its actual
source-centred pullback, with relative phase proved on the circle. -/
theorem boundaryCylinderPoleFieldExtension_eq_pullback_at_chart {c t : ℝ}
    (v base : AddCircle (2*Real.pi)) (ht : Real.artanh c ≤ t) (phi : ℝ) :
    boundaryCylinderPoleFieldExtension c v (⟨t,ht⟩,base+(phi : AddCircle (2*Real.pi))) =
      boundaryCylinderPolePullback c v t
        (Real.Angle.toReal ((base : Real.Angle)-(v : Real.Angle))+phi) := by
  rw [boundaryCylinderPolePullback,dite_eq_left ht]
  congr 1
  apply Prod.ext
  · rfl
  · rw [AddCircle.coe_add]
    have he : (Real.Angle.toReal ((base : Real.Angle)-(v : Real.Angle)) : AddCircle (2*Real.pi)) = base-v :=
      Real.Angle.coe_toReal _
    rw [he]
    abel

variable {c : ℝ} {I J : Type*} [Fintype I] [Fintype J]

/-- Exact finite local expression: own field removed, all original OTHER
fields retained, own original regular part inserted. Not a replacement model. -/
def finiteDoublingFullLocalSum (d : ℝ) (A : FiniteDoublingData c I J) (i : I) (x : ℝ × ℝ) : ℝ := by
  classical
  exact A.background/d * upsilon c x.1 +
    ∑ j, A.boundaryWeight j * boundaryCylinderPolePullback c (A.boundaryAngle j) x.1
      (Real.Angle.toReal (((A.fullPole i).1.2 : Real.Angle)-(A.boundaryAngle j : Real.Angle))+x.2) +
    ∑ i' ∈ Finset.univ.erase i, A.fullWeight i' * interiorCylinderPoleChart c (A.fullPole i') (A.fullPole i).1.2 x +
    A.fullWeight i * interiorCylinderPoleRegularChart c (A.fullPole i) x

/-- Literal native finite regular-lift identity on its ORIGINAL physical
carrier. It is proved from actual self-field cancellation and circle phases. -/
theorem finiteDoublingFullRegularLift_eq_localSum (d : ℝ) (A : FiniteDoublingData c I J) (i : I)
    {t : ℝ} (ht : Real.artanh c ≤ t) (phi : ℝ) :
    finiteDoublingFullRegularLift d A i t phi = finiteDoublingFullLocalSum d A i (t,phi) := by
  classical
  rw [finiteDoublingFullRegularLift,dite_eq_left ht,finiteDoublingFullRegularPart_expansion]
  unfold finiteDoublingFullLocalSum
  simp only [interiorCylinderPoleChart,interiorCylinderPoleRegularChart,dite_eq_left ht]
  simp_rw [boundaryCylinderPoleFieldExtension_eq_pullback_at_chart]

attribute [local irreducible] interiorCylinderPoleChart interiorCylinderPoleRegularChart
  boundaryCylinderPolePullback finiteDoublingFullRegularLift

/-- The actual distinct native full centres supply the exact off-diagonal
needed by the original I chart regularity theorem, including equal heights. -/
theorem finiteDoubling_other_full_chart_contDiffAt
    (hc : 0 < c) (hc1 : c < 1) (hd : criticality c ≠ 0)
    (A : FiniteDoublingData c I J) (hinj : Function.Injective (fun i => (A.fullPole i).1))
    {i i' : I} (hne : i' ≠ i) :
    ContDiffAt ℝ 1 (interiorCylinderPoleChart c (A.fullPole i') (A.fullPole i).1.2)
      (((A.fullPole i).1.1 : ℝ),0) := by
  have hn : (A.fullPole i).1 ≠ (A.fullPole i').1 := fun he => hne (hinj he).symm
  have hs := halfCylinder_ne_pole_separation (A.fullPole i').1 (A.fullPole i).1 hn
  apply interiorCylinderPoleChart_contDiffAt hc hc1 hd _ _ _ (A.fullPole i).2
  simpa only [AddCircle.coe_zero,add_zero,ne_eq,sub_eq_zero] using hs


end SteklovLean.Realization.Finite


