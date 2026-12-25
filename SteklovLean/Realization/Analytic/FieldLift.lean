module

public import Mathlib
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.MetricSpace.Snowflaking
public import Mathlib.Topology.Order.Filter
public import Mathlib.Topology.Order.IsLocallyClosed
public import SteklovLean.Realization.Finite.SheetNhds
public import SteklovLean.Realization.Finite.StackingMarkedPole

@[expose] public section

/-! **lem:continuity: the doubling field is smooth jointly in the finite data and the point.** The data are lifted to a normed space: heights and angles of the full poles,
angles of the boundary poles, the weights and the background. -/
noncomputable section
open scoped Topology ContDiff NNReal Manifold
open Set Filter Metric Function Manifold
namespace Steklov.Realization.Analytic
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale
open SteklovLean.FraserSargentProperEmbedding (HalfCylinder)
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Lifted finite data: full poles (height, angle), boundary angles, full weights, boundary weights, background. -/
abbrev LiftedData (U V : Type) : Type := (U → ℝ × ℝ) × (V → ℝ) × (U → ℝ) × (V → ℝ) × ℝ

variable {U V : Type} [Fintype U] [Fintype V]

/-- The data `A` are those with the lift `P`. -/
structure IsLift {c : ℝ} (A : FiniteDoublingData c U V) (P : LiftedData U V) : Prop where
  height (i) : ((A.fullPole i).val.1 : ℝ) = (P.1 i).1
  angle (i) : (A.fullPole i).val.2 = ((P.1 i).2 : AddCircle (2 * Real.pi))
  boundary (j) : A.boundaryAngle j = (P.2.1 j : AddCircle (2 * Real.pi))
  fullWeight : A.fullWeight = P.2.2.1
  boundaryWeight : A.boundaryWeight = P.2.2.2.1
  background : A.background = P.2.2.2.2

/-- The normalized doubling field as a function of the lifted data and the lifted point. -/
def liftedField (c d : ℝ) (y : LiftedData U V × ℝ × ℝ) : ℝ :=
  y.1.2.2.2.2 / d * upsilon c y.2.1 + ∑ j, y.1.2.2.2.1 j * boundaryCylinderPolePullback c 0 y.2.1 (y.2.2 - y.1.2.1 j) +
    ∑ i, y.1.2.2.1 i * interiorCylinderTwoAnglePullback c 0 y.2.1 (y.1.1 i).1 y.2.2 (y.1.1 i).2

/-- The lifted point `(t, ψ)` does not lie over the pole `p`. -/
def OffPole (z p : ℝ × ℝ) : Prop := Complex.exp ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) ≠ Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)

theorem boundaryPullback_contDiffAt {c : ℝ} (hc : 1 / 2 ≤ c) (hc1 : c < 1) {z : ℝ × ℝ} (hz : Real.artanh c + 1 < z.1) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => boundaryCylinderPolePullback c 0 z.1 z.2) z := by
  have near : Ioi (Real.artanh c + 1) ×ˢ (univ : Set ℝ) ∈ 𝓝 z := (isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hz, mem_univ _⟩
  have m : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => boundaryPoleJetSeries 0 0 c z.1 z.2 + radialW z.1 / (2 * criticality c)) z :=
    ((boundaryPoleJetSeries_joint_contDiffOn 0 0 hc hc1).contDiffAt near).add ((radialW_contDiff.comp contDiff_fst).div_const _).contDiffAt
  refine m.congr_of_eventuallyEq ?_
  filter_upwards [near] with w hw
  linarith [boundaryCylinderPolePullback_centered_eq_jetSeries hc hc1 (le_of_lt hw.1) 0 w.2]

/-- **Joint smoothness of the field** off the poles, away from the boundary circle. -/
theorem liftedField_contDiffAt {c : ℝ} (d : ℝ) (hc : 1 / 2 ≤ c) (hc1 : c < 1) (hcrit : criticality c ≠ 0) (y : LiftedData U V × ℝ × ℝ)
    (ht : Real.artanh c + 1 < y.2.1) (hs : ∀ i, Real.artanh c + 1 < (y.1.1 i).1) (off : ∀ i, OffPole y.2 (y.1.1 i)) :
    ContDiffAt ℝ ∞ (liftedField (U := U) (V := V) c d) y := by
  have h1 : ContDiffAt ℝ ∞ (fun y : LiftedData U V × ℝ × ℝ => y.1.2.2.2.2 / d * upsilon c y.2.1) y := by
    have := (upsilon_contDiff c).comp (g := upsilon c) (f := fun y : LiftedData U V × ℝ × ℝ => y.2.1) (by fun_prop)
    exact ((by fun_prop : ContDiff ℝ ∞ fun y : LiftedData U V × ℝ × ℝ => y.1.2.2.2.2 / d).mul this).contDiffAt
  have h2 (j : V) : ContDiffAt ℝ ∞ (fun y : LiftedData U V × ℝ × ℝ => y.1.2.2.2.1 j * boundaryCylinderPolePullback c 0 y.2.1 (y.2.2 - y.1.2.1 j)) y := by
    have e : ContDiff ℝ ∞ fun y : LiftedData U V × ℝ × ℝ => (y.2.1, y.2.2 - y.1.2.1 j) := by fun_prop
    exact (by fun_prop : ContDiff ℝ ∞ fun y : LiftedData U V × ℝ × ℝ => y.1.2.2.2.1 j).contDiffAt.mul
      (ContDiffAt.comp y (f := fun y : LiftedData U V × ℝ × ℝ => (y.2.1, y.2.2 - y.1.2.1 j)) (boundaryPullback_contDiffAt hc hc1 ht) e.contDiffAt)
  have h3 (i : U) : ContDiffAt ℝ ∞ (fun y : LiftedData U V × ℝ × ℝ => y.1.2.2.1 i * interiorCylinderTwoAnglePullback c 0 y.2.1 (y.1.1 i).1 y.2.2 (y.1.1 i).2) y := by
    have e : ContDiff ℝ ∞ fun y : LiftedData U V × ℝ × ℝ => ((y.2.1, (y.1.1 i).1), (y.2.2, (y.1.1 i).2)) := by fun_prop
    have g := interiorCylinderTwoAnglePullback_joint_contDiffAt (T := 0) (by linarith) hc1 hcrit 0 ((y.2.1, (y.1.1 i).1), (y.2.2, (y.1.1 i).2))
      (by rw [zero_add]; exact ht) (by rw [zero_add]; exact hs i) (off i)
    simp only [zero_add] at g
    exact (by fun_prop : ContDiff ℝ ∞ fun y : LiftedData U V × ℝ × ℝ => y.1.2.2.1 i).contDiffAt.mul
      (ContDiffAt.comp y (f := fun y : LiftedData U V × ℝ × ℝ => ((y.2.1, (y.1.1 i).1), (y.2.2, (y.1.1 i).2))) g e.contDiffAt)
  exact (h1.add (ContDiffAt.sum fun j _ => h2 j)).add (ContDiffAt.sum fun i _ => h3 i)

/-- **The field of `A` is the lifted field** at every lifted point off the poles. -/
theorem field_eq_liftedField {c d : ℝ} {A : FiniteDoublingData c U V} {P : LiftedData U V} (h : IsLift A P) {z : ℝ × ℝ} (ht : Real.artanh c ≤ z.1) (off : ∀ i, OffPole z (P.1 i)) :
    normalizedFiniteDoublingField d A (StackOuter.cylinderPoint (Real.artanh c) z) = liftedField c d (P, z) := by
  rw [StackOuter.cylinderPoint_eq ht]
  unfold normalizedFiniteDoublingField liftedField
  rw [h.fullWeight, h.boundaryWeight, h.background]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [h.boundary, ← boundaryCylinderPolePullback_rotate c (P.2.1 j : AddCircle (2 * Real.pi))]
    unfold boundaryCylinderPolePullback
    rw [dite_eq_left ht]
    congr 1
    refine Prod.ext rfl ?_
    change (z.2 : AddCircle (2 * Real.pi)) = (P.2.1 j : AddCircle (2 * Real.pi)) + ((z.2 - P.2.1 j : ℝ) : AddCircle (2 * Real.pi))
    rw [← AddCircle.coe_add, add_sub_cancel]
  · refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    have hs : Real.artanh c < (P.1 i).1 := by rw [← h.height]; exact (A.fullPole i).2
    have ep : A.fullPole i = twoPointNativePole c (0 + ((P.1 i).2 : AddCircle (2 * Real.pi))) (P.1 i).1 hs := by
      refine Subtype.ext (Prod.ext (Subtype.ext (h.height i)) ?_)
      change (A.fullPole i).val.2 = 0 + ((P.1 i).2 : AddCircle (2 * Real.pi))
      rw [zero_add, h.angle]
    have eq : ((⟨z.1, ht⟩, (z.2 : AddCircle (2 * Real.pi))) : HalfCylinder (Real.artanh c)) = twoPointNativeEvaluation c (0 + ((P.1 i).2 : AddCircle (2 * Real.pi))) z.1 ht (z.2 - (P.1 i).2) := by
      refine Prod.ext rfl ?_
      change (z.2 : AddCircle (2 * Real.pi)) = 0 + ((P.1 i).2 : AddCircle (2 * Real.pi)) + ((z.2 - (P.1 i).2 : ℝ) : AddCircle (2 * Real.pi))
      rw [zero_add, ← AddCircle.coe_add, add_sub_cancel]
    have hne : Complex.exp ((z.1 : ℂ) + ((z.2 - (P.1 i).2 : ℝ) : ℂ) * Complex.I) ≠ Complex.exp ((P.1 i).1 : ℂ) := by
      intro e
      refine off i ?_
      have := congrArg (· * Complex.exp (((P.1 i).2 : ℂ) * Complex.I)) e
      simp only [← Complex.exp_add] at this
      convert this using 2
      push_cast
      ring
    rw [ep, eq]
    unfold interiorCylinderTwoAnglePullback
    rw [interiorCylinderTwoPointPullback_eq_native _ ht hs hne, interiorCylinderPoleFieldExtension, dite_eq_right (twoPointNativeEvaluation_ne _ ht hs hne)]


end Steklov.Realization.Analytic
