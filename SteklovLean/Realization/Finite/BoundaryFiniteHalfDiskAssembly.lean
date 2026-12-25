module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Topology.MetricSpace.HolderNorm
public import SteklovLean.Realization.Finite.ArticleActualAnnulusChart
public import SteklovLean.Realization.Finite.ArticleDoublingVerticalBridge
public import SteklovLean.Realization.Finite.NativeVerticalField

@[expose] public section

noncomputable section
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Asymptotics
open scoped Topology
namespace SteklovLean.Realization.Finite

/-- The original finite field decomposes exactly into the marked boundary
source and the genuine finite field of all the other sources. -/
theorem articleNativeFiniteField_split_boundary {c : ℝ} {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq J]
    (p : I → InteriorCylinderPole c) (v : J → AddCircle (2*Real.pi))
    (w : I → ℝ) (z : J → ℝ) (b : ℝ) (j : J)
    (q : FraserSargentProperEmbedding.HalfCylinder (Real.artanh c)) :
    articleNativeFiniteField p v w z b q =
      z j*boundaryCylinderPoleFieldExtension c (v j) q +
      articleNativeFiniteField p (fun k : {k : J // k ≠ j} => v k.1) w
        (fun k : {k : J // k ≠ j} => z k.1) b q := by
  unfold articleNativeFiniteField
  rw [Fintype.sum_eq_add_sum_subtype_ne (fun k => z k*boundaryCylinderPoleFieldExtension c (v k) q) j]
  ring


/-- The constant assembled above is precisely the source's complete finite
regular boundary value, including its selected self-field. -/
theorem finiteDoublingBoundaryRegularPart_diagonal_omitted_field {c d : ℝ} {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq J]
    (A : FiniteDoublingData c I J) (j : J) :
    finiteDoublingBoundaryRegularPart d A j (boundaryCylinderPoint c (A.boundaryAngle j)) =
      A.boundaryWeight j*boundaryCylinderPoleRegularPart c (A.boundaryAngle j)
        (boundaryCylinderPoint c (A.boundaryAngle j)) +
      articleNativeFiniteField A.fullPole (fun k : {k : J // k ≠ j} => A.boundaryAngle k.1)
        A.fullWeight (fun k : {k : J // k ≠ j} => A.boundaryWeight k.1) (A.background/d)
        (boundaryCylinderPoint c (A.boundaryAngle j)) := by
  unfold finiteDoublingBoundaryRegularPart
  rw [normalizedFiniteDoublingField_eq_nativeField,
    articleNativeFiniteField_split_boundary A.fullPole A.boundaryAngle A.fullWeight A.boundaryWeight (A.background/d) j]
  ring


/-- The actual opposite-graph half gap in the marked vertical chart,
pulled back to native boundary-centred coordinates. -/
def finiteDoublingVerticalHalfGapPullback {c : ℝ} {I J : Type*}
    [Fintype I] [Fintype J] (θ τ d : ℝ) (A : FiniteDoublingData c I J)
    (u : ℝ × ℝ) : ℝ := by
  classical
  exact if h : Real.artanh c ≤ Real.artanh c+u.1 then
    let q : FraserSargentProperEmbedding.HalfCylinder (Real.artanh c) :=
      (⟨Real.artanh c+u.1,h⟩,((θ+u.2:ℝ) : AddCircle (2*Real.pi)))
    sphereChartDenom (articleActualAnnulusChart c θ 0 (Real.artanh c+u.1) (θ+u.2)) *
      ((finiteDoublingBridgeUpperGraph τ d A q-finiteDoublingBridgeLowerGraph τ d A q)/2)
  else 0

end SteklovLean.Realization.Finite


