module

public import SteklovLean.Realization.Finite.DoublingFieldRegularization
public import SteklovLean.Realization.Finite.NativeFiniteFieldBoundary

@[expose] public section

/-! The actual normalized doubling field in the marked vertical chart. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite


/-- Exact change of coordinates for the actual finite doubling field. -/
theorem normalizedFiniteDoublingField_eq_nativeField {c d : ℝ} {I J : Type*}
    [Fintype I] [Fintype J] (A : FiniteDoublingData c I J)
    (q : FraserSargentProperEmbedding.HalfCylinder (Real.artanh c)) :
    normalizedFiniteDoublingField d A q =
      articleNativeFiniteField A.fullPole A.boundaryAngle A.fullWeight A.boundaryWeight
        (A.background / d) q := by
  unfold normalizedFiniteDoublingField articleNativeFiniteField
  ring


end SteklovLean.Realization.Finite


