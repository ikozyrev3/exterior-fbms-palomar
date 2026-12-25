module

public import SteklovLean.Realization.Finite.NativeFiniteFieldBoundary

@[expose] public section

noncomputable section
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite
open FraserSargentProperEmbedding (HalfCylinder)

/-- The literal finite native field is continuous at every point of its
actual closed half-cylinder that is distinct from all its poles. -/
theorem articleNativeFiniteField_continuousAt {c : ℝ} {I J : Type*}
    [Fintype I] [Fintype J] (hc : 0 < c) (hc1 : c < 1)
    (p : I → InteriorCylinderPole c) (v : J → AddCircle (2*Real.pi))
    (w : I → ℝ) (z : J → ℝ) (b : ℝ) (q : HalfCylinder (Real.artanh c))
    (hp : ∀ i, q ≠ (p i).1) (hv : ∀ j, q ≠ boundaryCylinderPoint c (v j)) :
    ContinuousAt (articleNativeFiniteField p v w z b) q := by
  have ht : Continuous (fun q : HalfCylinder (Real.artanh c) => (q.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hbg : ContinuousAt (fun q : HalfCylinder (Real.artanh c) => b * upsilon c q.1) q :=
    (continuous_const.mul ((upsilon_contDiff c).continuous.comp ht)).continuousAt
  have hi : ContinuousAt (fun q => ∑ i, w i * interiorCylinderPoleFieldExtension c (p i) q) q := by
    apply tendsto_finsetSum
    intro i _
    exact (interiorCylinderPoleFieldExtension_continuousAt hc hc1 (p i) q (hp i)).const_mul _
  have hj : ContinuousAt (fun q => ∑ j, z j * boundaryCylinderPoleFieldExtension c (v j) q) q := by
    apply tendsto_finsetSum
    intro j _
    exact (boundaryCylinderPoleFieldExtension_continuousAt hc hc1 (v j) q (hv j)).const_mul _
  exact (hbg.add hi).add hj


end SteklovLean.Realization.Finite


