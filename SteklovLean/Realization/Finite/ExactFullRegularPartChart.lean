module

public import SteklovLean.Realization.Finite.ExactDoublingFieldJets
public import SteklovLean.Realization.Finite.UniformGeometryActualBoundaryFieldC1

@[expose] public section

/-! Exact moving-chart expansion of the original full regular part. -/

noncomputable section
open scoped BigOperators ContDiff Topology
namespace SteklovLean.Realization.Finite
open FraserSargentProperEmbedding (HalfCylinder)

/-- The original finite full-regular-part expression in the moving height and
real-angle chart. Below the physical target floor it is set to zero only to
make a total chart function. -/
def finiteDoublingFullRegularPartChartLift
    {I J : Type*} [Fintype I] [Fintype J]
    (d : ℝ) (A : FiniteDoublingData (realizationCriticalParameter d) I J)
    (i : I) (x : ℝ × ℝ) : ℝ := by
  classical
  exact if h : Real.artanh (realizationCriticalParameter d) ≤
      realizationCriticalHeight d + x.1 then
    finiteDoublingFullRegularPart d A i
      ⟨⟨realizationCriticalHeight d + x.1, h⟩,
        (x.2 : AddCircle (2 * Real.pi))⟩
  else 0

/-- The selected native regularized full-pole term in the same moving chart. -/
def finiteDoublingSelectedFullPoleRegularPartChartLift
    {I J : Type*} [Fintype I] [Fintype J]
    (d : ℝ) (A : FiniteDoublingData (realizationCriticalParameter d) I J)
    (i : I) (x : ℝ × ℝ) : ℝ := by
  classical
  exact if h : Real.artanh (realizationCriticalParameter d) ≤
      realizationCriticalHeight d + x.1 then
    A.fullWeight i * interiorCylinderPoleRegularPart
      (realizationCriticalParameter d) (A.fullPole i)
      ⟨⟨realizationCriticalHeight d + x.1, h⟩,
        (x.2 : AddCircle (2 * Real.pi))⟩
  else 0

/-- Above the physical target floor, the native regularized expansion is
exactly its background, actual boundary fields, actual nonselected interior
fields, and the selected original regularized pole. Every nonselected source
retains its original finite-doubling carrier. -/
theorem finiteDoublingFullRegularPartChartLift_eq_components
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (d : ℝ) (A : FiniteDoublingData (realizationCriticalParameter d) I J)
    (i : I) (x : ℝ × ℝ)
    (hfar : Real.artanh (realizationCriticalParameter d) + 1 <
      realizationCriticalHeight d + x.1)
    (hgap : ∀ j : I, j ≠ i → 0 < articlePoleNativeChordSeparation
      (finitePoleTargetSourceCoordinates
        (realizationCriticalHeight d + x.1)
        ((A.fullPole j).1.1 : ℝ) x.2 ((A.fullPole j).1.2))) :
    finiteDoublingFullRegularPartChartLift d A i x =
      A.background / d * upsilon (realizationCriticalParameter d)
          (realizationCriticalHeight d + x.1) +
        finiteDoublingBoundaryPoleSumLift d A.boundaryAngle A.boundaryWeight x +
        finiteInteriorCylinderPolePullbackSumLift d
          (fun j : {j : I // j ≠ i} =>
            ((A.fullPole j.1).1.1 : ℝ) - realizationCriticalHeight d)
          (fun j => (A.fullPole j.1).1.2)
          (fun j => A.fullWeight j.1) x +
        finiteDoublingSelectedFullPoleRegularPartChartLift d A i x := by
  classical
  let c := realizationCriticalParameter d
  let H := realizationCriticalHeight d
  have htarget : Real.artanh c ≤ H + x.1 := by
    dsimp [c, H]
    linarith [hfar]
  let q : HalfCylinder (Real.artanh c) :=
    ⟨⟨H + x.1, show H + x.1 ∈ Set.Ici (Real.artanh c) by
        simpa using htarget⟩,
      (x.2 : AddCircle (2 * Real.pi))⟩
  let T := {j : I // j ≠ i}
  let Arest : FiniteDoublingData c T Unit := {
    fullPole := fun j => A.fullPole j.1
    boundaryAngle := fun _ => 0
    fullWeight := fun j => A.fullWeight j.1
    boundaryWeight := fun _ => 0
    background := A.background
  }
  have hgapRest : ∀ j : T, 0 < articlePoleNativeChordSeparation
      (finitePoleTargetSourceCoordinates (H + x.1)
        ((Arest.fullPole j).1.1 : ℝ) x.2 ((Arest.fullPole j).1.2)) := by
    intro j
    simpa [Arest, H] using hgap j.1 j.2
  have hnative := finiteInteriorCylinderPolePullbackSumLift_eq_native_extension_sum
    d Arest x htarget hgapRest
  have hsumErase :
      (∑ j ∈ Finset.univ.erase i,
        A.fullWeight j * interiorCylinderPoleFieldExtension c (A.fullPole j) q) =
      ∑ j : T,
        A.fullWeight j.1 * interiorCylinderPoleFieldExtension c
          (A.fullPole j.1) q := by
    classical
    have hsub : ∀ j : I, j ∈ Finset.univ.erase i ↔ j ≠ i := by simp
    simpa using (Finset.sum_subtype (s := Finset.univ.erase i)
      (p := fun j : I => j ≠ i) (F := inferInstance) hsub
      (fun j => A.fullWeight j * interiorCylinderPoleFieldExtension c
        (A.fullPole j) q))
  have hnative' :
      finiteInteriorCylinderPolePullbackSumLift d
          (fun j : T => ((A.fullPole j.1).1.1 : ℝ) - H)
          (fun j => (A.fullPole j.1).1.2)
          (fun j => A.fullWeight j.1) x =
        ∑ j : T,
          A.fullWeight j.1 * interiorCylinderPoleFieldExtension c
            (A.fullPole j.1) q := by
    simpa [Arest, c, H, q] using hnative
  have hexp := finiteDoublingFullRegularPart_expansion d A i q
  unfold finiteDoublingFullRegularPartChartLift
  rw [dif_pos htarget, hexp]
  rw [finiteDoublingBoundaryPoleSumLift_eq_native_extensions
    (v := A.boundaryAngle) (w := A.boundaryWeight) (x := x) (by
      simpa [c, H] using hfar)]
  unfold finiteDoublingSelectedFullPoleRegularPartChartLift
  rw [dif_pos htarget]
  rw [hsumErase, ← hnative']


set_option maxHeartbeats 1000000


set_option maxHeartbeats 200000


end SteklovLean.Realization.Finite


/-! The neighborhood derivative transfer is also free of nonstandard axioms. -/


/-! The targetwise selected regularized pole adapter uses only standard axioms. -/


/-! Componentwise assembly at arbitrary targets uses only standard axioms. -/


/-! The explicit zero-force full-chart estimate also uses only standard axioms. -/


/-! The full open-window derivative bound also uses only standard axioms. -/


/-! The exact-center C0 estimate also uses only standard axioms. -/


/-! The full C0 polygon-window estimate also uses only standard axioms. -/


/-! Convex-window propagation of an exact center value uses only standard axioms. -/


/-! The explicit polygon-window value transfer uses only standard axioms. -/

