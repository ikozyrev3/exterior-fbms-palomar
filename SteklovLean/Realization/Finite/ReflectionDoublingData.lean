module

public import SteklovLean.Realization.Finite.CriticalDoublingCoordinates

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace SteklovLean.Realization.Finite
open FraserSargentProperEmbedding (HalfCylinder)
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 200000

/-- Source positivity of the two ORIGINAL waist-ratio families. -/
def DoublingCoordinatesPositive {I J : Type*} (y : FiniteDoublingCoordinates I J) : Prop :=
  (∀ i, 0 < doublingFullWeight y i) ∧ (∀ j, 0 < doublingBoundaryWeight y j)

variable {gamma b : ℕ} [NeZero gamma] [NeZero b]

/-- The TWO literal source normalizations, on original cyclic indices. -/
def DoublingCoordinatesNormalized (y : FiniteDoublingCoordinates (ZMod gamma) (ZMod b)) : Prop :=
  (gamma : ℝ)⁻¹ * (∑ i, doublingFullWeight y i) = 1 ∧ (∑ i, doublingOffset y i) = 0

/-- EXACT source reflection and both zero-angle mirror centres. Angle
equalities are in the ORIGINAL circle, not impossible equalities between
principal real representatives across a cut. No force equation is data. -/
def DoublingCoordinatesReflected (y : FiniteDoublingCoordinates (ZMod gamma) (ZMod b)) : Prop :=
  (∀ i, doublingFullWeight y (-i) = doublingFullWeight y i) ∧
  (∀ i, doublingOffset y (-i) = doublingOffset y i) ∧
  (∀ i, (doublingAngle y (-i) : AddCircle (2*Real.pi)) = -(doublingAngle y i : AddCircle (2*Real.pi))) ∧
  (∀ j, doublingBoundaryWeight y (-j) = doublingBoundaryWeight y j) ∧
  (∀ j, (doublingBoundaryAngle y (-j) : AddCircle (2*Real.pi)) = -(doublingBoundaryAngle y j : AddCircle (2*Real.pi))) ∧
  (doublingAngle y 0 : AddCircle (2*Real.pi)) = 0 ∧
  (doublingBoundaryAngle y 0 : AddCircle (2*Real.pi)) = 0

/-- Source INPUT constraints for positive-genus doubling: positivity, both
normalizations, reflection, and ORIGINAL full/boundary centre separation.
No regularity, residual vanishing, limit or invertibility is assumed. -/
def DoublingCoordinatesAdmissible (y : FiniteDoublingCoordinates (ZMod gamma) (ZMod b)) : Prop :=
  DoublingCoordinatesPositive y ∧ DoublingCoordinatesNormalized y ∧ DoublingCoordinatesReflected y ∧
  Function.Injective (doublingComplexPoint y) ∧
  Function.Injective (fun j => (doublingBoundaryAngle y j : AddCircle (2*Real.pi)))

/-- Actual angular reflection of the ORIGINAL half-cylinder. -/
def cylinderAngularReflection {T : ℝ} (q : HalfCylinder T) : HalfCylinder T := (q.1,-q.2)

theorem cylinderAngularReflection_involutive (T : ℝ) :
    Function.Involutive (@cylinderAngularReflection T) := by
  intro q
  simp [cylinderAngularReflection]


/-- The same source reflection constraints read on the ORIGINAL native input
data. This assumes no field symmetry, force parity, residual equation or
invertibility conclusion; those must be derived from the actual fields. -/
def FiniteDoublingDataReflected {c : ℝ} (A : FiniteDoublingData c (ZMod gamma) (ZMod b)) : Prop :=
  (∀ i, A.fullWeight (-i) = A.fullWeight i) ∧
  (∀ j, A.boundaryWeight (-j) = A.boundaryWeight j) ∧
  (∀ i, (A.fullPole (-i)).1 = cylinderAngularReflection (A.fullPole i).1) ∧
  (∀ j, A.boundaryAngle (-j) = -A.boundaryAngle j) ∧
  (A.fullPole 0).1.2 = 0 ∧ A.boundaryAngle 0 = 0


/-- Exact original positive waist ratios are inherited by the actual native
critical source data. This concludes positivity, not residual vanishing. -/
theorem criticalFiniteDoublingData_positive (d : ℝ)
    (y : FiniteDoublingCoordinates (ZMod gamma) (ZMod b))
    (hdom : ∀ i, Real.artanh (realizationCriticalParameter d) < realizationCriticalHeight d+doublingOffset y i)
    (hpos : DoublingCoordinatesPositive y) :
    (∀ i, 0 < (criticalFiniteDoublingData d y hdom).fullWeight i) ∧
    (∀ j, 0 < (criticalFiniteDoublingData d y hdom).boundaryWeight j) := hpos


/-- Actual native full centres, not just coordinate labels, are exchanged
by the ORIGINAL source reflection i -> -i. -/
theorem criticalFiniteDoublingData_full_reflection (d : ℝ)
    (y : FiniteDoublingCoordinates (ZMod gamma) (ZMod b))
    (hdom : ∀ i, Real.artanh (realizationCriticalParameter d) < realizationCriticalHeight d+doublingOffset y i)
    (href : DoublingCoordinatesReflected y) (i : ZMod gamma) :
    ((criticalFiniteDoublingData d y hdom).fullPole (-i)).1 =
      cylinderAngularReflection ((criticalFiniteDoublingData d y hdom).fullPole i).1 := by
  apply Prod.ext
  · apply Subtype.ext
    change realizationCriticalHeight d+doublingOffset y (-i) = realizationCriticalHeight d+doublingOffset y i
    rw [href.2.1]
  · exact href.2.2.1 i


/-- Both original zero-index centres lie ON the source reflection mirror. -/
theorem criticalFiniteDoublingData_zero_angles (d : ℝ)
    (y : FiniteDoublingCoordinates (ZMod gamma) (ZMod b))
    (hdom : ∀ i, Real.artanh (realizationCriticalParameter d) < realizationCriticalHeight d+doublingOffset y i)
    (href : DoublingCoordinatesReflected y) :
    ((criticalFiniteDoublingData d y hdom).fullPole 0).1.2 = 0 ∧
    (criticalFiniteDoublingData d y hdom).boundaryAngle 0 = 0 :=
  ⟨href.2.2.2.2.2.1,href.2.2.2.2.2.2⟩

/-- ALL source reflection inputs, including weight ratios and both mirror
centres, are inherited by the ACTUAL original native critical data. -/
theorem criticalFiniteDoublingData_reflected (d : ℝ)
    (y : FiniteDoublingCoordinates (ZMod gamma) (ZMod b))
    (hdom : ∀ i, Real.artanh (realizationCriticalParameter d) < realizationCriticalHeight d+doublingOffset y i)
    (href : DoublingCoordinatesReflected y) :
    FiniteDoublingDataReflected (criticalFiniteDoublingData d y hdom) := by
  refine ⟨href.1,href.2.2.2.1,criticalFiniteDoublingData_full_reflection d y hdom href,
    href.2.2.2.2.1, ?_⟩
  exact criticalFiniteDoublingData_zero_angles d y hdom href


end SteklovLean.Realization.Finite


