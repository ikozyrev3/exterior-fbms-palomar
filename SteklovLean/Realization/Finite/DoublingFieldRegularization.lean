module

public import Mathlib.Analysis.Calculus.Deriv.Abs
public import SteklovLean.Realization.Finite.AnnulusCoordinates
public import SteklovLean.Realization.Finite.BoundaryPolePullback
public import SteklovLean.Realization.Finite.BoundaryPoleRegularPart

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace SteklovLean.Realization.Finite
open FraserSargentProperEmbedding (HalfCylinder)
set_option backward.isDefEq.respectTransparency true

/-- Finite original source data, before positivity, separation, reflection and
normalization constraints. These are inputs, not assumed matching conclusions. -/
structure FiniteDoublingData (c : ℝ) (I J : Type*) where
  fullPole : I → InteriorCylinderPole c
  boundaryAngle : J → AddCircle (2 * Real.pi)
  fullWeight : I → ℝ
  boundaryWeight : J → ℝ
  background : ℝ

variable {c : ℝ} {I J : Type*} [Fintype I] [Fintype J]

/-- EXACT source u/tau on the original cylinder, extended only at its finite
pole set. All identifications with native fields below are off that set. -/
def normalizedFiniteDoublingField (d : ℝ) (A : FiniteDoublingData c I J)
    (q : HalfCylinder (Real.artanh c)) : ℝ :=
  A.background / d * upsilon c q.1 +
    ∑ j, A.boundaryWeight j * boundaryCylinderPoleFieldExtension c (A.boundaryAngle j) q +
    ∑ i, A.fullWeight i * interiorCylinderPoleFieldExtension c (A.fullPole i) q

/-- The actual source doubling field u, with original waist scale tau. -/
def finiteDoublingField (tau d : ℝ) (A : FiniteDoublingData c I J)
    (q : HalfCylinder (Real.artanh c)) : ℝ :=
  tau * normalizedFiniteDoublingField d A q

/-- Remove the own original I field and insert its PROVED logarithmic regular
extension. The other original pole fields are retained without modification. -/
def finiteDoublingFullRegularPart (d : ℝ) (A : FiniteDoublingData c I J) (i : I)
    (q : HalfCylinder (Real.artanh c)) : ℝ :=
  normalizedFiniteDoublingField d A q -
    A.fullWeight i * interiorCylinderPoleFieldExtension c (A.fullPole i) q +
    A.fullWeight i * interiorCylinderPoleRegularPart c (A.fullPole i) q

/-- The analogous original boundary logarithmic regular extension. -/
def finiteDoublingBoundaryRegularPart (d : ℝ) (A : FiniteDoublingData c I J) (j : J)
    (q : HalfCylinder (Real.artanh c)) : ℝ :=
  normalizedFiniteDoublingField d A q -
    A.boundaryWeight j * boundaryCylinderPoleFieldExtension c (A.boundaryAngle j) q +
    A.boundaryWeight j * boundaryCylinderPoleRegularPart c (A.boundaryAngle j) q

/-- Off ALL original poles the finite field is literally the source sum of
native punctured P and I fields. No convergence of an invented model is used. -/
theorem normalizedFiniteDoublingField_eq_native (d : ℝ) (A : FiniteDoublingData c I J)
    (q : HalfCylinder (Real.artanh c))
    (hfull : ∀ i, q ≠ (A.fullPole i).1)
    (hboundary : ∀ j, q ≠ boundaryCylinderPoint c (A.boundaryAngle j)) :
    normalizedFiniteDoublingField d A q = A.background/d * upsilon c q.1 +
      ∑ j, A.boundaryWeight j * boundaryCylinderPoleField c (A.boundaryAngle j) ⟨q,hboundary j⟩ +
      ∑ i, A.fullWeight i * interiorCylinderPoleField c (A.fullPole i) ⟨q,hfull i⟩ := by
  classical
  simp [normalizedFiniteDoublingField, boundaryCylinderPoleFieldExtension,
    interiorCylinderPoleFieldExtension, hfull, hboundary]


/-- Exact cancellation of the entire own extended field, including its assigned
pole value; the remaining finite sum has only OTHER original source fields. -/
theorem finiteDoublingFullRegularPart_expansion [DecidableEq I]
    (d : ℝ) (A : FiniteDoublingData c I J) (i : I) (q : HalfCylinder (Real.artanh c)) :
    finiteDoublingFullRegularPart d A i q = A.background/d * upsilon c q.1 +
      ∑ j, A.boundaryWeight j * boundaryCylinderPoleFieldExtension c (A.boundaryAngle j) q +
      ∑ i' ∈ Finset.univ.erase i, A.fullWeight i' * interiorCylinderPoleFieldExtension c (A.fullPole i') q +
      A.fullWeight i * interiorCylinderPoleRegularPart c (A.fullPole i) q := by
  have he := Finset.sum_erase_add (s := Finset.univ)
    (f := fun i' => A.fullWeight i' * interiorCylinderPoleFieldExtension c (A.fullPole i') q) (Finset.mem_univ i)
  unfold finiteDoublingFullRegularPart normalizedFiniteDoublingField
  rw [← he]
  ring

/-- Exact boundary self-field cancellation in the entire original finite sum. -/
theorem finiteDoublingBoundaryRegularPart_expansion [DecidableEq J]
    (d : ℝ) (A : FiniteDoublingData c I J) (j : J) (q : HalfCylinder (Real.artanh c)) :
    finiteDoublingBoundaryRegularPart d A j q = A.background/d * upsilon c q.1 +
      ∑ j' ∈ Finset.univ.erase j, A.boundaryWeight j' * boundaryCylinderPoleFieldExtension c (A.boundaryAngle j') q +
      ∑ i, A.fullWeight i * interiorCylinderPoleFieldExtension c (A.fullPole i) q +
      A.boundaryWeight j * boundaryCylinderPoleRegularPart c (A.boundaryAngle j) q := by
  have he := Finset.sum_erase_add (s := Finset.univ)
    (f := fun j' => A.boundaryWeight j' * boundaryCylinderPoleFieldExtension c (A.boundaryAngle j') q) (Finset.mem_univ j)
  unfold finiteDoublingBoundaryRegularPart normalizedFiniteDoublingField
  rw [← he]
  ring


/-- The source full scaled height formula, evaluated at the ORIGINAL native
interior pole with its ORIGINAL conformal factor lambda=annulusRadius. -/
def finiteDoublingFullHeightResidual (varsigma d : ℝ) (A : FiniteDoublingData c I J) (i : I) : ℝ :=
  d * finiteDoublingFullRegularPart d A i (A.fullPole i).1 + varsigma * A.fullWeight i -
    d * A.fullWeight i * Real.log (2 * annulusRadius c (A.fullPole i).1.1 / A.fullWeight i)

/-- The source boundary height formula, with physical conformal factor c. -/
def finiteDoublingBoundaryHeightResidual (varsigma d : ℝ) (A : FiniteDoublingData c I J) (j : J) : ℝ :=
  d * finiteDoublingBoundaryRegularPart d A j (boundaryCylinderPoint c (A.boundaryAngle j)) +
    varsigma * A.boundaryWeight j - d * A.boundaryWeight j * Real.log (2*c/A.boundaryWeight j)

/-- Coordinate lift of the ENTIRE full regular expression at a fixed source.
The outside-carrier extension must be excluded by strict native germs in any
subsequent derivative theorem; no smoothness is part of this definition. -/
def finiteDoublingFullRegularLift (d : ℝ) (A : FiniteDoublingData c I J) (i : I) (t phi : ℝ) : ℝ := by
  classical
  exact if ht : Real.artanh c ≤ t then
    finiteDoublingFullRegularPart d A i (⟨t,ht⟩,(A.fullPole i).1.2 + (phi : AddCircle (2*Real.pi))) else 0

/-- Genuine evaluation-height derivative, with the source pole fixed INSIDE
the derivative and the source physical-radius correction -w/2 retained. -/
def finiteDoublingFullRadialForce (d : ℝ) (A : FiniteDoublingData c I J) (i : I) : ℝ :=
  deriv (fun t => finiteDoublingFullRegularLift d A i t 0) (A.fullPole i).1.1 / A.fullWeight i -
    radialW (A.fullPole i).1.1 / 2

/-- Genuine angular derivative of the entire full regular expression. -/
def finiteDoublingFullAngularForce (d : ℝ) (A : FiniteDoublingData c I J) (i : I) : ℝ :=
  deriv (fun phi => finiteDoublingFullRegularLift d A i (A.fullPole i).1.1 phi) 0 / A.fullWeight i

/-- Odd part in a real local pole coordinate. The article uses its derivative
at a boundary pole, allowing an even Lipschitz cusp in the whole trace. -/
def poleOddPart (f : ℝ → ℝ) (phi : ℝ) : ℝ := (f phi-f (-phi))/2

/-- Source boundary force: derivative of the ODD PART of the entire regular
trace, as specified before lem:self. No derivative of its even cusp is taken. -/
def finiteDoublingBoundaryForce (d : ℝ) (A : FiniteDoublingData c I J) (j : J) : ℝ :=
  deriv (poleOddPart (fun phi : ℝ => finiteDoublingBoundaryRegularPart d A j
    (boundaryCylinderPoint c (A.boundaryAngle j + (phi : AddCircle (2*Real.pi)))))) 0 / A.boundaryWeight j

/-- The native lift at the source is precisely its original regular value. -/
theorem finiteDoublingFullRegularLift_at_source (d : ℝ) (A : FiniteDoublingData c I J) (i : I) :
    finiteDoublingFullRegularLift d A i (A.fullPole i).1.1 0 =
      finiteDoublingFullRegularPart d A i (A.fullPole i).1 := by
  simp [finiteDoublingFullRegularLift, (A.fullPole i).2.le]

end SteklovLean.Realization.Finite


