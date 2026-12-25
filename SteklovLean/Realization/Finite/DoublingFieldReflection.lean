module

public import SteklovLean.Realization.Finite.ReflectionDoublingData

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace SteklovLean.Realization.Finite
open FraserSargentProperEmbedding (HalfCylinder)
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 200000

/-- Reflection retains the ORIGINAL strict interior pole carrier. -/
def interiorPoleAngularReflection {c : ℝ} (p : InteriorCylinderPole c) : InteriorCylinderPole c :=
  ⟨cylinderAngularReflection p.1,p.2⟩

theorem cylinderAngularReflection_injective (T : ℝ) :
    Function.Injective (@cylinderAngularReflection T) := (cylinderAngularReflection_involutive T).injective

/-- Reflection covariance of the ACTUAL original I field extension, including
its assigned single pole value, proved from its ORIGINAL conditional modes. -/
theorem interiorCylinderPoleFieldExtension_reflection (c : ℝ) (p : InteriorCylinderPole c)
    (q : HalfCylinder (Real.artanh c)) :
    interiorCylinderPoleFieldExtension c (interiorPoleAngularReflection p) (cylinderAngularReflection q) =
      interiorCylinderPoleFieldExtension c p q := by
  classical
  have he : cylinderAngularReflection q = (interiorPoleAngularReflection p).1 ↔ q = p.1 :=
    (cylinderAngularReflection_injective _).eq_iff
  by_cases hq : q = p.1
  · rw [interiorCylinderPoleFieldExtension,dite_eq_left (he.mpr hq),
      interiorCylinderPoleFieldExtension,dite_eq_left hq]
  · rw [interiorCylinderPoleFieldExtension,dite_eq_right (fun h => hq (he.mp h)),
      interiorCylinderPoleFieldExtension,dite_eq_right hq]
    simp only [interiorCylinderPoleField,interiorPoleAngularReflection,cylinderAngularReflection]
    have hphase : (-(q.2 : Real.Angle))-(-(p.1.2 : Real.Angle)) = -((q.2 : Real.Angle)-(p.1.2 : Real.Angle)) := by abel
    rw [hphase]
    exact congrArg (fun r : ℝ => robinGreenCoefficient c 0 q.1 p.1.1 -
      radialW p.1.1*upsilon c q.1/criticality c+r)
      (greenAngleNonzeroSum_neg c q.1 p.1.1 ((q.2 : Real.Angle)-(p.1.2 : Real.Angle)))

/-- Reflection covariance of the ACTUAL original P field extension, without
assuming convergence of a proposed replacement trace or field symmetry. -/
theorem boundaryCylinderPoleFieldExtension_reflection (c : ℝ) (v : AddCircle (2*Real.pi))
    (q : HalfCylinder (Real.artanh c)) :
    boundaryCylinderPoleFieldExtension c (-v) (cylinderAngularReflection q) =
      boundaryCylinderPoleFieldExtension c v q := by
  classical
  have he : cylinderAngularReflection q = boundaryCylinderPoint c (-v) ↔ q = boundaryCylinderPoint c v :=
    by
      change cylinderAngularReflection q = cylinderAngularReflection (boundaryCylinderPoint c v) ↔ q = boundaryCylinderPoint c v
      exact (cylinderAngularReflection_injective (Real.artanh c)).eq_iff
  by_cases hq : q = boundaryCylinderPoint c v
  · rw [boundaryCylinderPoleFieldExtension,dite_eq_left (he.mpr hq),
      boundaryCylinderPoleFieldExtension,dite_eq_left hq]
  · rw [boundaryCylinderPoleFieldExtension,dite_eq_right (fun h => hq (he.mp h)),
      boundaryCylinderPoleFieldExtension,dite_eq_right hq]
    simp only [boundaryCylinderPoleField,cylinderAngularReflection]
    congr 1
    apply tsum_congr
    intro k
    have hphase : (-(q.2 : Real.Angle))-(-(v : Real.Angle)) = -((q.2 : Real.Angle)-(v : Real.Angle)) := by abel
    rw [hphase,smul_neg]
    exact congrArg (fun r : ℝ => greenDecayingMode c (k+1) q.1/greenModeNu c (k+1)*r)
      (Real.Angle.cos_neg ((k+1) • ((q.2 : Real.Angle)-(v : Real.Angle))))

/-- The ENTIRE original normalized doubling field has the source reflection
symmetry, derived from native input reflection and actual finite reindexing.
No field or force symmetry appears as an input data field. -/
theorem normalizedFiniteDoublingField_reflection {c : ℝ} {gamma b : ℕ}
    [NeZero gamma] [NeZero b] (d : ℝ) (A : FiniteDoublingData c (ZMod gamma) (ZMod b))
    (href : FiniteDoublingDataReflected A) (q : HalfCylinder (Real.artanh c)) :
    normalizedFiniteDoublingField d A (cylinderAngularReflection q) = normalizedFiniteDoublingField d A q := by
  have hI (i : ZMod gamma) : A.fullWeight (-i) *
      interiorCylinderPoleFieldExtension c (A.fullPole (-i)) (cylinderAngularReflection q) =
      A.fullWeight i * interiorCylinderPoleFieldExtension c (A.fullPole i) q := by
    have hp : A.fullPole (-i) = interiorPoleAngularReflection (A.fullPole i) := Subtype.ext (href.2.2.1 i)
    rw [href.1 i,hp,interiorCylinderPoleFieldExtension_reflection]
  have hB (j : ZMod b) : A.boundaryWeight (-j) *
      boundaryCylinderPoleFieldExtension c (A.boundaryAngle (-j)) (cylinderAngularReflection q) =
      A.boundaryWeight j * boundaryCylinderPoleFieldExtension c (A.boundaryAngle j) q := by
    rw [href.2.1 j,href.2.2.2.1 j,boundaryCylinderPoleFieldExtension_reflection]
  have hsumI : (∑ i, A.fullWeight i * interiorCylinderPoleFieldExtension c (A.fullPole i) (cylinderAngularReflection q)) =
      ∑ i, A.fullWeight i * interiorCylinderPoleFieldExtension c (A.fullPole i) q := by
    apply Fintype.sum_equiv (Equiv.neg _)
    intro i
    simpa only [Equiv.neg_apply,neg_neg] using hI (-i)
  have hsumB : (∑ j, A.boundaryWeight j * boundaryCylinderPoleFieldExtension c (A.boundaryAngle j) (cylinderAngularReflection q)) =
      ∑ j, A.boundaryWeight j * boundaryCylinderPoleFieldExtension c (A.boundaryAngle j) q := by
    apply Fintype.sum_equiv (Equiv.neg _)
    intro j
    simpa only [Equiv.neg_apply,neg_neg] using hB (-j)
  unfold normalizedFiniteDoublingField
  rw [hsumB,hsumI]
  rfl

/-- Literal source u, with its ORIGINAL waist scale, is reflection invariant. -/
theorem finiteDoublingField_reflection {c : ℝ} {gamma b : ℕ}
    [NeZero gamma] [NeZero b] (tau d : ℝ) (A : FiniteDoublingData c (ZMod gamma) (ZMod b))
    (href : FiniteDoublingDataReflected A) (q : HalfCylinder (Real.artanh c)) :
    finiteDoublingField tau d A (cylinderAngularReflection q) = finiteDoublingField tau d A q := by
  unfold finiteDoublingField
  rw [normalizedFiniteDoublingField_reflection d A href]


end SteklovLean.Realization.Finite


