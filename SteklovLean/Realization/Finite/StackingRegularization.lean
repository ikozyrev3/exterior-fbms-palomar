module

public import SteklovLean.Realization.Finite.DoublingFieldRegularization
public import SteklovLean.Realization.Finite.StackingFields

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite
open FraserSargentProperEmbedding (HalfCylinder)
set_option backward.isDefEq.respectTransparency false

/-- Native regular extension of the actual half gap: replace only the own
pole by its proved logarithmic regular part. Other fields are retained. -/
def stackingHalfGapRegularPart (ell : ℕ) (n : ℕ → ℕ)
    (angle : (i : ℕ) → Fin (n i) → Real.Angle)
    (waist : (i : ℕ) → Fin (n i) → ℝ) (alpha : ℕ → ℝ)
    (i : ℕ) (j : Fin (n i)) (q : HalfCylinder (Real.artanh (4/5 : ℝ))) : ℝ :=
  stackingHalfGap ell n angle waist alpha i q -
    waist i j * boundaryCylinderPoleFieldExtension (4/5) (angle i j) q +
    waist i j * boundaryCylinderPoleRegularPart (4/5) (angle i j) q


/-- Literal source unscaled height residual at a half bridge, with the
physical boundary conformal factor c=4/5. -/
def stackingHeightResidual (ell : ℕ) (n : ℕ → ℕ)
    (angle : (i : ℕ) → Fin (n i) → Real.Angle)
    (waist : (i : ℕ) → Fin (n i) → ℝ) (alpha : ℕ → ℝ)
    (i : ℕ) (j : Fin (n i)) : ℝ :=
  stackingHalfGapRegularPart ell n angle waist alpha i j
    (boundaryCylinderPoint (4/5) (angle i j)) -
    waist i j * Real.log (2*(4/5:ℝ)/waist i j)

/-- Source boundary force uses the odd part of the actual regular trace,
retaining the article's convention for its even Lipschitz cusp. -/
def stackingForce (ell : ℕ) (n : ℕ → ℕ)
    (angle : (i : ℕ) → Fin (n i) → Real.Angle)
    (waist : (i : ℕ) → Fin (n i) → ℝ) (alpha : ℕ → ℝ)
    (i : ℕ) (j : Fin (n i)) : ℝ :=
  deriv (poleOddPart (fun phi : ℝ => stackingHalfGapRegularPart ell n angle waist alpha i j
    (boundaryCylinderPoint (4/5) (angle i j + (phi : Real.Angle))))) 0 / waist i j

end SteklovLean.Realization.Finite


