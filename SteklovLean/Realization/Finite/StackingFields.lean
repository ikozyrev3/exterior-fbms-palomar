module

public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import SteklovLean.Realization.Finite.BoundaryPolePullback

@[expose] public section

noncomputable section
open scoped BigOperators
namespace SteklovLean.Realization.Finite
open FraserSargentProperEmbedding (HalfCylinder)

/-- Source stacking interface field, with the actual boundary poles and
literal endpoint convention J_0=J_ell=0. Interface indices are one-based. -/
def stackingInterfaceField (ell : ℕ) (n : ℕ → ℕ)
    (angle : (i : ℕ) → Fin (n i) → Real.Angle)
    (waist : (i : ℕ) → Fin (n i) → ℝ) (i : ℕ)
    (q : HalfCylinder (Real.artanh (4/5 : ℝ))) : ℝ :=
  if 0 < i ∧ i < ell then
    ∑ j : Fin (n i), waist i j * boundaryCylinderPoleFieldExtension (4/5) (angle i j) q
  else 0

/-- Original source sheet field f_k, on its native cylinder. -/
def stackingSheetField (ell : ℕ) (n : ℕ → ℕ)
    (angle : (i : ℕ) → Fin (n i) → Real.Angle)
    (waist : (i : ℕ) → Fin (n i) → ℝ) (alpha : ℕ → ℝ) (k : ℕ)
    (q : HalfCylinder (Real.artanh (4/5 : ℝ))) : ℝ :=
  alpha k * upsilon (4/5) q.1 + stackingInterfaceField ell n angle waist (k-1) q -
    stackingInterfaceField ell n angle waist k q

/-- Source half-gap height coefficient. -/
def stackingHalfGapHeight (alpha : ℕ → ℝ) (i : ℕ) : ℝ :=
  (alpha (i+1)-alpha i)/2

/-- Actual half difference of adjacent native sheet fields. -/
def stackingHalfGap (ell : ℕ) (n : ℕ → ℕ)
    (angle : (i : ℕ) → Fin (n i) → Real.Angle)
    (waist : (i : ℕ) → Fin (n i) → ℝ) (alpha : ℕ → ℝ) (i : ℕ)
    (q : HalfCylinder (Real.artanh (4/5 : ℝ))) : ℝ :=
  (stackingSheetField ell n angle waist alpha (i+1) q -
    stackingSheetField ell n angle waist alpha i q)/2

/-- The source half-gap formula follows from the actual sheet difference. -/
theorem stackingHalfGap_eq (ell : ℕ) (n : ℕ → ℕ)
    (angle : (i : ℕ) → Fin (n i) → Real.Angle)
    (waist : (i : ℕ) → Fin (n i) → ℝ) (alpha : ℕ → ℝ) (i : ℕ)
    (q : HalfCylinder (Real.artanh (4/5 : ℝ))) :
    stackingHalfGap ell n angle waist alpha i q =
      stackingHalfGapHeight alpha i * upsilon (4/5) q.1 +
      stackingInterfaceField ell n angle waist i q -
      (stackingInterfaceField ell n angle waist (i-1) q +
        stackingInterfaceField ell n angle waist (i+1) q)/2 := by
  unfold stackingHalfGap stackingSheetField stackingHalfGapHeight
  simp only [Nat.add_sub_cancel]
  ring


end SteklovLean.Realization.Finite


