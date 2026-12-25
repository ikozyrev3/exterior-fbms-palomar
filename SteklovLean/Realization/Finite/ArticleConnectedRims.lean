module

public import SteklovLean.Realization.Finite.ArticleRelativeField

@[expose] public section

/-! Continuation along the actual full or half seam, using the height
estimate only at the first possible contact with a tiny pole neighborhood. -/
noncomputable section
open Set Filter Topology
open scoped unitInterval
set_option autoImplicit false
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)
open CompactComplementEnds

variable {U V : Type} {c : ℝ}

def seamPole (A : FiniteDoublingData c U V) : U ⊕ V → HalfCylinder (Real.artanh c) :=
  Sum.elim (fun u => (A.fullPole u).val)
    (fun v => boundaryCylinderPoint c (A.boundaryAngle v))

theorem seam_pole_separated (A : FiniteDoublingData c U V) (j : U ⊕ V)
    (q : HalfCylinder (Real.artanh c)) (τ : ℝ)
    (hj : ∀ k, k ≠ j → τ ≤ cylinderPoleChordSeparation (seamPole A k) q)
    (h : τ ≤ cylinderPoleChordSeparation (seamPole A j) q) : poleSeparated A τ q := by
  have H (k) : τ ≤ cylinderPoleChordSeparation (seamPole A k) q := by
    by_cases e : k = j
    · exact e.symm ▸ h
    exact hj k e
  exact ⟨fun i => H (.inl i),fun i => H (.inr i)⟩

variable [Fintype U] [Fintype V]


end SteklovLean.Realization.Finite.BridgeScale
