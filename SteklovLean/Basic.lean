module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.LocallyConvex.HahnBanach
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.

# Two structures of the abstract Steklov setting

* `SteklovSetup`: a compact embedding `V → H` of Hilbert spaces, a bounded solution operator
  `H → V`, a shift, and the symmetry of the resolvent. In the application `H = L²(∂Σ)` and
  `V = H¹(∂Σ)`. The fields are hypotheses; this module constructs no instance for a surface.
* `IsSymplectic`: an alternating nondegenerate bilinear form.

This module is a part of an older library on the Steklov spectrum of exterior free-boundary
minimal surfaces. The slice keeps only the declarations on which other modules depend.
-/

@[expose] public section

open scoped InnerProductSpace

noncomputable section

variable {H V : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The analytic input of Theorem 6.2, bundled.  Each field is a fact the paper
proves by hand; none of them is assumed here to be provable in Lean.

`H` is `L²(∂Σ)` and `V` is `H¹(∂Σ)`.  `lam` is the real shift for which
`S + lam` is invertible (Step 5 of the paper's proof). -/
structure SteklovSetup (H V : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  /-- The inclusion `H¹(∂Σ) ↪ L²(∂Σ)`. -/
  emb : V →L[ℝ] H
  /-- Rellich-Kondrachov on the *compact* boundary `∂Σ`.  This is the only place
  where compactness of `∂Σ` is used, and it is what makes the whole theorem work
  even though `Σ` itself is non-compact. -/
  emb_compact : IsCompactOperator emb
  /-- Well-posedness of the normalised Dirichlet problem together with elliptic
  regularity: the resolvent maps `L²(∂Σ)` boundedly into `H¹(∂Σ)`. -/
  sol : H →L[ℝ] V
  /-- The real shift making `S + lam` invertible. -/
  lam : ℝ
  /-- Symmetry of the Steklov operator (Proposition 6.1), transported to the
  resolvent. -/
  symm : (LinearMap.comp (emb : V →ₗ[ℝ] H) (sol : H →ₗ[ℝ] V)).IsSymmetric

namespace SteklovSetup

variable (D : SteklovSetup H V)


end SteklovSetup

end


section Discreteness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]


end Discreteness

namespace SteklovSetup

variable {H V : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable (D : SteklovSetup H V)


end SteklovSetup

section NonVacuity


end NonVacuity

section SymplecticBookkeeping


open Module (finrank)
open LinearMap (BilinForm)

variable {K A : Type*} [Field K] [AddCommGroup A] [Module K A] [FiniteDimensional K A]
  {ω : BilinForm K A} {W V : Submodule K A}

/-- A symplectic form: alternating and nondegenerate. -/
structure IsSymplectic (ω : BilinForm K A) : Prop where
  alt : ω.IsAlt
  nondeg : ω.Nondegenerate


end SymplecticBookkeeping

section AxiomCheck


end AxiomCheck
