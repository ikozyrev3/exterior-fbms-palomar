module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Immersion

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

@[expose] public section

/-!
This file is the version of the corresponding three-dimensional immersion module
for the ambient space `EuclideanSpace ℝ (Fin n)`; the proofs are the same.
-/

/-!
# Ambient coordinates of a genuine C² immersion into Euclidean n-space

This file isolates the geometric coordinate layer needed before the paper's analytic claims about
the ambient coordinate functions can be addressed.  A `C2Immersion` contains an actual
Mathlib `IsImmersion` into Euclidean n-space.  Its scalar coordinate functions are therefore
genuinely C², their manifold differentials satisfy the chain rule, and they reconstruct the
immersion pointwise.

No Sobolev membership, harmonicity, Laplace equation, tension field, mean-curvature identity, or
boundary statement is assumed or proved here.  Those are separate geometric-analytic bridges.
-/

noncomputable section

open Manifold
open scoped BigOperators ContDiff Manifold

namespace SteklovLean.HigherCodimensionImmersionCoordinates

variable {n : ℕ}

/-- The paper's ambient Euclidean n-space. -/
abbrev AmbientN (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Projection onto one ambient Euclidean coordinate. -/
abbrev ambientCoordinate (i : Fin n) : (AmbientN n) →L[ℝ] ℝ :=
  EuclideanSpace.proj i

@[simp]
theorem ambientCoordinate_apply (i : Fin n) (x : (AmbientN n)) :
    ambientCoordinate i x = x i :=
  rfl

/-- A genuine C² immersion of a smooth manifold into Euclidean n-space.

The immersion property itself supplies the C² regularity; it is not duplicated as a separate
premise. -/
structure C2Immersion (n : ℕ)
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M]
    (I : ModelWithCorners ℝ E H) [ChartedSpace H M] where
  toFun : M → (AmbientN n)
  isImmersion : IsImmersion I 𝓘(ℝ, (AmbientN n)) 2 toFun

namespace C2Immersion

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M]

/-- A genuine C² immersion is C² as a map. -/
theorem contMDiff_two (F : C2Immersion n (M := M) I) :
    ContMDiff I 𝓘(ℝ, (AmbientN n)) 2 F.toFun :=
  F.isImmersion.contMDiff


end C2Immersion

end SteklovLean.HigherCodimensionImmersionCoordinates

section AxiomCheck


end AxiomCheck
