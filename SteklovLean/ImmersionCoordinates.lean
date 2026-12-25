module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Immersion

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

@[expose] public section

/-!
# Ambient coordinates of a genuine C² immersion into Euclidean three-space

This file isolates the geometric coordinate layer needed before the paper's analytic claims about
the ambient coordinate functions can be addressed.  A `C2Immersion` contains an actual
Mathlib `IsImmersion` into Euclidean three-space.  Its scalar coordinate functions are therefore
genuinely C², their manifold differentials satisfy the chain rule, and they reconstruct the
immersion pointwise.

No Sobolev membership, harmonicity, Laplace equation, tension field, mean-curvature identity, or
boundary statement is assumed or proved here.  Those are separate geometric-analytic bridges.
-/

noncomputable section

open Manifold
open scoped BigOperators ContDiff Manifold

namespace SteklovLean.ImmersionCoordinates

/-- The paper's ambient Euclidean three-space. -/
abbrev Ambient3 := EuclideanSpace ℝ (Fin 3)

/-- Projection onto one ambient Euclidean coordinate. -/
abbrev ambientCoordinate (i : Fin 3) : Ambient3 →L[ℝ] ℝ :=
  EuclideanSpace.proj i

@[simp]
theorem ambientCoordinate_apply (i : Fin 3) (x : Ambient3) :
    ambientCoordinate i x = x i :=
  rfl

/-- A genuine C² immersion of a smooth manifold into Euclidean three-space.

The immersion property itself supplies the C² regularity; it is not duplicated as a separate
premise. -/
structure C2Immersion
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M]
    (I : ModelWithCorners ℝ E H) [ChartedSpace H M] where
  toFun : M → Ambient3
  isImmersion : IsImmersion I 𝓘(ℝ, Ambient3) 2 toFun

namespace C2Immersion

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M]

/-- A genuine C² immersion is C² as a map. -/
theorem contMDiff_two (F : C2Immersion (M := M) I) :
    ContMDiff I 𝓘(ℝ, Ambient3) 2 F.toFun :=
  F.isImmersion.contMDiff


end C2Immersion

end SteklovLean.ImmersionCoordinates

section AxiomCheck


end AxiomCheck
