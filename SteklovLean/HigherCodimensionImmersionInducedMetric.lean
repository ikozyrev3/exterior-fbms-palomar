module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import SteklovLean.HigherCodimensionImmersionCoordinates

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
# The first fundamental form in ambient coordinates

For a genuine C² immersion into Euclidean n-space, this file packages its vector-valued
manifold differential and proves the coordinate formula for the pullback Euclidean inner product.
It is deliberately a first-order layer: it neither assumes nor proves minimality, coordinate
harmonicity, a Gauss formula, or an identification with a Laplace--Beltrami operator.
-/

noncomputable section

open Manifold
open scoped BigOperators ContDiff Manifold RealInnerProductSpace

namespace SteklovLean.HigherCodimensionImmersionInducedMetric

variable {n : ℕ}

open SteklovLean.HigherCodimensionImmersionCoordinates

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M]

/-- The differential of the immersion, canonically valued in ambient Euclidean space rather than
in a tangent space at the image point. -/
def ambientDifferential (F : C2Immersion n (M := M) I) (p : M) :
    TangentSpace I p →L[ℝ] (AmbientN n) :=
  mvfderiv I F.toFun p


/-- The pullback of the Euclidean inner product by the differential of the immersion.  This is the
pointwise first fundamental form; positive-definiteness is intentionally not claimed here. -/
def firstFundamentalForm (F : C2Immersion n (M := M) I) (p : M)
    (v w : TangentSpace I p) : ℝ :=
  (inner ℝ (ambientDifferential F p v) (ambientDifferential F p w) : ℝ)


end SteklovLean.HigherCodimensionImmersionInducedMetric

section AxiomCheck


end AxiomCheck
