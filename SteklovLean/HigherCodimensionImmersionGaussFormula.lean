module

public import SteklovLean.HigherCodimensionImmersionNormalProjection

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-!
This file is the version of the corresponding three-dimensional immersion module
for the ambient space `EuclideanSpace ℝ (Fin n)`; the proofs are the same.
-/

/-!
# Pointwise Gauss decomposition for an immersed surface

For a genuine C² immersion and an intrinsic vector field `Y`, this file differentiates the
actual ambient pushforward `p ↦ dFₚ(Yₚ)`.  Its tangential and normal orthogonal projections define
an extrinsic tangential derivative and a vector-valued second fundamental form.  The Gauss
decomposition and its projection, normality, orthogonality, and linearity statements then follow
from the genuine Hilbert-space projections constructed in `HigherCodimensionImmersionNormalProjection`.

This is deliberately not yet a Levi--Civita theorem.  We do not identify the extrinsic
tangential derivative with `inducedLeviConnection`, prove symmetry of the second fundamental
form, define or trace mean curvature, or assert minimality or coordinate harmonicity.
-/

noncomputable section

open Manifold
open scoped ContDiff Manifold RealInnerProductSpace

namespace SteklovLean.HigherCodimensionImmersionGaussFormula

variable {n : ℕ}

open HigherCodimensionImmersionCoordinates
open HigherCodimensionImmersionInducedMetric
open HigherCodimensionImmersionNormalProjection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M]

/-- The actual ambient pushforward of an intrinsic vector field. -/
def ambientPushforward (F : C2Immersion n (M := M) I)
    (Y : ∀ p : M, TangentSpace I p) : M → (AmbientN n) :=
  fun p ↦ ambientDifferential F p (Y p)

/-- The manifold differential of the ambient pushforward, canonically valued in `(AmbientN n)`.

As for Mathlib's `mvfderiv`, this expression is the genuine derivative when the displayed
ambient pushforward is manifold-differentiable at `p`; the theorem
`hasMFDerivAt_ambientPushforward` below records that semantic condition explicitly. -/
def ambientPushforwardDifferential (F : C2Immersion n (M := M) I)
    (Y : ∀ p : M, TangentSpace I p) (p : M) :
    TangentSpace I p →L[ℝ] (AmbientN n) :=
  mvfderiv I (ambientPushforward F Y) p


/-- The vector-valued second fundamental form with the second slot supplied by the field `Y`.

It is the normal part of the actual ambient derivative and is a continuous linear map in `X`.
No symmetry or bilinearity in a pointwise value `Y p` is claimed at this stage. -/
def secondFundamentalForm (F : C2Immersion n (M := M) I)
    (Y : ∀ p : M, TangentSpace I p) (p : M) :
    TangentSpace I p →L[ℝ] (AmbientN n) :=
  (normalComponent F p).comp (ambientPushforwardDifferential F Y p)


@[simp]
theorem secondFundamentalForm_add
    (F : C2Immersion n (M := M) I) (Y : ∀ p : M, TangentSpace I p)
    (p : M) (X Z : TangentSpace I p) :
    secondFundamentalForm F Y p (X + Z) =
      secondFundamentalForm F Y p X + secondFundamentalForm F Y p Z :=
  map_add _ _ _

@[simp]
theorem secondFundamentalForm_smul
    (F : C2Immersion n (M := M) I) (Y : ∀ p : M, TangentSpace I p)
    (p : M) (a : ℝ) (X : TangentSpace I p) :
    secondFundamentalForm F Y p (a • X) = a • secondFundamentalForm F Y p X :=
  map_smul _ _ _

end SteklovLean.HigherCodimensionImmersionGaussFormula

section AxiomCheck


end AxiomCheck
