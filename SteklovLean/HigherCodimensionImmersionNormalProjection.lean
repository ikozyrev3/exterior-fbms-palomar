module

public import SteklovLean.HigherCodimensionImmersionInducedMetric

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.HigherCodimensionImmersionDifferentialInjective
end SteklovLean.HigherCodimensionImmersionDifferentialInjective

@[expose] public section

/-!
This file is the version of the corresponding three-dimensional immersion module
for the ambient space `EuclideanSpace ℝ (Fin n)`; the proofs are the same.
-/

/-!
# Tangent and normal projections of an immersed surface

For a genuine C² immersion into Euclidean n-space, the image of the pointwise differential
is a finite-dimensional closed subspace.  This file constructs the actual Hilbert-space
orthogonal projections onto that tangent image and its orthogonal complement.  It also constructs
the inverse of the differential onto its range, so the ambient tangential projection has a
canonical lift back to the intrinsic tangent space.

This is pointwise linear geometry only.  It does not define a normal bundle, differentiate the
projections, construct the second fundamental form, or prove the Gauss formula.
-/

noncomputable section

open Manifold
open scoped ContDiff Manifold RealInnerProductSpace

namespace SteklovLean.HigherCodimensionImmersionNormalProjection

variable {n : ℕ}

open HigherCodimensionImmersionCoordinates
open HigherCodimensionImmersionInducedMetric
open HigherCodimensionImmersionDifferentialInjective

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M]

/-- The actual tangent plane in ambient Euclidean n-space: the range of the immersion
differential at `p`. -/
def tangentImage (F : C2Immersion n (M := M) I) (p : M) : Submodule ℝ (AmbientN n) :=
  LinearMap.range (ambientDifferential F p).toLinearMap


/-- The tangent image, with its inherited norm, is complete. -/
noncomputable instance tangentImageCompleteSpace (F : C2Immersion n (M := M) I) (p : M) :
    CompleteSpace (tangentImage F p) :=
  FiniteDimensional.complete ℝ (tangentImage F p)


/-- Orthogonal projection from ambient space onto the normal-subspace subtype. -/
def normalProjectionOnto (F : C2Immersion n (M := M) I) (p : M) :
    (AmbientN n) →L[ℝ] (tangentImage F p)ᗮ :=
  (tangentImage F p)ᗮ.orthogonalProjectionOnto

/-- The ambient-valued tangential component. -/
def tangentComponent (F : C2Immersion n (M := M) I) (p : M) : (AmbientN n) →L[ℝ] (AmbientN n) :=
  (tangentImage F p).starProjection

/-- The ambient-valued normal component. -/
def normalComponent (F : C2Immersion n (M := M) I) (p : M) : (AmbientN n) →L[ℝ] (AmbientN n) :=
  (tangentImage F p)ᗮ.starProjection

theorem tangentComponent_mem (F : C2Immersion n (M := M) I) (p : M) (z : (AmbientN n)) :
    tangentComponent F p z ∈ tangentImage F p :=
  Submodule.starProjection_apply_mem _ _


/-- Every ambient vector is the sum of its tangential and normal components. -/
theorem tangentComponent_add_normalComponent
    (F : C2Immersion n (M := M) I) (p : M) (z : (AmbientN n)) :
    tangentComponent F p z + normalComponent F p z = z :=
  Submodule.starProjection_add_starProjection_orthogonal (K := tangentImage F p) z


/-- A vector produced by the immersion differential has zero normal component. -/
theorem normalComponent_ambientDifferential
    (F : C2Immersion n (M := M) I) (p : M) (v : TangentSpace I p) :
    normalComponent F p (ambientDifferential F p v) = 0 := by
  apply Submodule.starProjection_orthogonal_apply_eq_zero
  exact LinearMap.mem_range_self (ambientDifferential F p).toLinearMap v


/-- The injective immersion differential, regarded as a continuous linear equivalence onto its
actual ambient range. -/
noncomputable local instance tangentSpaceT2Space (p : M) : T2Space (TangentSpace I p) :=
  inferInstanceAs (T2Space E)

noncomputable local instance tangentSpaceFiniteDimensional (p : M) :
    FiniteDimensional ℝ (TangentSpace I p) :=
  inferInstanceAs (FiniteDimensional ℝ E)


end SteklovLean.HigherCodimensionImmersionNormalProjection

section AxiomCheck


end AxiomCheck
