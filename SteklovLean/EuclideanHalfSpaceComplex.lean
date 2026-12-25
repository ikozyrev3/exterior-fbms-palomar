module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Geometry.Manifold.Instances.Real

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

open Complex InnerProductSpace Metric Set WithLp
open scoped Manifold

noncomputable section

namespace SteklovLean.EuclideanHalfSpaceComplex

/-!
# The Euclidean half-space model as the complex upper half-plane

This module fixes an explicit oriented coordinate convention for the two-dimensional
Euclidean half-space used by the manifold-with-boundary API.  Coordinate `0`, the inward normal
coordinate in `EuclideanHalfSpace 2`, is sent to the imaginary coordinate; coordinate `1` is sent
to the real coordinate.  Thus the inward unit normal is sent to `I` and the outward unit normal is
sent to `-I`.

The final theorem is a direct consumer of `FlatOddReflection` for a function written in this
explicit half-space model.  It does not identify a surface chart Laplacian, trace, or conormal with
the flat data below; those geometric and analytic transport statements remain separate bridges.
-/

/-- The oriented ambient linear isometry
`(normal coordinate, tangential coordinate) ↦ tangential + normal * I`. -/
def ambientToComplex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap 0 1)).trans
    Complex.orthonormalBasisOneI.repr.symm

/-- Exact coordinate formula for the chosen orientation. -/
theorem ambientToComplex_apply (x : EuclideanSpace ℝ (Fin 2)) :
    ambientToComplex x = (x 1 : ℂ) + (x 0 : ℂ) * I := by
  simp [ambientToComplex, LinearIsometryEquiv.trans_apply,
    Complex.orthonormalBasisOneI_repr_symm_apply,
    LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']

@[simp] theorem ambientToComplex_re (x : EuclideanSpace ℝ (Fin 2)) :
    (ambientToComplex x).re = x 1 := by
  simp [ambientToComplex_apply]

@[simp] theorem ambientToComplex_im (x : EuclideanSpace ℝ (Fin 2)) :
    (ambientToComplex x).im = x 0 := by
  simp [ambientToComplex_apply]


/-- The interior of the ambient model range is exactly the open upper half-plane. -/
theorem mem_modelInterior_iff_im_pos (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ interior (range (𝓡∂ 2)) ↔ 0 < (ambientToComplex x).im := by
  rw [interior_range_modelWithCornersEuclideanHalfSpace]
  simp


end SteklovLean.EuclideanHalfSpaceComplex

section AxiomCheck


end AxiomCheck
