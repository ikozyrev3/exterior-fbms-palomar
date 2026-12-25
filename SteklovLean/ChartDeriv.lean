module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.VectorBundle.FiniteDimensional

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean
end SteklovLean
namespace SteklovLean.RiemannianGradient
end SteklovLean.RiemannianGradient

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-!
# The differential, read in a chart

`SteklovLean.EuclideanClosable` proves the derivative closable in a vector space, and records the
route by which the manifold statement reduces to it.  The step that route needs, and this file
supplies, is the dictionary: **the differential of a function on a manifold is the Fréchet
derivative of its coordinate representation**, and the frame of `SteklovLean.RiemannianGradient` is
the chart frame of `SteklovLean.RiemannianVolume`, so at the centre of the chart the components of
`df` along that frame are plain partial derivatives.

None of this is deep — `mfderiv` is *defined* as a `fderivWithin` of the coordinate
representation — but the identifications have to be made explicitly, because the two sides live in
different worlds: `TangentSpace I x` with its Riemannian norm on one side, the model space `E` with
its own on the other.

## Main results

* `mvfderiv_eq_fderivWithin`, `mvfderiv_eq_fderiv` — the dictionary, with and without boundary.
* `frame_eq_chartFrame` — the trivialization frame is the chart frame.
* `mvfderiv_frame_center` — **at the centre of the chart the components of `df` along the frame
  are the partial derivatives of the coordinate representation**, which is exactly what
  `EuclideanClosable` consumes.
-/

open Bundle Set Module Filter
open scoped Topology Manifold ContDiff

noncomputable section

namespace SteklovLean.ChartDeriv

open SteklovLean SteklovLean.RiemannianGradient

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]

/-! ## 1. The dictionary -/

omit [IsManifold I 1 M] in
/-- **The differential is the derivative of the coordinate representation.** -/
theorem mvfderiv_eq_fderivWithin {f : M → ℝ} {x : M}
    (h : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) (w : TangentSpace I x) :
    mvfderiv I f x w
      = fderivWithin ℝ (f ∘ (extChartAt I x).symm) (range I) (extChartAt I x x) w := by
  have hw : writtenInExtChartAt I 𝓘(ℝ, ℝ) x f = f ∘ (extChartAt I x).symm := by
    funext y
    simp [writtenInExtChartAt, chartAt_self_eq]
  have hm : mfderiv I 𝓘(ℝ, ℝ) f x
      = fderivWithin ℝ (f ∘ (extChartAt I x).symm) (range I) (extChartAt I x x) := by
    rw [h.mfderiv, hw]
    rfl
  show ((NormedSpace.fromTangentSpace (f x)).toContinuousLinearMap
    ∘L (mfderiv I 𝓘(ℝ, ℝ) f x)) w = _
  rw [hm]
  rfl

omit [IsManifold I 1 M] in
/-- the same without boundary, where `fderivWithin` is an honest `fderiv` -/
theorem mvfderiv_eq_fderiv [I.Boundaryless] {f : M → ℝ} {x : M}
    (h : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) (w : TangentSpace I x) :
    mvfderiv I f x w = fderiv ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x x) w := by
  rw [mvfderiv_eq_fderivWithin I h w, I.range_eq_univ, fderivWithin_univ]

/-! ## 2. The frame of the trivialization is the chart frame -/

variable [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]


/-! ## 3. The components of `df` along the frame -/


end SteklovLean.ChartDeriv

section AxiomCheck


end AxiomCheck
