module

public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import SteklovLean.ManifoldMeasure

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.MS
end SteklovLean.MS
namespace SteklovLean.Pointwise
end SteklovLean.Pointwise

@[expose] public section

/-!
# The open part of a chart target, and functions read in a chart

* `chartU`: the interior part of the target of an extended chart; there `fderivWithin (range I)` is
  the ordinary derivative.
* `chartRep`: a function on the manifold read in a chart and extended by zero, with its derivative on
  `chartU`.
-/

open MeasureTheory Set Filter Bundle
open scoped Topology ENNReal Manifold

noncomputable section

namespace SteklovLean.ClosableManifold

open SteklovLean SteklovLean.Pointwise SteklovLean.MS

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]


variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E) (rho : M → ℝ) (δ : ℝ)


/-- the open part of a chart target: where `fderivWithin (range I)` is an honest `fderiv` -/
def chartU (x₀ : M) : Set E := (extChartAt I x₀).target ∩ interior (range I)

set_option linter.unusedSectionVars false in
theorem chartU_subset_target (x₀ : M) : chartU I x₀ ⊆ (extChartAt I x₀).target :=
  inter_subset_left

set_option linter.unusedSectionVars false in
theorem isOpen_chartU (x₀ : M) : IsOpen (chartU I x₀) := by
  have hEq : chartU I x₀ = (I.symm ⁻¹' (chartAt H x₀).target) ∩ interior (range I) := by
    rw [chartU, extChartAt_target]
    ext y
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, interior_subset h2⟩, h2⟩
  rw [hEq]
  exact ((chartAt H x₀).open_target.preimage I.continuous_symm).inter isOpen_interior

set_option linter.unusedSectionVars false in
theorem range_mem_nhds_of_mem_chartU {x₀ : M} {y : E} (hy : y ∈ chartU I x₀) : range I ∈ 𝓝 y :=
  mem_interior_iff_mem_nhds.mp hy.2


/-- the coordinate representation of `g`, extended by zero off `chartU` -/
def chartRep (x₀ : M) (g : M → ℝ) : E → ℝ :=
  Set.indicator (chartU I x₀) (fun y ↦ g (chartPull I x₀ y))

set_option linter.unusedSectionVars false in
theorem chartRep_eq_of_mem (x₀ : M) (g : M → ℝ) {y : E} (hy : y ∈ chartU I x₀) :
    chartRep I x₀ g y = g ((extChartAt I x₀).symm y) := by
  rw [chartRep, Set.indicator_of_mem hy, chartPull_eqOn x₀ (chartU_subset_target I x₀ hy)]


set_option linter.unusedSectionVars false in
/-- on the open set `chartU` the extension is eventually equal to the honest composition -/
theorem chartRep_eventuallyEq (x₀ : M) (g : M → ℝ) {y : E} (hy : y ∈ chartU I x₀) :
    chartRep I x₀ g =ᶠ[𝓝 y] (g ∘ (extChartAt I x₀).symm) := by
  filter_upwards [(isOpen_chartU I x₀).mem_nhds hy] with z hz
  exact chartRep_eq_of_mem I x₀ g hz


set_option linter.unusedSectionVars false in
theorem fderiv_chartRep (x₀ : M) (g : M → ℝ) {y : E} (hy : y ∈ chartU I x₀) :
    fderiv ℝ (chartRep I x₀ g) y = fderiv ℝ (g ∘ (extChartAt I x₀).symm) y :=
  (chartRep_eventuallyEq I x₀ g hy).fderiv_eq


end SteklovLean.ClosableManifold

section AxiomCheck


end AxiomCheck
