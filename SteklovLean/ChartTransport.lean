module

public import SteklovLean.SobolevObstruction

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-!
# The Riemannian measure, read in a chart

`SteklovLean.ChartDeriv` carries the *differential* of a function on a manifold into a chart.  This
file carries the *measure*, which is the other half of the transport that
`SteklovLean.EuclideanClosable` needs: an `L²` bound on the manifold has to become an `L²` bound
on a compact subset of the chart target, with respect to Lebesgue.

Two steps.  First a change of variables: the integral of a function over a chart source against the
Riemannian measure is the integral of its coordinate representation against `√det g · μ`.  The
proof goes through `SteklovLean.chartPull`, the globally measurable representative of the chart
inverse — `Measure.map` of a merely locally measurable map is junk, and that is the whole reason
`chartPull` exists.  Then a lower bound: on a compact subset of the chart target the density is
bounded below by a positive constant, because it is continuous and strictly positive there.

Together they give the comparison the reduction consumes: `‖·‖_{L²(K, μ)}` is controlled by
`‖·‖_{L²(M, dV)}`.

## Main results

* `lintegral_riemannianMeasure_chart` — the change of variables.
* `exists_pos_density_on_compact` — the density is bounded below on a compact subset of the target.
* `lintegral_chart_le` — the comparison.
* `lintegral_chart_le_weighted` — the same for the *weighted* measure of the Sobolev norm.  Note
  where the weight is tested: on the **compact** piece `K`, never on the chart source, which is not
  compact and on which a continuous positive weight need not be bounded below at all.  Demanding
  the latter is an unsatisfiable hypothesis, and this file carried one once.
* `lintegral_chart_le_univ` — the same against an integral over all of `M`, which is the form an
  application meets and the one used below.
* `exists_bound_density_on_compact`, `lintegral_le_chart` — §5, the **reverse** comparison: a
  manifold integral bounded *above* by a chart integral, which is what approximating on the
  manifold needs.
-/

open MeasureTheory Set Filter Bundle
open scoped Topology ENNReal Manifold

noncomputable section

namespace SteklovLean.ChartTransport

open SteklovLean SteklovLean.Pointwise

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)

/-! ## 1. The change of variables -/

/-- **The Riemannian measure, read in a chart.**  Integrating over a chart source against `dV` is
integrating the coordinate representation against `√det g · μ`. -/
theorem lintegral_riemannianMeasure_chart (x : M) {F : M → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z in (chartAt H x).source, F z ∂(riemannianMeasure (M := M) I μ b)
      = ∫⁻ y in (extChartAt I x).target,
          F ((extChartAt I x).symm y) * riemannianChartDensity I b x y ∂μ := by
  have hS : MeasurableSet ((chartAt H x).source) := (chartAt H x).open_source.measurableSet
  have hT : MeasurableSet ((extChartAt I x).target) := measurableSet_extChartAt_target (I := I) x
  have hρ : Measurable (riemannianChartDensity I b x) := measurable_riemannianChartDensity I b x
  have hG : Measurable (fun y : E ↦ ((chartAt H x).source.indicator F) (chartPull I x y)) :=
    (hF.indicator hS).comp (measurable_chartPull x)
  -- pass to the chart pullback, whose defining map is globally measurable
  have hmap : (riemannianMeasure (M := M) I μ b).restrict (chartAt H x).source
      = (chartPullback I x (μ.withDensity (riemannianChartDensity I b x))).restrict
          (chartAt H x).source := by
    rw [chartPullback_eq]
    exact riemannianMeasure_restrict I μ b x
  rw [show ∫⁻ z in (chartAt H x).source, F z ∂(riemannianMeasure (M := M) I μ b)
      = ∫⁻ z, F z ∂((riemannianMeasure (M := M) I μ b).restrict (chartAt H x).source) from rfl,
    hmap, ← lintegral_indicator hS, chartPullback,
    lintegral_map (hF.indicator hS) (measurable_chartPull x), restrict_withDensity hT,
    lintegral_withDensity_eq_lintegral_mul _ hρ hG]
  -- on the target the representative is the chart inverse, and lands in the source
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem hT] with y hy
  have h1 : chartPull I x y = (extChartAt I x).symm y := chartPull_eqOn x hy
  have h2 : (extChartAt I x).symm y ∈ (chartAt H x).source := by
    have := (extChartAt I x).map_target hy
    rwa [extChartAt_source] at this
  show riemannianChartDensity I b x y * ((chartAt H x).source.indicator F) (chartPull I x y)
      = F ((extChartAt I x).symm y) * riemannianChartDensity I b x y
  rw [h1, indicator_of_mem h2, mul_comm]

/-! ## 2. The density is bounded below on a compact -/

/-! ## 2. The weighted chart-side measure -/

/- A chart-local weighted slot is a measure on the model space, not the global weighted
   Riemannian measure on `M`.  The chart density is already extended by zero off the target, so
   the piecewise measurable representative `chartPull` may be used in the weight without adding a
   false contribution outside the honest chart. -/


/-! ## 3. The comparison -/


/-! ## 4. The weighted measure

The Sobolev norms integrate against `dV` multiplied by a power of the weight.  A weight bounded
below on the chart source costs one more constant and nothing else. -/


/-! ## 5. The reverse comparison

Everything above bounds a chart integral *below* by a manifold integral, which is what a
convergence hypothesis needs.  Approximating on the manifold needs the opposite: a manifold
integral bounded *above* by a chart integral.  The density is continuous and strictly positive, so
on a compact it is bounded on both sides, and the second bound costs no more than the first. -/


end SteklovLean.ChartTransport

section AxiomCheck


end AxiomCheck
