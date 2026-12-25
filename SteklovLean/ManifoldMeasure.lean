module

public import SteklovLean.ChartOverlap
public import SteklovLean.MeasureGluing

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
/-
# The capstone: gluing chart-local weighted measures into a measure on a manifold

## WHAT IS ACHIEVED

This file joins the two halves that already exist in `SteklovLean`:

* **Half A** (`SteklovLean.ChartOverlap`): two densities on the MODEL SPACE `E` related by the
  Jacobian cocycle on a chart overlap push forward to the same weighted measure — pairwise
  compatibility, entirely on the model space.
* **Half B** (`SteklovLean.MeasureGluing`): a family of LOCAL MEASURES ON `M` that agree on
  chart-source overlaps glues to a unique global measure on `M`.

The missing link was the *pullback of a chart-image measure to the manifold*.  It is supplied
here as `SteklovLean.chartPullback`, and the capstone

    SteklovLean.existsUnique_measure_of_cocycle

says: given a `C^n` manifold `M` (`n ≥ 1`, second countable, modelled on `(E, H)` **with corners
allowed**), a Haar measure `μ` on `E`, and a family of densities `ρ : M → E → ℝ≥0∞` satisfying the
Jacobian cocycle on every chart overlap, there is EXACTLY ONE measure on `M` whose restriction to
each chart source is the pullback of `μ.withDensity (ρ x)`.

## WHAT IS ASSUMED, AND WHAT DIFFERS FROM THE NAIVE FORM

Two adjustments to the target shape, both forced, both explained:

1. **"Pullback" means `Measure.map (extChartAt I x).symm`, not `Measure.comap (extChartAt I x)`.**
   `Measure.comap f` is a `dite` on `Function.Injective f ∧ …`, and returns the ZERO measure when
   that fails (`MeasureTheory.Measure.comap_undef`).  `⇑(extChartAt I x) : M → E` is a *total*
   function which is junk off `(extChartAt I x).source`, hence not globally injective, so the
   comap route collapses to `0`.  Mathlib offers no `PartialHomeomorph → MeasurableEmbedding`
   lemma to rescue it.  The `map`-route needs only `AEMeasurable` w.r.t. the SOURCE measure, and
   the source measure here is already restricted to `(extChartAt I x).target`, exactly where
   `(extChartAt I x).symm` is continuous.

2. **`[BorelSpace M]` is assumed**, strictly stronger than Half B's own `[OpensMeasurableSpace M]`.
   This is mathematically necessary, not a Mathlib artefact: every route from continuity to
   measurability of a map whose CODOMAIN is `M` (`ContinuousOn.aemeasurable`,
   `ContinuousOn.measurable_piecewise`, `Continuous.aemeasurable`, `measurable_of_isOpen`) needs
   the σ-algebra of `M` to be ≤ Borel, whereas `OpensMeasurableSpace` asserts Borel ≤ σ-algebra.
   Mathlib has no class for the `≤ borel` direction alone.  `[BorelSpace E]` and
   `[FiniteDimensional ℝ E]` are Half A's own hypotheses; `∀ x, Measurable (ρ x)` is demanded by
   `map_withDensity_ext_coord_change_of_cocycle`.  `H` needs no measurable structure at all.

Internally every proof pushes forward the globally measurable piecewise representative
`SteklovLean.chartPull` (continuous on the target, constant off it) so that
`Measure.restrict_map` and `Measure.restrict_restrict` fire; `Measure.map_congr` converts back to
the honest `(extChartAt I x).symm` in the final statements.

Manifolds WITH CORNERS are covered: nothing here uses `[I.Boundaryless]`, and every set involved
is handled as a `MeasurableSet` (`open-preimage ∩ range I`), never as an open set.

-/

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

open MeasureTheory Set Function
open scoped ENNReal

noncomputable section

namespace SteklovLean

/-! ## 0. Set-theoretic preliminaries on extended chart targets -/

section Sets

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M]

/-- With corners the extended chart target is `I.symm ⁻¹' (open) ∩ range I`, hence NOT open;
but it is measurable.  (`isOpen_extChartAt_target` exists in Mathlib but is gated on
`[I.Boundaryless]`, so it is unavailable here.)  This is the companion of
`SteklovLean.measurableSet_ext_coord_change_source`. -/
theorem measurableSet_extChartAt_target [MeasurableSpace E] [OpensMeasurableSpace E] (x : M) :
    MeasurableSet (extChartAt I x).target := by
  rw [extChartAt_target]
  exact ((chartAt H x).open_target.preimage I.continuous_symm).measurableSet.inter
    I.isClosed_range.measurableSet

theorem ext_coord_change_target_eq (x x' : M) :
    ((extChartAt I x').symm.trans (extChartAt I x)).target
      = (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (extChartAt I x').source := by
  simp [PartialEquiv.trans_target]

theorem ext_coord_change_source_eq' (x x' : M) :
    ((extChartAt I x').symm.trans (extChartAt I x)).source
      = (extChartAt I x').target ∩ (extChartAt I x').symm ⁻¹' (extChartAt I x).source := by
  simp [PartialEquiv.trans_source]

/-- **The hinge.**  The two chart overlaps, read in the two different charts, are exchanged by
swapping `source` and `target`.  This is what makes the `(x, x')` and `(x', x)` instances of
Step 1 below meet in the middle. -/
theorem ext_coord_change_source_eq_target (x x' : M) :
    ((extChartAt I x').symm.trans (extChartAt I x)).source
      = ((extChartAt I x).symm.trans (extChartAt I x')).target := by
  rw [ext_coord_change_source_eq', ext_coord_change_target_eq]

/-- Measurability of the overlap read in the *other* chart. -/
theorem measurableSet_ext_coord_change_target [MeasurableSpace E] [OpensMeasurableSpace E]
    (x x' : M) : MeasurableSet ((extChartAt I x').symm.trans (extChartAt I x)).target := by
  rw [← ext_coord_change_source_eq_target x' x]
  exact measurableSet_ext_coord_change_source (I := I) x' x

theorem ext_coord_change_target_subset (x x' : M) :
    ((extChartAt I x').symm.trans (extChartAt I x)).target ⊆ (extChartAt I x).target := by
  rw [ext_coord_change_target_eq]; exact inter_subset_left

end Sets

/-! ## 1. The chart pullback measure  (step (a))

`(extChartAt I x).symm` is only continuous on `(extChartAt I x).target`, so it is not globally
measurable.  We push forward instead its piecewise extension `chartPull I x`, which IS globally
measurable, and record that the two give the same pushforward of the restricted measure. -/

section Pull

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E] [TopologicalSpace H]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M]

open scoped Classical in
/-- The chart inverse, extended off the chart target by the constant `x`.  Unlike
`(extChartAt I x).symm` this is a globally `Measurable` function `E → M`. -/
def chartPull (I : ModelWithCorners ℝ E H) (x : M) : E → M :=
  (extChartAt I x).target.piecewise (extChartAt I x).symm (fun _ => x)

theorem measurable_chartPull (x : M) : Measurable (chartPull I x) := by
  classical
  exact (continuousOn_extChartAt_symm x).measurable_piecewise
    continuousOn_const (measurableSet_extChartAt_target x)

omit [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace M] [BorelSpace M] in
theorem chartPull_eqOn (x : M) :
    EqOn (chartPull I x) (extChartAt I x).symm (extChartAt I x).target := fun _ hy => by
  classical
  exact Set.piecewise_eq_of_mem _ _ _ hy


/-- **The chart pullback measure.**  Push the chart-local measure `ν` on the model space `E`,
restricted to the chart target, forward to the manifold along the chart inverse. -/
def chartPullback (I : ModelWithCorners ℝ E H) (x : M) (ν : Measure E) : Measure M :=
  Measure.map (chartPull I x) (ν.restrict (extChartAt I x).target)

omit [BorelSpace M] in
/-- The chart pullback is what it is meant to be: the pushforward along the honest chart
inverse `(extChartAt I x).symm`.  The piecewise representative is only a device to obtain
global measurability. -/
theorem chartPullback_eq (x : M) (ν : Measure E) :
    chartPullback I x ν
      = Measure.map (extChartAt I x).symm (ν.restrict (extChartAt I x).target) := by
  refine Measure.map_congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_extChartAt_target (I := I) x)] with y hy
  exact chartPull_eqOn x hy


/-- **Step 1 of the join.**  Restricting the chart pullback to a chart-source overlap lands
exactly on Half A's trans-target — the set on which Half A speaks. -/
theorem restrict_chartPullback (x x' : M) (ν : Measure E) :
    (chartPullback I x ν).restrict ((chartAt H x).source ∩ (chartAt H x').source)
      = Measure.map (extChartAt I x).symm
          (ν.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target) := by
  have hms : MeasurableSet ((chartAt H x).source ∩ (chartAt H x').source) :=
    ((chartAt H x).open_source.inter (chartAt H x').open_source).measurableSet
  have hpre : chartPull I x ⁻¹' ((chartAt H x).source ∩ (chartAt H x').source)
      ∩ (extChartAt I x).target
        = ((extChartAt I x').symm.trans (extChartAt I x)).target := by
    rw [ext_coord_change_target_eq]
    ext y
    constructor
    · rintro ⟨hy2, hy⟩
      have h1 : chartPull I x y = (extChartAt I x).symm y := chartPull_eqOn x hy
      rw [mem_preimage, h1] at hy2
      exact ⟨hy, by rw [mem_preimage, extChartAt_source]; exact hy2.2⟩
    · rintro ⟨hy, hy2⟩
      have h1 : chartPull I x y = (extChartAt I x).symm y := chartPull_eqOn x hy
      have h2 : (extChartAt I x).symm y ∈ (extChartAt I x).source :=
        (extChartAt I x).map_target hy
      rw [extChartAt_source] at h2
      rw [mem_preimage, extChartAt_source] at hy2
      exact ⟨by rw [mem_preimage, h1]; exact ⟨h2, hy2⟩, hy⟩
  rw [chartPullback, Measure.restrict_map (measurable_chartPull x) hms,
    Measure.restrict_restrict ((measurable_chartPull x) hms), hpre]
  refine Measure.map_congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_ext_coord_change_target (I := I) x x')] with y hy
  exact chartPull_eqOn x (ext_coord_change_target_subset x x' hy)

end Pull

/-! ## 2. Two chart pullbacks agree on the overlap  (step (b)) -/

section Compat

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] {n : WithTop ℕ∞} [IsManifold I n M]

/-- **Step 2 of the join.**  Half A's identity, pushed forward by the chart inverse, turns the
`x`-side pullback into the `x'`-side pullback. -/
theorem map_symm_comp_ext_coord_change (x x' : M) (ν ν' : Measure E)
    (hHalfA : Measure.map (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        (ν'.restrict ((extChartAt I x').symm.trans (extChartAt I x)).source)
      = ν.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target) :
    Measure.map (extChartAt I x).symm
        (ν.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target)
      = Measure.map (extChartAt I x').symm
          (ν'.restrict ((extChartAt I x').symm.trans (extChartAt I x)).source) := by
  have hmsS : MeasurableSet ((extChartAt I x').symm.trans (extChartAt I x)).source :=
    measurableSet_ext_coord_change_source x x'
  have hmsT : MeasurableSet ((extChartAt I x').symm.trans (extChartAt I x)).target :=
    measurableSet_ext_coord_change_target x x'
  -- continuity of the transition map needs only the charted-space structure, not smoothness
  have hsub : ((extChartAt I x').symm.trans (extChartAt I x)).source
      ⊆ (extChartAt I x').target := fun y hy => by
    rw [ext_coord_change_source_eq'] at hy; exact hy.1
  have hmaps : Set.MapsTo (extChartAt I x').symm
      ((extChartAt I x').symm.trans (extChartAt I x)).source (extChartAt I x).source :=
    fun y hy => by rw [ext_coord_change_source_eq'] at hy; exact hy.2
  have hf : AEMeasurable (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
      (ν'.restrict ((extChartAt I x').symm.trans (extChartAt I x)).source) :=
    ((continuousOn_extChartAt x).comp
      ((continuousOn_extChartAt_symm x').mono hsub) hmaps).aemeasurable hmsS
  have hg : AEMeasurable (extChartAt I x).symm
      (ν.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target) :=
    ((continuousOn_extChartAt_symm x).mono
      (ext_coord_change_target_subset x x')).aemeasurable hmsT
  rw [← hHalfA, AEMeasurable.map_map_of_aemeasurable (hHalfA ▸ hg) hf]
  refine Measure.map_congr ?_
  filter_upwards [ae_restrict_mem hmsS] with y hy
  have hy' : (extChartAt I x').symm y ∈ (extChartAt I x).source := by
    rw [ext_coord_change_source_eq'] at hy; exact hy.2
  exact (extChartAt I x).left_inv hy'

variable [FiniteDimensional ℝ E]

/-- The Jacobian cocycle, for a whole family of densities, in exactly the form Half A consumes:
the density in the `x'`-chart on the left, the density in the `x`-chart on the right, with `y`
ranging over the trans-SOURCE, which lives in `x'`-coordinates. -/
def CocycleFamily (I : ModelWithCorners ℝ E H) (ρ : M → E → ℝ≥0∞) : Prop :=
  ∀ x x' : M, ∀ y ∈ ((extChartAt I x').symm.trans (extChartAt I x)).source,
    ρ x' y = ENNReal.ofReal
        |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source y).det|
      * ρ x ((↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y)

omit [MeasurableSpace M] [BorelSpace M] in
/-- Half A, applied to a cocycle family. -/
theorem halfA_of_family (hn : n ≠ 0) (μ : Measure E) [μ.IsAddHaarMeasure] {ρ : M → E → ℝ≥0∞}
    (hρ : ∀ x, Measurable (ρ x)) (hcoc : CocycleFamily (M := M) I ρ) (x x' : M) :
    Measure.map (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((μ.withDensity (ρ x')).restrict
          ((extChartAt I x').symm.trans (extChartAt I x)).source)
      = (μ.withDensity (ρ x)).restrict
          ((extChartAt I x').symm.trans (extChartAt I x)).target :=
  map_withDensity_ext_coord_change_of_cocycle (n := n) hn μ x x' (hρ x) (hcoc x x')

/-- **Step (b): the two chart pullbacks agree on the chart-source overlap.**

This is the compatibility hypothesis that Half B (`Measure.existsUnique_of_chartAt`) consumes,
and the whole content of the join: Half A speaks only on the model space `E`, Half B only on the
manifold `M`, and this is the bridge. -/
theorem chartPullback_compat (hn : n ≠ 0) (μ : Measure E) [μ.IsAddHaarMeasure]
    {ρ : M → E → ℝ≥0∞} (hρ : ∀ x, Measurable (ρ x)) (hcoc : CocycleFamily (M := M) I ρ)
    (x x' : M) :
    (chartPullback I x (μ.withDensity (ρ x))).restrict
        ((chartAt H x).source ∩ (chartAt H x').source)
      = (chartPullback I x' (μ.withDensity (ρ x'))).restrict
        ((chartAt H x).source ∩ (chartAt H x').source) := by
  -- LHS: Step 1 at `(x, x')`.
  rw [restrict_chartPullback x x']
  -- RHS: Step 1 at `(x', x)`, after commuting the intersection, then the hinge.
  rw [inter_comm, restrict_chartPullback x' x, ← ext_coord_change_source_eq_target x x']
  -- The two now differ exactly by Step 2, fed with Half A.
  exact map_symm_comp_ext_coord_change x x' _ _
    (halfA_of_family (n := n) hn μ hρ hcoc x x')

end Compat

/-! ## 3. The capstone  (step (c)) -/

section Capstone

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] {n : WithTop ℕ∞} [IsManifold I n M]

/-- **CAPSTONE.  A cocycle family of densities on the model space defines a unique measure on
the manifold.**

Let `M` be a second-countable `C^n` manifold, `n ≥ 1`, modelled on `(E, H)` **with corners
allowed**, let `μ` be a Haar measure on `E`, and let `ρ : M → E → ℝ≥0∞` be a family of
measurable densities — one per chart — satisfying the Jacobian cocycle on every chart overlap.
Then there is EXACTLY ONE measure `ν` on `M` whose restriction to each chart source is the
pullback, along that chart, of `μ.withDensity (ρ x)`.

"Pullback" is `Measure.map (extChartAt I x).symm` applied to the restriction to
`(extChartAt I x).target` — see the file header for why `Measure.comap` cannot be used.

This is the general construction of a measure on a manifold from a coordinate density, with no
boundarylessness assumption.  It is *not* yet the Riemannian volume measure: producing a
`CocycleFamily` from a metric requires expressing `√(det g)` of a chart-induced frame as a
function on the model space, and that bridge is the obstruction recorded in
`SteklovLean.ChartOverlap` §2 — Mathlib's `RiemannianMetric` carries its regularity on the
bundle and has no lemma of that shape. -/
theorem existsUnique_measure_of_cocycle (hn : n ≠ 0) (μ : Measure E) [μ.IsAddHaarMeasure]
    (ρ : M → E → ℝ≥0∞) (hρ : ∀ x, Measurable (ρ x)) (hcoc : CocycleFamily (M := M) I ρ) :
    ∃! ν : Measure M, ∀ x : M,
      ν.restrict (chartAt H x).source
        = (Measure.map (extChartAt I x).symm
            ((μ.withDensity (ρ x)).restrict (extChartAt I x).target)).restrict
          (chartAt H x).source := by
  have h := MeasureTheory.Measure.existsUnique_of_chartAt
    (μ := fun x : M => chartPullback I x (μ.withDensity (ρ x)))
    (fun x x' => chartPullback_compat (n := n) hn μ hρ hcoc x x')
  simpa only [chartPullback_eq] using h


end Capstone

end SteklovLean

/-! ## 4. Non-vacuity on a manifold WITH boundary and two DISTINCT charts

The obvious witnesses prove nothing: the zero density is degenerate, and `E` with the identity
model has `chartAt E x` equal to the identity chart for EVERY `x`, so no transition map is ever
non-trivial and the cocycle hypothesis is never exercised.

Below the capstone is instantiated instead on `M = Set.Icc (0:ℝ) 1`, modelled on `EuclideanHalfSpace 1`
with corners, whose atlas has two distinct charts (`SteklovLean.charts_ne`), with the CONSTANT
density `1` — and the resulting measure is shown to be NONZERO. -/

open scoped Manifold

namespace RefIcc


/-! ## determinants -/


/-! ## the transition map on the overlap -/


/-! ## step 4: the constant density 1 IS a cocycle family on the Icc manifold -/


/-! ## step 5: is the measure it produces actually NONZERO? -/


/-! ## step 6: with the ZERO density the unique measure is ZERO — so the conclusion really
does depend on `ρ`, and is not an identity that any measure satisfies. -/


/-! ## step 7: IS THE COCYCLE HYPOTHESIS LOAD-BEARING?

If the `∃!` conclusion held for an arbitrary family `ρ`, the theorem would be worthless.  It
does not: below is an explicit NON-cocycle family on `Icc 0 1` (density `1` in the left chart,
density `0` in the right chart) for which NO measure at all satisfies the conclusion. -/


/-! ## step 8: the chart pullback is already supported on the chart source, so the extra
`.restrict (chartAt H x).source` on the right-hand side of the capstone is NOT a weakening —
the statement really is "restriction to the chart source = the pullback". -/


end RefIcc


section AxiomCheck


end AxiomCheck
