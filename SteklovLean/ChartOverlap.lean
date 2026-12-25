module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.MeasureTheory.Function.L2Space

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-!
# Change of variables on a chart overlap

## The reframing

One would think that defining a measure on a manifold chart by chart needs a change of
variables between the manifold and the model space, and Mathlib has no such theorem: every
Jacobian statement there is an *endomorphism* statement `{f : E → E}`.  That obstacle is
illusory.  A measure on a manifold is never compared with a measure on the model; the only
comparison ever needed is between the images of TWO charts, and a transition map
`ψ ∘ φ.symm` **is** an endomorphism of `E`, defined between two subsets of it.  So
`MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul` and
`MeasureTheory.map_withDensity_abs_det_fderiv_eq_addHaar` apply verbatim.

## What is genuinely new here, and what is not

Genuinely absent from Mathlib:

* `map_withDensity_comp` — `Measure.map f (ν.withDensity (g ∘ f)) = (Measure.map f ν).withDensity g`.
  Every Mathlib theorem mentioning both `withDensity` and `Measure.map` was enumerated; none
  is this commutation.  An upstream candidate in its own right.
* the cocycle change-of-variables theorem `map_withDensity_restrict_of_cocycle`, whose point
  is that Mathlib's Jacobian lemma has no *target density* — it computes the pushforward of
  `|det| · μ`, not of one weighted measure into another.

The remaining forms in §1 (lintegral, Bochner, set-level, `OpenPartialHomeomorph`) are
one-application repackagings of that theorem, kept because each is the shape some caller
wants — not because each is new.

§3 collects the manifold-side hypotheses **including manifolds with boundary and corners**,
where the overlap of two extended chart images
`U = ((extChartAt I x').symm ≫ extChartAt I x).source` is `open ∩ range I` and hence **not**
open.  That is precisely why every theorem in §1 is stated with `MeasurableSet U` rather than
`IsOpen U`.

## Scope: what this does NOT do

It does not construct a measure on any manifold.  What is established is *pairwise
compatibility* of the chart-wise weighted measures, which is necessary but not sufficient;
assembling them into a global measure is the separate gluing step of
`SteklovLean.MeasureGluing`.

§5 verifies non-vacuity on a genuine manifold with boundary carrying two distinct charts,
`M = Set.Icc (0:ℝ) 1`, with explicit densities and an overlap of strictly positive measure.

-/

open MeasureTheory MeasureTheory.Measure Set Filter Bundle
open scoped ENNReal NNReal Topology Manifold

noncomputable section

namespace SteklovLean

/-! ## 0. A general helper that is MISSING from Mathlib. -/

/-- Pushforward commutes with `withDensity` along a precomposition:
`Measure.map f (ν.withDensity (g ∘ f)) = (Measure.map f ν).withDensity g`.
Only `AEMeasurable f` is required.  This lemma does not exist in Mathlib. -/
theorem map_withDensity_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ν : Measure α} {f : α → β} (hf : AEMeasurable f ν) {g : β → ℝ≥0∞} (hg : Measurable g) :
    Measure.map f (ν.withDensity (g ∘ f)) = (Measure.map f ν).withDensity g := by
  have hf' : AEMeasurable f (ν.withDensity (g ∘ f)) :=
    hf.mono_ac (withDensity_absolutelyContinuous _ _)
  ext t ht
  have hpre : NullMeasurableSet (f ⁻¹' t) ν := hf.nullMeasurableSet_preimage ht
  have h1 : (Measure.map f (ν.withDensity (g ∘ f))) t = ∫⁻ x in f ⁻¹' t, g (f x) ∂ν := by
    rw [Measure.map_apply_of_aemeasurable hf' ht, withDensity_apply₀ _ hpre]
    rfl
  have h2 : ((Measure.map f ν).withDensity g) t = ∫⁻ x in f ⁻¹' t, g (f x) ∂ν := by
    rw [withDensity_apply _ ht, ← lintegral_indicator ht,
      lintegral_map' ((hg.indicator ht).aemeasurable) hf, ← lintegral_indicator₀ hpre]
    exact lintegral_congr fun x => (Set.indicator_comp_right f).symm
  rw [h1, h2]

/-! ## 1. Change of variables between two measurable pieces of the model space `E`. -/

section CoV

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]


/-- **Measure form.**  The pushforward along `f` of the weighted measure on `U` is the
weighted measure on `f '' U`.  This is the pairwise compatibility of two chart-wise
densities; it does not by itself produce a measure on a manifold — for that it must be fed
to the gluing constructor of `SteklovLean.MeasureGluing`. -/
theorem map_withDensity_restrict_of_cocycle (μ : Measure E) [μ.IsAddHaarMeasure]
    {U : Set E} {f : E → E} {f' : E → E →L[ℝ] E}
    (hU : MeasurableSet U) (hf' : ∀ x ∈ U, HasFDerivWithinAt f (f' x) U x) (hf : InjOn f U)
    {ρU ρV : E → ℝ≥0∞} (hρV : Measurable ρV)
    (hcoc : ∀ x ∈ U, ρU x = ENNReal.ofReal |(f' x).det| * ρV (f x)) :
    Measure.map f ((μ.withDensity ρU).restrict U) = (μ.withDensity ρV).restrict (f '' U) := by
  have hV : MeasurableSet (f '' U) := measurable_image_of_fderivWithin hU hf' hf
  rw [restrict_withDensity hU, restrict_withDensity hV]
  have hfae : AEMeasurable f (μ.restrict U) :=
    ContinuousOn.aemeasurable₀
      (fun x hx => (hf' x hx).differentiableWithinAt.continuousWithinAt) hU.nullMeasurableSet
  have hdet : AEMeasurable (fun x => ENNReal.ofReal |(f' x).det|) (μ.restrict U) :=
    aemeasurable_ofReal_abs_det_fderivWithin μ hU hf'
  have key : (μ.restrict U).withDensity ρU
      = ((μ.restrict U).withDensity fun x => ENNReal.ofReal |(f' x).det|).withDensity (ρV ∘ f) := by
    rw [← withDensity_mul₀ hdet (hρV.comp_aemeasurable hfae)]
    refine withDensity_congr_ae (ae_restrict_of_forall_mem hU fun x hx => ?_)
    simpa using hcoc x hx
  rw [key, map_withDensity_comp (hfae.mono_ac (withDensity_absolutelyContinuous _ _)) hρV,
    map_withDensity_abs_det_fderiv_eq_addHaar μ hU.nullMeasurableSet hf' hf]


end CoV

/-! ## 2. The cocycle for `Bundle.RiemannianMetric.density`.

`density_basis_change` is the cocycle rule in change-of-basis form; here it is repackaged in
terms of the determinant of the linear map carrying one frame to the other.

A caveat worth stating plainly, since it is the next real obstruction: this does **not** yet
supply the `hcoc` hypothesis of §1.  The determinant below is that of an automorphism of a
bundle fibre `Eb b`, whereas `hcoc` needs the determinant of `fderivWithin` of a chart
transition on the model space `E`.  Bridging the two requires expressing the density of a
chart-induced frame as a function on the model space, and Mathlib's `RiemannianMetric`
carries its regularity on the bundle with no lemma of that shape. -/

section Density

variable {B : Type*} {Eb : B → Type*} [∀ b, TopologicalSpace (Eb b)] [∀ b, AddCommGroup (Eb b)]
  [∀ b, Module ℝ (Eb b)] [Bundle.RiemannianBundle Eb] {n : Type*} [Fintype n] [DecidableEq n]
  {b : B}


end Density

/-! ## 3. The chart overlap as a subset of the model space, WITH boundary/corners.

For a manifold without boundary the overlap of two extended chart images is open.  With
boundary or corners it is only `open ∩ range I`, hence NOT open — which is exactly why the
theorems of §1 are stated with `MeasurableSet U` and not `IsOpen U`. -/

section ChartOverlap

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]

/-- The overlap of two extended chart images is `I.symm ⁻¹' (open set) ∩ range I`. -/
theorem ext_coord_change_source_eq (x x' : M) :
    ((extChartAt I x').symm.trans (extChartAt I x)).source
      = (↑I.symm ⁻¹' ((chartAt H x').symm.trans (chartAt H x)).source) ∩ Set.range I := by
  ext y
  simp only [PartialEquiv.trans_source, PartialEquiv.symm_source, extChartAt,
    OpenPartialHomeomorph.extend_target, OpenPartialHomeomorph.extend_source,
    OpenPartialHomeomorph.extend_coe_symm, Function.comp_apply, mem_inter_iff, mem_preimage,
    OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
  tauto

/-- The overlap of two extended chart images is a measurable subset of the model space,
even when the manifold has boundary or corners.  Discharges the `hU` hypothesis of §1. -/
theorem measurableSet_ext_coord_change_source [MeasurableSpace E] [OpensMeasurableSpace E]
    (x x' : M) : MeasurableSet ((extChartAt I x').symm.trans (extChartAt I x)).source := by
  rw [ext_coord_change_source_eq]
  exact (((chartAt H x').symm.trans (chartAt H x)).open_source.preimage
    I.continuous_symm).measurableSet.inter I.isClosed_range.measurableSet


/-- The transition map is injective on the overlap. -/
theorem injOn_ext_coord_change (x x' : M) :
    InjOn (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
      ((extChartAt I x').symm.trans (extChartAt I x)).source := by
  have h := ((extChartAt I x').symm.trans (extChartAt I x)).injOn
  rwa [PartialEquiv.coe_trans] at h

/-- The transition map has a derivative within the overlap at each of its points, `f'` being
the canonical `fderivWithin`.  Discharges the `hf'` hypothesis of §1 (with boundary). -/
theorem hasFDerivWithinAt_ext_coord_change {n : WithTop ℕ∞} [IsManifold I n M] (hn : n ≠ 0)
    (x x' : M) :
    ∀ y ∈ ((extChartAt I x').symm.trans (extChartAt I x)).source,
      HasFDerivWithinAt (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        (fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source y)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y := fun y hy =>
  (((contDiffOn_ext_coord_change (I := I) (n := n) x x').differentiableOn hn) y
    hy).hasFDerivWithinAt


section CompactJacobianMeasure

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}


end CompactJacobianMeasure


end ChartOverlap

/-! ## 3b. Applying a source weak identity to the transported test

The preceding section constructs a globally smooth compactly supported test on the source model
space.  It can therefore be inserted into a raw-Haar weak identity.  This is intentionally kept
as a source-side statement: the nonlinear chain rule needed to rewrite its derivative and move
the integral to the target has not been assumed. -/

section WeakTransitionTest

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I 1 M]
  [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
  {μ : Measure E} [μ.IsAddHaarMeasure]


end WeakTransitionTest

/-! ## 4. Capstone: two chart densities related by the cocycle define the same measure on the
overlap. -/

section Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] {n : WithTop ℕ∞} [IsManifold I n M]

/-- **Chart-overlap change of variables, manifolds with boundary and corners included.**

Let `x`, `x'` be two points of a `C^n` manifold (`n ≥ 1`) modelled on `(E, H)` with corners,
let `f = extChartAt I x ∘ (extChartAt I x').symm` be the transition map and `U` its natural
domain.  If two densities `ρU`, `ρV` on the model space are related on `U` by the Jacobian
cocycle, then the weighted measure carried by the chart at `x'` pushes forward, along the
transition map, exactly to the weighted measure carried by the chart at `x`.

This is the compatibility condition that a chart-by-chart definition of a measure must
satisfy; the definition itself is completed by `SteklovLean.MeasureGluing`. -/
theorem map_withDensity_ext_coord_change_of_cocycle (hn : n ≠ 0) (μ : Measure E)
    [μ.IsAddHaarMeasure] (x x' : M) {ρU ρV : E → ℝ≥0∞} (hρV : Measurable ρV)
    (hcoc : ∀ y ∈ ((extChartAt I x').symm.trans (extChartAt I x)).source,
      ρU y = ENNReal.ofReal
          |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source y).det|
        * ρV ((↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y)) :
    Measure.map (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((μ.withDensity ρU).restrict ((extChartAt I x').symm.trans (extChartAt I x)).source)
      = (μ.withDensity ρV).restrict
          ((extChartAt I x').symm.trans (extChartAt I x)).target := by
  have himg : (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) ''
      ((extChartAt I x').symm.trans (extChartAt I x)).source
      = ((extChartAt I x').symm.trans (extChartAt I x)).target := by
    rw [← PartialEquiv.coe_trans]
    exact ((extChartAt I x').symm.trans (extChartAt I x)).image_source_eq_target
  rw [← himg]
  exact map_withDensity_restrict_of_cocycle μ (measurableSet_ext_coord_change_source x x')
    (hasFDerivWithinAt_ext_coord_change (n := n) hn x x') (injOn_ext_coord_change x x')
    hρV hcoc


end Manifold

/-! ## 5. Non-vacuity on a manifold WITH boundary carrying two DISTINCT charts.

The instantiation is `M = Set.Icc (0:ℝ) 1`, whose atlas has two genuinely different charts
(`charts_ne`).  Everything is explicit: `ρV = 1`, `ρU` = the Jacobian factor, the cocycle
holding by `mul_one`.  The overlap and its image are shown to have strictly positive Lebesgue
measure, so `capstone_applied` is not an identity between null measures — `capstone_nondegenerate`
records that its two sides have positive total mass.

A remark on why this example and not the obvious one: `EuclideanHalfSpace m` charted on itself
looks like the natural test, but its atlas is a singleton, every transition map is the identity
and the densities are never instantiated — it verifies nothing. -/

section NonVacuity

open scoped Manifold

instance : Fact ((0:ℝ) < 1) := ⟨by norm_num⟩

abbrev MIcc := Set.Icc (0:ℝ) 1


variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]


/-! ### is the overlap merely non-empty, or does it have POSITIVE MEASURE? -/


/-! ### and the TARGET too, so the conclusion is an identity between two measures of
positive total mass -/


end NonVacuity

end SteklovLean

section AxiomCheck


end AxiomCheck
