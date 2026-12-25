module

public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import SteklovLean.ManifoldMeasure
public import SteklovLean.RiemannianDensity

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-!
# The Riemannian volume measure, via the tangent bundle's own coordinate change

This closes the last link of the chain begun in `SteklovLean.RiemannianDensity`: a Riemannian
metric on the tangent bundle produces a family of chart densities satisfying the Jacobian
cocycle, and `SteklovLean.ManifoldMeasure` then turns that family into a measure.

The construction goes through `tangentCoordChange`, the coordinate change of
`tangentBundleCore`, and the cocycle is deduced from `tangentCoordChange_comp` — the bundle's
own cocycle — together with the bilinear congruence `det (Cᵀ G C) = (det C)² det G`.
**No chain rule is used anywhere**; the only analytic input is that Mathlib's coordinate change
composes, and a bridge identifying it with the `fderivWithin` appearing in `CocycleFamily`.

## The design decision that makes it work

`TangentSpace I p` is definitionally `E`, but the identification is the frame of the chart
**at p**, not at `x` — so a coordinate change is unavoidable. The resolution is to record the
frame as an endomorphism of the model space,

  `chartFrame I x p : E →L[ℝ] E := tangentCoordChange I x p p`

rather than as a map into `TangentSpace I p`. Everything then happens on `E`, where
`Module.Basis` and `toMatrix` apply without fighting the fibre identification.

## Scope, stated precisely

The measure produced is the Riemannian volume measure **up to one normalisation constant**: the
statement is parameterised by a Haar measure `μ` on `E` and a basis `b` of `E`, with no
compatibility imposed between them, so replacing `μ` by `c • μ` or rescaling `b` rescales the
result. The `∃!` is exact; only the name would be loose without this remark. Taking
`μ := b.addHaar` fixes the constant.

The existence of a metric is *not* proved and cannot be from Mathlib as it stands: nothing there
builds one on a paracompact manifold by partition of unity, so `RiemannianBundle` stays a
hypothesis.

## Main results

* `riemannianChartDensity` — `√det g` at the model point `y`, read in the frame the chart at
  `x` induces, together with `riemannianChartDensity_pos` and its measurability.
* `cocycleFamily_riemannianChartDensity` — **the cocycle**, proved rather than assumed.
* `existsUnique_riemannianMeasure` — exactly one measure on `M` restricting in each chart to
  `√det g · μ`.

## Non-vacuity

Section 6 is not decoration. Mathlib's only `RiemannianBundle` instance for a tangent bundle is
on an inner product space charted on **itself** — a singleton atlas, where every transition map
is the identity and the cocycle is never exercised, which is exactly the degenerate witness this
project has repeatedly had to reject. So the instances are built here by hand on
`M = Set.Icc (0:ℝ) 1`, a manifold with corners whose atlas has two provably distinct charts, and
the headline theorem is fired there. The density is checked to be the right one: `g ↦ c • g`
scales it by `c^(n/2)`.

One residual gap, honestly: every compiled witness is one-dimensional, where the only chart
transition is a reflection and `|det J| = 1`. The general algebra holds in any finite dimension,
but no example yet exercises the Jacobian factor at a value other than `1`.
-/

open scoped Manifold Topology Bundle ENNReal
open Bundle Set MeasureTheory

noncomputable section

namespace SteklovLean

/-! ## 0.  Pure linear algebra: a bilinear form pulled back along an endomorphism -/

section Algebra

variable {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι] [DecidableEq ι]

/-- Congruence: pulling a bilinear form back along `f` multiplies the determinant of its
matrix by `(det f)²`. -/
theorem det_toMatrix_bilin_comp (b : Module.Basis ι ℝ E) (B : LinearMap.BilinForm ℝ E)
    (f : E →ₗ[ℝ] E) :
    (LinearMap.BilinForm.toMatrix b (B.comp f f)).det
      = LinearMap.det f ^ 2 * (LinearMap.BilinForm.toMatrix b B).det := by
  rw [LinearMap.BilinForm.toMatrix_comp b b B f f, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, LinearMap.det_toMatrix]
  ring

/-- The square-root version: `√det` transforms by `|det f|`.  This is the scalar identity that
becomes the Jacobian cocycle. -/
theorem sqrt_det_toMatrix_bilin_comp (b : Module.Basis ι ℝ E) (B : LinearMap.BilinForm ℝ E)
    (f : E →ₗ[ℝ] E) :
    Real.sqrt (LinearMap.BilinForm.toMatrix b (B.comp f f)).det
      = |LinearMap.det f| * Real.sqrt (LinearMap.BilinForm.toMatrix b B).det := by
  rw [det_toMatrix_bilin_comp b B f, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

end Algebra

/-! ## 1.  The chart frame, from the bundle's coordinate change -/

section Frame

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]

/-- **The chart frame.**  `chartFrame I x p` is the linear identification of the model space `E`
with the tangent space at `p` determined by the chart at `x`.  It is *by definition* the
coordinate change of `tangentBundleCore` from the chart at `x` to the chart at `p`, and its
codomain `TangentSpace I p` is definitionally `E`, so it is recorded as an endomorphism of `E` —
which makes every statement below free of dependent types. -/
def chartFrame (x p : M) : E →L[ℝ] E := tangentCoordChange I x p p


/-- The same map, with its codomain recorded as the fibre `TangentSpace I p` rather than as `E`.
The two are definitionally equal; the fibre spelling is what carries the `Inner ℝ` instance. -/
def chartFrameFib (x p : M) (v : E) : TangentSpace I p := chartFrame I x p v


/-- The chart at `p` induces the tautological identification at `p`. -/
theorem chartFrame_center (p : M) : chartFrame I p p = ContinuousLinearMap.id ℝ E := by
  ext v
  exact tangentCoordChange_self (I := I) (x := p) (z := p) (v := v) (mem_extChartAt_source p)

/-- **THE BUNDLE COCYCLE, in frame form.**  Passing from the chart at `x'` to the chart at `x`
composes the frame with the transition differential.  This is `tangentCoordChange_comp`, i.e.
the cocycle identity of `tangentBundleCore`, and nothing else. -/
theorem chartFrame_comp {x x' p : M} (hx : p ∈ (extChartAt I x).source)
    (hx' : p ∈ (extChartAt I x').source) :
    chartFrame I x' p = (chartFrame I x p).comp (tangentCoordChange I x' x p) := by
  ext v
  exact (tangentCoordChange_comp (I := I) (w := x') (x := x) (y := p) (z := p) (v := v)
    ⟨⟨hx', hx⟩, mem_extChartAt_source p⟩).symm

set_option backward.isDefEq.respectTransparency false in
/-- The chart frame is the inverse trivialisation of the tangent bundle.  (Only used to get
continuity for free.) -/
theorem chartFrame_eq_symmL {x p : M} (hp : p ∈ (chartAt H x).source) :
    (chartFrame I x p : E →L[ℝ] TangentSpace I p)
      = Trivialization.symmL ℝ (trivializationAt E (TangentSpace I) x) p :=
  (VectorBundleCore.trivializationAt_symmL (Z := tangentBundleCore I M) (R := ℝ) hp).symm

set_option backward.isDefEq.respectTransparency false in
theorem mk_chartFrame_eq_symm {x p : M} (hp : p ∈ (chartAt H x).source) (v : E) :
    (⟨p, chartFrameFib I x p v⟩ : TotalSpace E (TangentSpace I))
      = TotalSpace.mk' E p ((trivializationAt E (TangentSpace I) x).symm p v) := by
  have hbase : p ∈ (trivializationAt E (TangentSpace I) x).baseSet := hp
  have h1 : chartFrameFib I x p v
      = Trivialization.symmL ℝ (trivializationAt E (TangentSpace I) x) p v :=
    DFunLike.congr_fun (chartFrame_eq_symmL I hp) v
  rw [h1, Trivialization.symmL_apply _ hbase]

/-- Consequently the chart frame field, read as a section of the tangent bundle over the chart
target, is continuous: in the trivialisation at `x` it is the CONSTANT section. -/
theorem continuousOn_mk_chartFrame (x : M) (v : E) :
    ContinuousOn
      (fun y : E ↦ (⟨(extChartAt I x).symm y, chartFrameFib I x ((extChartAt I x).symm y) v⟩ :
        TotalSpace E (TangentSpace I)))
      (extChartAt I x).target := by
  set e := trivializationAt E (TangentSpace I) x with he
  have hmaps : MapsTo (fun y : E ↦ (((extChartAt I x).symm y : M), v))
      (extChartAt I x).target (e.baseSet ×ˢ (univ : Set E)) := by
    intro y hy
    refine ⟨?_, mem_univ _⟩
    have := (extChartAt I x).map_target hy
    rwa [extChartAt_source] at this
  refine ContinuousOn.congr ?_ (fun y hy ↦ mk_chartFrame_eq_symm I ?_ v)
  · exact e.continuousOn_symm.comp
      ((continuousOn_extChartAt_symm x).prodMk continuousOn_const) hmaps
  · have := (extChartAt I x).map_target hy
    rwa [extChartAt_source] at this


end Frame

/-! ## 2.  The metric read in the chart frame -/

section Metric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]

/-- The fibre metric at `p`, read as a bilinear form on the model space (legitimate because
`TangentSpace I p` is definitionally `E`). -/
def metricOn (p : M) : LinearMap.BilinForm ℝ E :=
  (RiemannianBundle.g (E := fun z : M ↦ TangentSpace I z)).bilinForm p


/-- **The metric in the chart-`x` frame at `p`**: the pullback of the fibre metric along
`chartFrame I x p`. -/
def chartMetric (x p : M) : LinearMap.BilinForm ℝ E :=
  (metricOn I p).comp (chartFrame I x p).toLinearMap (chartFrame I x p).toLinearMap


/-- **THE COCYCLE, in bilinear-form form.**  The metric read in the chart at `x'` is the metric
read in the chart at `x`, pulled back along the transition differential. -/
theorem chartMetric_comp {x x' p : M} (hx : p ∈ (extChartAt I x).source)
    (hx' : p ∈ (extChartAt I x').source) :
    chartMetric I x' p
      = (chartMetric I x p).comp (tangentCoordChange I x' x p).toLinearMap
          (tangentCoordChange I x' x p).toLinearMap := by
  have hF : (chartFrame I x' p).toLinearMap
      = (chartFrame I x p).toLinearMap ∘ₗ (tangentCoordChange I x' x p).toLinearMap := by
    rw [chartFrame_comp I hx hx']; rfl
  rw [chartMetric, chartMetric, LinearMap.BilinForm.comp_comp, hF]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Gram matrix of the metric in the chart-`x` frame at `p`, in the model basis `b`. -/
def chartGram (b : Module.Basis ι ℝ E) (x p : M) : Matrix ι ι ℝ :=
  LinearMap.BilinForm.toMatrix b (chartMetric I x p)

theorem chartGram_apply (b : Module.Basis ι ℝ E) (x p : M) (i j : ι) :
    chartGram I b x p i j
      = inner ℝ (chartFrameFib I x p (b i)) (chartFrameFib I x p (b j)) :=
  LinearMap.BilinForm.toMatrix_apply b _ i j


variable [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]

theorem continuousOn_chartGram_entry (x : M) (v w : E) :
    ContinuousOn (fun y : E ↦
        inner ℝ (chartFrameFib I x ((extChartAt I x).symm y) v)
          (chartFrameFib I x ((extChartAt I x).symm y) w))
      (extChartAt I x).target :=
  ContinuousOn.inner_bundle (continuousOn_mk_chartFrame I x v) (continuousOn_mk_chartFrame I x w)

theorem continuousOn_chartGram (b : Module.Basis ι ℝ E) (x : M) :
    ContinuousOn (fun y : E ↦ chartGram I b x ((extChartAt I x).symm y))
      (extChartAt I x).target := by
  have key : (fun y : E ↦ chartGram I b x ((extChartAt I x).symm y))
      = fun y : E ↦ Matrix.of fun i j ↦
          inner ℝ (chartFrameFib I x ((extChartAt I x).symm y) (b i))
            (chartFrameFib I x ((extChartAt I x).symm y) (b j)) := by
    ext y i j
    exact chartGram_apply I b x _ i j
  rw [key, continuousOn_iff_continuous_domRestrict]
  refine continuous_matrix fun i j ↦ ?_
  have h := continuousOn_chartGram_entry I x (b i) (b j)
  rw [continuousOn_iff_continuous_domRestrict] at h
  exact h

theorem continuousOn_sqrt_det_chartGram (b : Module.Basis ι ℝ E) (x : M) :
    ContinuousOn (fun y : E ↦ Real.sqrt (chartGram I b x ((extChartAt I x).symm y)).det)
      (extChartAt I x).target :=
  (Real.continuous_sqrt.comp (Continuous.matrix_det continuous_id)).comp_continuousOn
    (continuousOn_chartGram I b x)

end Metric

/-! ## 3.  The chart density on the model space, and its measurability -/

section Density

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

open Classical in
/-- **THE MISSING LINK.**  `√det g` at the model point `y`, read in the frame that the chart at
`x` induces, extended by `0` off the chart target.  This is the density that the capstone
`SteklovLean.existsUnique_measure_of_cocycle` consumes. -/
def riemannianChartDensity (b : Module.Basis ι ℝ E) (x : M) (y : E) : ℝ≥0∞ :=
  if y ∈ (extChartAt I x).target then
    ENNReal.ofReal (Real.sqrt (chartGram I b x ((extChartAt I x).symm y)).det)
  else 0

theorem riemannianChartDensity_of_mem (b : Module.Basis ι ℝ E) (x : M) {y : E}
    (hy : y ∈ (extChartAt I x).target) :
    riemannianChartDensity I b x y
      = ENNReal.ofReal (Real.sqrt (chartGram I b x ((extChartAt I x).symm y)).det) := by
  classical
  simp only [riemannianChartDensity, hy, ite_true]


variable [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]

open Classical in
/-- **(b) MEASURABILITY**, with corners allowed: the extended chart target need not be open, but
it is measurable (`SteklovLean.measurableSet_extChartAt_target`). -/
theorem measurable_riemannianChartDensity [MeasurableSpace E] [BorelSpace E]
    (b : Module.Basis ι ℝ E) (x : M) :
    Measurable (riemannianChartDensity I b x) := by
  have h : riemannianChartDensity I b x
      = ((extChartAt I x).target).piecewise
        (fun y ↦ ENNReal.ofReal (Real.sqrt (chartGram I b x ((extChartAt I x).symm y)).det))
        (fun _ ↦ 0) := by
    ext y; simp [riemannianChartDensity, Set.piecewise]
  rw [h]
  refine ContinuousOn.measurable_piecewise ?_ continuousOn_const
    (measurableSet_extChartAt_target (I := I) x)
  exact ENNReal.continuous_ofReal.comp_continuousOn (continuousOn_sqrt_det_chartGram I b x)

end Density

/-! ## 4.  The cocycle -/

section Cocycle

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)] in
/-- **BRIDGE.**  The `fderivWithin` over the transition *source* appearing in
`SteklovLean.CocycleFamily` is exactly Mathlib's `tangentCoordChange` (an `fderivWithin` over
`range I`). -/
theorem fderivWithin_ext_coord_change_eq_tangentCoordChange (x x' : M) {y : E}
    (hy : y ∈ ((extChartAt I x').symm.trans (extChartAt I x)).source) :
    fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y
      = tangentCoordChange I x' x ((extChartAt I x').symm y) := by
  have hy' : y ∈ (extChartAt I x').target := by
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source] at hy
    exact hy.1
  rw [tangentCoordChange_def, PartialEquiv.right_inv _ hy']
  rw [ext_coord_change_source_eq, Set.inter_comm]
  refine fderivWithin_inter ?_
  have hopen : IsOpen (↑I.symm ⁻¹' ((chartAt H x').symm.trans (chartAt H x)).source) :=
    ((chartAt H x').symm.trans (chartAt H x)).open_source.preimage I.continuous_symm
  refine hopen.mem_nhds ?_
  have h2 := hy
  rw [ext_coord_change_source_eq] at h2
  exact h2.1

/-- **(c) THE JACOBIAN COCYCLE.**  The family `riemannianChartDensity` satisfies
`SteklovLean.CocycleFamily`.

Proof structure — entirely Route A: the bundle cocycle `tangentCoordChange_comp` gives
`chartFrame_comp`, hence `chartMetric_comp` (the metric in the `x'`-frame is the metric in the
`x`-frame pulled back along the transition differential `D`); the algebraic congruence
`sqrt_det_toMatrix_bilin_comp` turns that into `√det G' = |det D| · √det G`; and the bridge
`fderivWithin_ext_coord_change_eq_tangentCoordChange` identifies `D` with the `fderivWithin`
demanded by `CocycleFamily`. -/
theorem cocycleFamily_riemannianChartDensity (b : Module.Basis ι ℝ E) :
    CocycleFamily (M := M) I (riemannianChartDensity I b) := by
  intro x x' y hy
  -- Memberships.
  have hyt' : y ∈ (extChartAt I x').target := by
    rw [ext_coord_change_source_eq'] at hy; exact hy.1
  have hp : (extChartAt I x').symm y ∈ (extChartAt I x).source := by
    rw [ext_coord_change_source_eq'] at hy; exact hy.2
  set p : M := (extChartAt I x').symm y with hpdef
  have hp' : p ∈ (extChartAt I x').source := (extChartAt I x').map_target hyt'
  have hyt : (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y ∈ (extChartAt I x).target :=
    (extChartAt I x).map_source hp
  have hback : (extChartAt I x).symm ((↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y) = p :=
    (extChartAt I x).left_inv hp
  -- The transition differential.
  set D : E →L[ℝ] E := tangentCoordChange I x' x p with hD
  -- Rewrite both densities.
  rw [riemannianChartDensity_of_mem I b x' hyt', riemannianChartDensity_of_mem I b x hyt,
    hback, fderivWithin_ext_coord_change_eq_tangentCoordChange I x x' hy, ← hD, ← hpdef,
    ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  -- The scalar identity.
  have hcomp : chartMetric I x' p = (chartMetric I x p).comp D.toLinearMap D.toLinearMap :=
    chartMetric_comp I hp hp'
  rw [chartGram, chartGram, hcomp, sqrt_det_toMatrix_bilin_comp b (chartMetric I x p)
    D.toLinearMap]

end Cocycle

/-! ## 5.  The Riemannian volume measure -/

section Volume

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The Riemannian volume measure.**

Let `M` be a second-countable `C¹` manifold with corners modelled on `(E, H)`, carrying a
continuous Riemannian metric on its tangent bundle, let `μ` be a Haar measure on `E` and `b` a
basis of `E`.  Then there is EXACTLY ONE measure on `M` which, in every chart, is
`√det g` (read in the frame that the chart induces, in the basis `b`) times `μ`.

The density is genuinely built from the metric and the compatibility across charts is the
Jacobian cocycle, so this is the Riemannian volume measure — up to the normalisation carried by
the pair `(μ, b)`, which enters only through `μ (parallelepiped b)`; see the module docstring. -/
theorem existsUnique_riemannianMeasure (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : Module.Basis ι ℝ E) :
    ∃! ν : Measure M, ∀ x : M,
      ν.restrict (chartAt H x).source
        = (Measure.map (extChartAt I x).symm
            ((μ.withDensity (riemannianChartDensity I b x)).restrict
              (extChartAt I x).target)).restrict (chartAt H x).source :=
  existsUnique_measure_of_cocycle (n := 1) (M := M) one_ne_zero μ
    (riemannianChartDensity I b) (measurable_riemannianChartDensity I b)
    (cocycleFamily_riemannianChartDensity I b)


end Volume


/-! ## 6.  Non-vacuity: the coordinate change really is exercised

The trap to avoid is a "witness" whose atlas is a SINGLETON, so that
every chart transition is the identity and the cocycle hypothesis is never tested.  Everything
above is proved for arbitrary `x x' : M`, so it is structurally immune; but here is a concrete
check on `M = Set.Icc (0:ℝ) 1` — a manifold WITH BOUNDARY whose atlas has two genuinely distinct
charts (`SteklovLean.charts_ne`) — that the coordinate change `D = tangentCoordChange I x' x p`
appearing in `chartMetric_comp` and in the cocycle is `-id`, hence NOT the identity. -/

section NonVacuity

open scoped Manifold


end NonVacuity

end SteklovLean


/-! ## 6.  Non-vacuity: the construction on a manifold with two distinct charts -/

noncomputable section

namespace REF
open Bornology

abbrev E1 := EuclideanSpace ℝ (Fin 1)
abbrev MI := SteklovLean.MIcc

set_option backward.isDefEq.respectTransparency false in
def gStd : RiemannianMetric (fun x : MI ↦ TangentSpace (𝓡∂ 1) x) where
  inner _ := (innerSL ℝ (E := E1) : E1 →L[ℝ] E1 →L[ℝ] ℝ)
  symm _ v w := by
    let V : E1 := v; let W : E1 := w
    show (inner ℝ V W : ℝ) = inner ℝ W V
    exact real_inner_comm _ _
  pos _ v hv := by
    let V : E1 := v
    show (0:ℝ) < inner ℝ V V
    exact real_inner_self_pos.2 (show V ≠ 0 from hv)
  continuousAt b := by
    show ContinuousAt (fun v : E1 ↦ (inner ℝ v v : ℝ)) 0
    fun_prop
  isVonNBounded b := by
    show IsVonNBounded ℝ {v : E1 | (inner ℝ v v : ℝ) < 1}
    have h : Metric.ball (0 : E1) 1 = {v : E1 | (inner ℝ v v : ℝ) < 1} := by
      ext v
      simp only [Metric.mem_ball, dist_zero_right, norm_eq_sqrt_re_inner (𝕜 := ℝ),
        RCLike.re_to_real, Set.mem_ofPred_eq]
      conv_lhs => rw [show (1 : ℝ) = √1 by simp]
      rw [Real.sqrt_lt_sqrt_iff]
      exact real_inner_self_nonneg
    rw [← h]
    exact NormedSpace.isVonNBounded_ball ℝ E1 1


/-! ### Is it the right density?  Rescaling the metric must rescale it. -/

@[instance_reducible] def RBstd : RiemannianBundle (fun x : MI ↦ TangentSpace (𝓡∂ 1) x) := ⟨gStd⟩


/-! ### the density itself, at the chart centre -/


/-! ### the COCYCLE, instantiated on a manifold with two genuinely distinct charts -/


/-! ### attempt: IsContinuousRiemannianBundle -/

attribute [local instance] RBstd


/-! ### the density on the whole chart target, and THE MEASURE -/


end REF

section AxiomCheck


end AxiomCheck
