module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import SteklovLean.RiemannianGradient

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

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-!
# The carrier of `W^{1,2}` is exactly the `C¹` functions

`SteklovLean.SobolevW12` builds the weighted Sobolev space of a Riemannian manifold as the
completion of a carrier `C1d` of functions that are `C¹` **and carry a continuous gradient field**.
The second clause was there for a reason — measurability of `|df|_g` does not follow from `C¹`-ness
by anything Mathlib knows — but it left the carrier possibly *smaller* than the intended
`C¹ ∩ W^{1,2}_δ`, and that was recorded there as an open point of the construction, settled only
on the one-dimensional witness.

This file settles it on **any** manifold: a `C¹` function has a continuous gradient field, so the
extra clause is free and the carrier is the intended one.  The missing ingredient was that raising
an index preserves continuity, which is `SteklovLean.RiemannianGradient`; here it is fed the
components of `df` along the frame of a trivialization, whose continuity is Mathlib's
`ContMDiff.contMDiff_tangentMap`.

## Main results

* `grad` — the gradient of `f`, fibrewise the metric dual of `mvfderiv`.
* `hasContGrad_of_contMDiff` — **`C¹` implies `HasContGrad`**, on any Riemannian manifold.
* `norm_grad`, `continuous_dfNorm_of_contMDiff` — hence `|df|_g` is a **continuous** function on
  any Riemannian manifold, which is what makes the Sobolev norm well defined there.
* `mem_C1d_of_contMDiff` — and every smooth compactly supported function lies in the carrier, so
  the space is inhabited by something other than constants.
-/

open Bundle Set Module Filter MeasureTheory
open scoped Topology Manifold ContDiff

noncomputable section

namespace SteklovLean.ContGrad

open SteklovLean.RiemannianGradient SteklovLean.MS SteklovLean.Pointwise

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]

local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-! ## 1. The gradient -/

/-- **The gradient of `f` at `x`**: the metric dual of the differential.  Mathlib has no gradient
on a manifold, so this is built from the fibrewise Riesz isomorphism. -/
def grad (f : M → ℝ) (x : M) : TangentSpace I x :=
  haveI : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  haveI : CompleteSpace (TangentSpace I x) := FiniteDimensional.complete ℝ (TangentSpace I x)
  (InnerProductSpace.toDual ℝ (TangentSpace I x)).symm (mvfderiv I f x)

set_option linter.unusedSectionVars false in
theorem mvfderiv_eq_inner_grad (f : M → ℝ) (x : M) (w : TangentSpace I x) :
    mvfderiv I f x w = ⟪grad I f x, w⟫ := by
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  have : CompleteSpace (TangentSpace I x) := FiniteDimensional.complete ℝ (TangentSpace I x)
  exact (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)).symm


/-! ## 2. `C¹` gives a continuous gradient field -/


omit [FiniteDimensional ℝ E] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
set_option linter.style.haveILetI false in
/-- In a smooth local tangent frame, a coordinate of `df` loses exactly one derivative from the
scalar field.  This is the concrete right-hand-side regularity required by the local Gram solve:
the bundled tangent-map theorem supplies the derivative, the atlas frame is `C^n`, and the
second component of the target tangent bundle reads the resulting scalar. -/
theorem contMDiffAt_mvfderiv_frame
    {n : ℕ∞ω} [IsManifold I (n + 1) M]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) (n + 1) f)
    (τ : Trivialization E (π E (fun x : M ↦ TangentSpace I x))) [τ.IsLinear ℝ]
    [MemTrivializationAtlas τ] (eb : Basis ι ℝ E) {x : M} (hx : x ∈ τ.baseSet) (i : ι) :
    ContMDiffAt I 𝓘(ℝ, ℝ) n
      (fun y ↦ mvfderiv I f y (RiemannianGradient.frame τ eb i y)) x := by
  letI : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have htm : ContMDiff I.tangent (𝓘(ℝ, ℝ)).tangent n (tangentMap I 𝓘(ℝ, ℝ) f) :=
    hf.contMDiff_tangentMap le_rfl
  have hfr : ContMDiffAt I I.tangent n
      (fun y ↦ (RiemannianGradient.frame τ eb i y : TangentBundle I M)) x :=
    RiemannianGradient.contMDiffAt_frame_of_mem τ eb I hx i
  have hcomp := htm.contMDiffAt.comp x hfr
  have hsnd := contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ) (n := n)
  apply (hsnd.contMDiffAt.comp x hcomp).congr_of_eventuallyEq
  filter_upwards with y
  rfl


set_option linter.style.haveILetI false in
/-- A `C²` scalar field has a `C¹` metric-gradient section when the tangent Riemannian metric is
`C¹`.  Locally, `C²` gives `C¹` coordinates of `df` by the tangent-map theorem; the smooth atlas
Gram solve raises that covector, and the resulting coordinates are assembled in the same atlas
frame.  This is regularity of the smooth test core, not a `W^{2,2}` theorem. -/
theorem contMDiff_grad_of_contMDiff_two
    [IsManifold I 2 M]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) :
    ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% (grad I f)) := by
  intro x
  haveI : IsManifold I (1 + 1) M := by
    norm_num
    exact inferInstance
  let τ := trivializationAt E (fun y : M ↦ TangentSpace I y) x
  let eb := Module.finBasis ℝ E
  have hx : x ∈ τ.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  set c : M → (Fin (finrank ℝ E) → ℝ) :=
    fun y i ↦ mvfderiv I f y (RiemannianGradient.frame τ eb i y)
  have hc : ContMDiffAt I 𝓘(ℝ, Fin (finrank ℝ E) → ℝ) 1 c x := by
    rw [contMDiffAt_pi_space]
    intro i
    simpa only [c] using contMDiffAt_mvfderiv_frame I (n := 1) hf τ eb hx i
  set a : M → (Fin (finrank ℝ E) → ℝ) :=
    fun y ↦ Ring.inverse (RiemannianGradient.gramOp τ eb y) (c y)
  have ha : ContMDiffAt I 𝓘(ℝ, Fin (finrank ℝ E) → ℝ) 1 a x := by
    simpa only [a] using
      RiemannianGradient.contMDiffAt_inverse_gramOp_apply_of_atlas τ eb I hx hc
  have hframe : ∀ i, ContMDiffAt I I.tangent 1
      (fun y ↦ (RiemannianGradient.frame τ eb i y : TangentBundle I M)) x := fun i ↦
    RiemannianGradient.contMDiffAt_frame_of_mem τ eb I hx i
  have hsum : ContMDiffAt I I.tangent 1
      (fun y ↦ ((∑ i, a y i • RiemannianGradient.frame τ eb i y : TangentSpace I y) :
        TangentBundle I M)) x := by
    apply ContMDiffAt.sum_section
    intro i _
    exact (contMDiffAt_pi_space.1 ha i).smul_section (hframe i)
  have hEq : ∀ y ∈ τ.baseSet,
      grad I f y = ∑ j, a y j • RiemannianGradient.frame τ eb j y := by
    intro y hy
    apply RiemannianGradient.eq_of_inner_frame_eq τ eb hy
    intro i
    rw [← mvfderiv_eq_inner_grad I f y (RiemannianGradient.frame τ eb i y)]
    rw [sum_inner]
    have hterm : ∀ j, ⟪a y j • RiemannianGradient.frame τ eb j y,
        RiemannianGradient.frame τ eb i y⟫ =
        RiemannianGradient.gram τ eb i j y * a y j := by
      intro j
      rw [real_inner_smul_left, RiemannianGradient.gram, real_inner_comm]
      ring
    rw [Finset.sum_congr rfl (fun j _ ↦ hterm j),
      ← RiemannianGradient.gramOp_apply τ eb y (a y) i]
    have hsolve : RiemannianGradient.gramOp τ eb y (a y) = c y := by
      have h1 : ((RiemannianGradient.gramOp τ eb y) *
          Ring.inverse (RiemannianGradient.gramOp τ eb y)) (c y)
          = (1 : (Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ)) (c y) := by
        rw [Ring.mul_inverse_cancel _ (RiemannianGradient.isUnit_gramOp τ eb hy)]
      exact h1
    simpa only [c] using (congrFun hsolve i).symm
  have hgrad : ContMDiffAt I I.tangent 1
      (fun y ↦ (grad I f y : TangentBundle I M)) x := by
    apply hsum.congr_of_eventuallyEq
    filter_upwards [τ.open_baseSet.mem_nhds hx] with y hy
    exact congrArg (TotalSpace.mk' E y) (hEq y hy)
  exact hgrad

set_option linter.style.haveILetI false in
/- The preceding theorem is the first positive-order instance of the general regularity bridge.
   The order is kept explicit here so later Hessian consumers can use the exact regularity they
   have proved, while no Sobolev derivative is inferred. -/


/-! ## 3. Consequences for the Sobolev norm -/


/-! ## 3b. The product rule

A partition-of-unity argument multiplies a Sobolev function by a smooth cutoff, so the carrier has
to be stable under that.  The product rule for the gradient — `∇(χf) = χ∇f + f∇χ` — carries the
continuity of the representing field, because `ContMDiff.smul_section` multiplies a continuous
section by a continuous scalar. -/


/-! ## 4. The Sobolev space is inhabited

Before `hasContGrad_of_contMDiff` every inhabitant of the carrier had to be supplied by hand.  Now
the whole of `C_c^∞` is available on any manifold. -/

section Carrier

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] {ι : Type*} [Fintype ι] [DecidableEq ι]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E) (rho : M → ℝ) (δ : ℝ)


end Carrier

end SteklovLean.ContGrad

section AxiomCheck


end AxiomCheck
