module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import SteklovLean.RiemannianVolume

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-!
# A negative result: the pointwise differential does not define `W^{1,2}`

This file records a **failed** construction, deliberately, so that it is not attempted again.

The obvious way to add the `j = 1` term of the weighted Sobolev norm

  `N(f) = INT |f|^2 rho^(2d) dV + INT |df|_g^2 rho^(2d+2) dV`

is to read the pointwise `g`-norm of `df` as the fibre norm of Mathlib's `mfderiv`.  Everything
about that compiles, and the exponents come out right: section 6.1 checks the `2d` / `2d+2`
shift by `rfl`, and confirms that the `j=1` term at `d` is exactly the `j=0` term at `d+1`, so
one derivative buys exactly one power of `rho`.  The resulting predicate is perfectly well
defined.

**It is not the Sobolev space.**  `mfderiv` is *defined to be zero* wherever the function fails
to be differentiable, so the gradient term imposes no condition at all on a badly behaved
function.  Section 6.2 compiles the witness: the Heaviside step on `Set.Icc (0:R) 1` satisfies
`MemW12Pointwise` for every `d`, with gradient term identically `0`.  Three consequences, each
fatal on its own:

* the set is **strictly larger** than the Sobolev space;
* it is **not invariant under modification on a null set** -- adding the indicator of the
  rationals destroys differentiability everywhere and thereby zeroes the gradient term -- so it
  does not descend to a space of `L^2` classes and cannot be quotiented, which blocks
  completeness, the Hilbert structure, Rellich-Kondrachov and Fredholm theory, i.e. everything
  downstream;
* it is **not a linear subspace**: with `w x = sqrt x`, both `w + 1_Q` and `-1_Q` are members
  while their sum `w` is not.

## What would be needed instead

Either a weak (distributional) derivative -- Mathlib has none on a manifold, `weakDeriv` has
zero hits anywhere -- or the Meyers-Serrin route, defining the space as the closure of the
differentiable functions of finite norm inside `L^2_d (+) L^2_{d+1}`, which avoids weak
derivatives entirely and is the honest next construction.

## What survives, and is reusable

Sections 1-5 are sound and independent of the failure: the weight `rho^s` at arbitrary real
exponent including negative ones, the named Riemannian measure, the pointwise `g`-norm of the
differential *for differentiable functions*, and a genuine two-chart witness on `Icc (0:R) 1`.
Sections 6.5 and 6.6 show the `j = 0` scale is non-trivial: an explicit function outside it, and
a function whose membership genuinely changes with `d`.
-/

open MeasureTheory Bundle
open scoped ENNReal Manifold RealInnerProductSpace

noncomputable section

namespace SteklovLean.Pointwise

/-! ## 1.  The weights `ρ^s`, at arbitrary real exponent -/

section Weight

variable {α : Type*} [MeasurableSpace α]


end Weight

/-! ## 2.  The Riemannian volume measure, named -/

section Volume

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The Riemannian volume measure `dV_g`**, named.  The package proves it exists and is unique;
this is the chosen one.  It has no computational content: everything about it must come from
`riemannianMeasure_restrict` or `eq_riemannianMeasure`. -/
def riemannianMeasure (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E) :
    Measure M :=
  (SteklovLean.existsUnique_riemannianMeasure (M := M) I μ b).choose

/-- Its defining property: in every chart it is `√det g · μ`. -/
theorem riemannianMeasure_restrict (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : Module.Basis ι ℝ E) (x : M) :
    (riemannianMeasure (M := M) I μ b).restrict (chartAt H x).source
      = (Measure.map (extChartAt I x).symm
          ((μ.withDensity (SteklovLean.riemannianChartDensity I b x)).restrict
            (extChartAt I x).target)).restrict (chartAt H x).source :=
  (SteklovLean.existsUnique_riemannianMeasure (M := M) I μ b).choose_spec.1 x


end Volume

/-! ## 3.  The pointwise `g`-norm of the differential -/

section Diff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]


variable [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]


end Diff

/-! ## 4.  The spaces `W^{0,2}_δ` and `W^{1,2}_δ` -/

section Space

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)


end Space

/-! ## 5.  Non-vacuity: the scale on `Set.Icc (0:ℝ) 1`

The manifold has two provably distinct charts (`SteklovLean.charts_ne`), so the cocycle
hypothesis behind the measure is genuinely exercised. -/

namespace Icc

open REF

attribute [local instance] REF.RBstd


/-! ## 6.  Why this is NOT the Sobolev space -/

section Refute

/-! ### 6.1  Definitional unfolding: the exponents really are `2δ` (j=0) and `2δ+2` (j=1). -/


/-! ### 6.2  The gradient term is JUNK-VALUED. -/


/-! ### 6.3  Quantitative measure of coordinate intervals. -/


/-! ### 6.4  A divergent weighted integral. -/


/-! ### 6.5  The space is not everything: an explicit function OUTSIDE it (with `ρ ≡ 1`). -/


/-! ### 6.6  `δ` genuinely moves the space, for a strictly positive weight. -/


end Refute

end Icc

end SteklovLean.Pointwise

end

section RefuterAxioms


end RefuterAxioms
