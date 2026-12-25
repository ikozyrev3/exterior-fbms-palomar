module

public import Mathlib.Analysis.LocallyConvex.HahnBanach
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-!
# Peetre's lemma: an a priori estimate modulo a compact operator

This is the abstract engine of every elliptic Fredholm theorem, Lockhart–McOwen's included.  In
that theory one proves, by hand, an estimate of the shape

  `‖u‖_{k+m,δ} ≤ C (‖A u‖_{k,δ} + ‖u‖_{L²(K)})`

on a non-compact manifold — an elliptic estimate on the interior glued to model estimates on the
ends — and then *deduces* that `A` is semi-Fredholm.  The deduction is what lives here, and it is
pure functional analysis: no manifold, no operator of any particular shape.

`Basic.lean` currently takes the *conclusion* of that analysis as a hypothesis (the field `sol`,
"the resolvent maps `L²` boundedly into `H¹`", i.e. well-posedness).  With this file the
hypothesis can be weakened to what an analyst actually proves — an estimate, uniqueness, and
density — see `equivOfEstimate`.

## Main results

* `APriori` — the estimate, as a predicate.
* `finiteDimensional_ker` — the kernel is finite-dimensional.  (Riesz' theorem applied to the
  unit ball of the kernel, which the estimate makes compact.)
* `exists_bound_of_disjoint` — on any closed subspace meeting the kernel trivially the estimate
  improves to `‖x‖ ≤ C' ‖T x‖`: the compact term can be absorbed.
* `isClosed_range` — hence the range is closed.
* `equivOfEstimate` — estimate + injectivity + dense range ⟹ `T` is a linear homeomorphism, so
  its inverse is bounded.  This is the form in which well-posedness is usually obtained.
-/

open Metric Filter Set
open scoped Topology

noncomputable section

namespace SteklovLean.Peetre

variable {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- **The a priori estimate.**  `‖x‖ ≤ C (‖T x‖ + ‖K x‖)`, with `K` destined to be compact: the
second term is the "lower order" or "local" term that the estimate does not control. -/
def APriori (T : X →L[ℝ] Y) (K : X →L[ℝ] Z) (C : ℝ) : Prop :=
  ∀ x : X, ‖x‖ ≤ C * (‖T x‖ + ‖K x‖)

variable {T : X →L[ℝ] Y} {K : X →L[ℝ] Z} {C : ℝ}


/-! ## The compact term is absorbed away from the kernel -/


/-! ## Closed range, and well-posedness -/


end SteklovLean.Peetre

section AxiomCheck


end AxiomCheck
