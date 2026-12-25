# Exterior free-boundary minimal surfaces of every topological type with at least two ends: Lean formalization

Lean 4 (v4.35.0) / Mathlib (v4.35.0) formalization of the main theorem of

> Igor Kozyrev, *Exterior free-boundary minimal surfaces of every topological
> type with at least two ends*, arXiv:2610.18832.

Author and maintainer: Igor Kozyrev (ORCID 0009-0001-9099-7320).
Licence: Apache-2.0 (see `LICENSE`).

## What is proved

The statement file is `SteklovLean/Palomar/Realization/Challenge.lean`; it
imports only Mathlib. The proof is in `SteklovLean/Palomar/Realization/Solution.lean`
and the library `SteklovLean`. `comparator.json` lists one theorem.

**`RealizationChallenge.main_theorem`** (Theorem A of the paper). For all
integers ℓ ≥ 2, b ≥ 1 and γ ≥ 0 there is a surface M with a smooth injective
immersion X into ℝ³ with the following properties.

* M is connected and orientable (there is a continuous unit normal field).
* X maps M into the closed exterior |x| ≥ 1 of the unit ball and is proper as
  a map into it. The preimage of the unit sphere is exactly the boundary of M.
* X is minimal: the mean curvature vanishes at every interior point.
* The boundary is free: along it the outward unit conormal is −X, so the
  surface meets the sphere orthogonally.
* The integral of |A|² is finite, where A is the second fundamental form.
* M has the type (ℓ, b, γ). It is conformally equivalent to a compact surface
  with b boundary circles, with ℓ interior points removed. The closed surface
  obtained by gluing a disk to each boundary circle has first rational homology
  of dimension 2γ, that is, genus γ.
* M has exactly ℓ ends: disjoint open sets whose union is the complement of a
  compact set, each converging to its own puncture. After an isometry of ℝ³
  each end is the graph, covered once, of f = μ log r + ζ + O(1/r) with μ ≠ 0
  (a catenoidal end of multiplicity one). The limiting tangent planes of all
  ends are parallel.

There are no further hypotheses.

## How the definitions are written

* Embeddedness is injectivity together with properness.
* The genus is the homological genus of the closed surface with the disks
  glued in; no classification of surfaces is used.
* Minimality is stated in the preferred chart: the normal part of the usual
  second-order expression is zero. Derivatives at boundary points are
  one-sided, taken within the model half-plane.
* The total curvature is the integral of |A|² over the image with respect to
  the two-dimensional Hausdorff measure. The immersion is injective, so this
  is the integral over the surface.
* The isometry that brings an end to graph form may reverse orientation. This
  does not change the class of ends.
* The structure on the ends contains the expansion of the values of f and the
  convergence of its gradient to zero. It does not contain a rate for the
  derivatives.

## Limitations

* Only Theorem A is part of this entry. The descriptions of the two
  constructions (the families in the bridge size, their limits, the number and
  the position of the bridges) are not stated here.
* The classification corollary is not stated here. It also uses the theorem
  of Mazet and Mendes on surfaces with one end.
* The type (1, 1, 0), an annulus with one end, is not covered: the theorem
  assumes ℓ ≥ 2.
* Nothing is claimed about the Morse index, nondegeneracy, symmetries or
  uniqueness of the surfaces.
* Axioms: only `propext`, `Classical.choice`, `Quot.sound`.

## The proof

The formal proof follows the paper. For ℓ ≥ 3 it stacks ℓ sheets over a stable
catenoidal annulus; for ℓ = 2 it doubles a catenoidal annulus near the critical
angle π/4. Neighbouring sheets are joined by half-catenoidal bridges on the
sphere, and the approximate surface is corrected to a minimal one by linear
theory in weighted norms and the Brouwer fixed point theorem.

It differs from the text of the paper in two respects.

* The conformal compactification is constructed directly from the explicit
  ends. The paper refers to the general theorem on surfaces of finite total
  curvature.
* Some intermediate statements are used in a corrected or more explicit form:
  the boundary condition of the Green function in the lemma on the model
  annulus, and a gradient bound for the scale function used in the
  construction. The statement of Theorem A is not affected.

## How it was produced

The problem, the strategy and the ideas of the constructions are the author's.
AI systems were used substantially for the technical work and the writing of
the paper; the paper contains a statement about this. The Lean code was
written by AI coding agents (OpenAI Codex and Anthropic Claude Code) from goal
documents. A separate Claude session coordinated the work, compared the
statement with the paper and repeated the checks. The author chose the scope
and approved the statement. Details are in `formalization.yaml`.

This repository is a self-contained slice of a larger private development. It
contains only the declarations that the theorem needs. `SLICE_PROVENANCE.json`
records the source commit and hashes. Part of the library is shared with the
formalization of arXiv:2609.29318 (PALOMAR-2026-12-20-000002).

## Checking

```
lake exe cache get
lake build
lake comparator
```

A clean build of the 4200 modules took about 1 h 30 min on a 12-core server,
and with the comparator and three further kernels about 2 h 15 min.
