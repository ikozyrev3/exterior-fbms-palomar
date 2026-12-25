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
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.MeasureTheory.Function.L2Space

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean
end SteklovLean
namespace SteklovLean.MS
end SteklovLean.MS
namespace SteklovLean.Pointwise
end SteklovLean.Pointwise

@[expose] public section

/-!
# Partition-of-unity bookkeeping for the manifold gluing

Meyers–Serrin on a manifold cuts a Sobolev function into chart-sized pieces, approximates each in
its chart, and adds the approximants up.  This file is the adding-up: the partition of unity, the
extraction of a *finite* sub-family on a compact, and the subadditivity of the seminorm over a
`Finset` sum.

## The two hypotheses this costs, and the one it does not

A scouting round established, with control experiments, exactly what a partition of unity costs
here:

* `[IsManifold I ∞ M]` — `SmoothPartitionOfUnity` is hard-wired to `C^∞`; there is no
  `ContMDiffPartitionOfUnity n` in Mathlib.  The upgrade is **free**: an instance recovers
  `IsManifold I 1 M`, so every other statement in the package still typechecks verbatim.
* `[T2Space M]` — genuinely **not** derivable.  `ModelWithCorners` gives only `T1Space`, and its
  own docstring says "regardless of whether it is Hausdorff": the line with two origins is a second
  countable, locally Euclidean, T1, non-Hausdorff charted space.  This is no restriction for the
  thesis, whose manifolds are Riemannian and hence metric.
* `[SigmaCompactSpace M]` — **not** assumed.  It is derived from the block below
  (`sigmaCompact_of_block`): finite dimensionality makes the model locally compact, that transfers
  to the manifold, and second countability finishes.

A Lean note worth keeping: the instance-only lemmas here do not mention `I` in their conclusions,
so Lean's automatic variable inclusion drops `E`, `H`, `I` and the proofs fail with "unknown
identifier".  `include I in` before the theorem is what fixes it.
-/

open MeasureTheory Set Filter Bundle
open scoped Topology ENNReal Manifold ContDiff

open SteklovLean SteklovLean.Pointwise SteklovLean.MS

noncomputable section

namespace SteklovLean.PartGlue

section Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)
  (rho : M → ℝ) (δ : ℝ)

/-! ## 1. sigma-compactness is FREE -/

set_option linter.unusedSectionVars false in
include I in
theorem sigmaCompact_of_block : SigmaCompactSpace M := by
  have hE : LocallyCompactSpace E := inferInstance
  have hH : LocallyCompactSpace H := I.locallyCompactSpace
  have hM : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  infer_instance

/-! ## 2. A smooth partition of unity subordinate to the chart cover -/

set_option linter.unusedSectionVars false in
include I in
/-- **Chart partition of unity.**  Indexed by the points of `M` itself: `chi i` is supported in
the source of the chart AT `i`. -/
theorem exists_chartPartition [T2Space M] [IsManifold I ∞ M] :
    ∃ chi : M → M → ℝ,
      (∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (chi i)) ∧
      (∀ i x, 0 ≤ chi i x) ∧
      (∀ i x, chi i x ≤ 1) ∧
      (∀ i, tsupport (chi i) ⊆ (chartAt H i).source) ∧
      LocallyFinite (fun i ↦ Function.support (chi i)) ∧
      (∀ x, ∑ᶠ i, chi i x = 1) := by
  have : SigmaCompactSpace M := sigmaCompact_of_block I
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source I M
  refine ⟨fun i ↦ (f i : M → ℝ), fun i ↦ (f i).contMDiff, fun i x ↦ f.nonneg i x,
    fun i x ↦ f.le_one i x, hf, f.locallyFinite, fun x ↦ f.sum_eq_one (mem_univ x)⟩

/-! ## 3. On a compact set only finitely many members of a locally finite family survive -/


/-! ## 4. The `W^{1,2}_delta` seminorm is subadditive over a `Finset` -/


/-! ## 5. A smooth compactly supported cutoff equal to `1` on a compact set -/


/-! ## 6. Capstone: the chart decomposition of a compactly supported carrier element -/


end Manifold

end SteklovLean.PartGlue

section AxiomCheck
open SteklovLean.PartGlue


end AxiomCheck
