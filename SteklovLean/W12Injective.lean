module

public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import SteklovLean.RiemannianVolume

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
namespace SteklovLean.Pointwise.Icc
end SteklovLean.Pointwise.Icc

@[expose] public section

/-!
# The Lebesgue measure on the unit interval as a probability measure

`μI` is the restriction of the Lebesgue measure of the line to `[0,1]`; its total mass is one.
The module contains no statement on Sobolev spaces.
-/
open MeasureTheory Filter SteklovLean.Pointwise Bundle
open scoped ENNReal Manifold RealInnerProductSpace Topology ContDiff

noncomputable section

namespace SteklovLean.MS


section Abstract

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)
  (rho : M → ℝ) (δ : ℝ)


end Abstract


namespace Icc

open REF SteklovLean.Pointwise.Icc

attribute [local instance] REF.RBstd

set_option backward.isDefEq.respectTransparency false


end Icc


section Line

/-- the witness measure, read on the line -/
abbrev μI : Measure ℝ := volume.restrict (Set.Icc (0:ℝ) 1)


end Line


namespace Icc

open REF SteklovLean.Pointwise.Icc

attribute [local instance] REF.RBstd


section Identify


variable {δ : ℝ}


theorem μI_univ : μI Set.univ = 1 := by
  rw [Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

instance instIsProbabilityMeasureMuI : IsProbabilityMeasure μI := ⟨μI_univ⟩


end Identify

end Icc


end SteklovLean.MS


namespace RefuterCheck

open SteklovLean.MS SteklovLean.Pointwise REF SteklovLean.Pointwise.Icc

noncomputable section

section Std
attribute [local instance] REF.RBstd


end Std

end

end RefuterCheck

section AxiomAudit


end AxiomAudit
