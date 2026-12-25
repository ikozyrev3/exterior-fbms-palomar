module

public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import SteklovLean.ChartConnection
public import SteklovLean.LocallyFiniteConnection

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/

@[expose] public section

/-!
# Algebraic global tangent connection

A smooth partition of unity subordinate to tangent charts weights the chart-local coordinate
derivatives from `SteklovLean.ChartConnection`.  Their locally finite affine sum is an actual
bundled global `CovariantDerivative`.

## Limitations

For each finite regularity order `n`, the locally finite chart sum is proved `C^n` under the
corresponding `C^(n+2)` manifold hypothesis.  This file does not establish regularity of the
metric or torsion corrections, metric compatibility, vanishing torsion, the Levi--Civita
characterization, a
Hessian, or any weighted `W^{2,2}` conclusion.
-/

open Bundle Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace SteklovLean.GlobalConnection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [T2Space M] [IsManifold I ∞ M]

/-- The algebraic locally finite sum of chart-coordinate derivatives supplied with partition data.

The support hypothesis is stated using `tsupport`; the connection gluing theorem needs ordinary
support, obtained by `support ⊆ tsupport`. -/
def globalFlatConnectionOfPartition (chi : M → M → ℝ)
    (hsub : ∀ i, tsupport (chi i) ⊆ (chartAt H i).source)
    (hlf : LocallyFinite (fun i ↦ Function.support (chi i)))
    (hsum : ∀ x, ∑ᶠ i, chi i x = 1) :
    CovariantDerivative I E (fun p : M ↦ TangentSpace I p) where
  toFun σ x := ∑ᶠ i,
    chi i x • SteklovLean.ChartConnection.flatOnTrivialization I i σ x
  isCovariantDerivativeOnUniv := by
    apply SteklovLean.LocallyFiniteConnection.isCovariantDerivativeOn_finsum_affineCombination E
      hlf
    · intro i
      exact (subset_tsupport (chi i)).trans (hsub i)
    · intro i
      exact SteklovLean.ChartConnection.flatOnTrivialization_isCovariantDerivativeOn I i
    · exact hsum

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] [T2Space M] in
/-- The chart-assembled connection is torsion-free if every chart-coordinate summand separately
satisfies the torsion identity on its chart source.  This transfers a local proof through the
locally finite partition sum; the local identity is a hypothesis. -/
theorem globalFlatConnectionOfPartition_torsion_eq_zero_of_local (chi : M → M → ℝ)
    (hsub : ∀ i, tsupport (chi i) ⊆ (chartAt H i).source)
    (hlf : LocallyFinite (fun i ↦ Function.support (chi i)))
    (hsum : ∀ x, ∑ᶠ i, chi i x = 1)
    (htorsion : ∀ i {X Y : Π x : M, TangentSpace I x} {x : M},
      MDiffAt (T% X) x → MDiffAt (T% Y) x → x ∈ (chartAt H i).source →
        ChartConnection.flatOnTrivialization I i Y x (X x) -
          ChartConnection.flatOnTrivialization I i X x (Y x) =
            VectorField.mlieBracket I X Y x) :
    (globalFlatConnectionOfPartition I chi hsub hlf hsum).torsion = 0 := by
  exact LocallyFiniteConnection.torsion_eq_zero_finsum_affineCombination hlf
    (fun i ↦ (subset_tsupport (chi i)).trans (hsub i))
    (fun i ↦ ChartConnection.flatOnTrivialization_isCovariantDerivativeOn I i) htorsion hsum

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] [T2Space M] in
/-- In the finite-dimensional global construction, each fixed-chart summand has the proved local
torsion identity, so the partition-of-unity connection is torsion-free. -/
theorem globalFlatConnectionOfPartition_torsion_eq_zero (chi : M → M → ℝ)
    (hsub : ∀ i, tsupport (chi i) ⊆ (chartAt H i).source)
    (hlf : LocallyFinite (fun i ↦ Function.support (chi i)))
    (hsum : ∀ x, ∑ᶠ i, chi i x = 1) :
    (globalFlatConnectionOfPartition I chi hsub hlf hsum).torsion = 0 := by
  apply globalFlatConnectionOfPartition_torsion_eq_zero_of_local I chi hsub hlf hsum
  intro i X Y x hX hY hx
  exact ChartConnection.flatOnTrivialization_torsion_eq_zero I i x X Y hX hY hx

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [SecondCountableTopology M] [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] [T2Space M] in
theorem globalFlatConnectionOfPartition_contMDiffCovariantDerivative_zero (chi : M → M → ℝ)
    (hcont : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (chi i))
    (hsub : ∀ i, tsupport (chi i) ⊆ (chartAt H i).source)
    (hlf : LocallyFinite (fun i ↦ Function.support (chi i)))
    (hsum : ∀ x, ∑ᶠ i, chi i x = 1) :
    (globalFlatConnectionOfPartition I chi hsub hlf hsum).ContMDiffCovariantDerivative 0 := by
  change CovariantDerivative.ContMDiffCovariantDerivative
    ({ toFun := fun σ x ↦ ∑ᶠ i, chi i x • ChartConnection.flatOnTrivialization I i σ x
       isCovariantDerivativeOnUniv := _ }) 0
  exact LocallyFiniteConnection.contMDiffCovariantDerivative_finsum_affineCombination E hcont
    (by simp) hlf (fun i ↦ (chartAt H i).open_source) hsub
    (fun i ↦ ChartConnection.flatOnTrivialization_isCovariantDerivativeOn I i)
    (fun i ↦ ChartConnection.flatOnTrivialization_contMDiffCovariantDerivativeOn_zero I i) hsum


omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [SecondCountableTopology M] [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] [T2Space M] in
theorem globalFlatConnectionOfPartition_contMDiffCovariantDerivative_one (chi : M → M → ℝ)
    (hcont : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (chi i))
    (hsub : ∀ i, tsupport (chi i) ⊆ (chartAt H i).source)
    (hlf : LocallyFinite (fun i ↦ Function.support (chi i)))
    (hsum : ∀ x, ∑ᶠ i, chi i x = 1) :
    (globalFlatConnectionOfPartition I chi hsub hlf hsum).ContMDiffCovariantDerivative 1 := by
  let _ : IsManifold I (2 + 1) M := by norm_num; infer_instance
  let _ : ContMDiffVectorBundle 2 E (TangentSpace I (M := M)) I :=
    TangentBundle.contMDiffVectorBundle
  change CovariantDerivative.ContMDiffCovariantDerivative
    ({ toFun := fun σ x ↦ ∑ᶠ i, chi i x • ChartConnection.flatOnTrivialization I i σ x
       isCovariantDerivativeOnUniv := _ }) 1
  exact LocallyFiniteConnection.contMDiffCovariantDerivative_finsum_affineCombination E hcont
    (by simp) hlf (fun i ↦ (chartAt H i).open_source) hsub
    (fun i ↦ ChartConnection.flatOnTrivialization_isCovariantDerivativeOn I i)
    (fun i ↦ ChartConnection.flatOnTrivialization_contMDiffCovariantDerivativeOn_one I i) hsum

end SteklovLean.GlobalConnection

section AxiomCheck


end AxiomCheck
