module

public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.Conformal
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import SteklovLean.InducedLeviChristoffelTransition

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.CovariantHessianTransition
end SteklovLean.CovariantHessianTransition

@[expose] public section

/-!
# Intrinsic fibre wrapping of the induced corrected Hessian

The corrected coordinate Hessian is pulled through the actual tangent-chart trivialization into
the intrinsic fibre `T_p M ->L T_p M ->L R`.  The actual Levi--Civita Christoffel transition and
the tangent-frame cocycle then prove that two smooth chart representatives agree pointwise on an
interior overlap.

This is the dependent bundle-valued pointwise layer needed before almost-everywhere gluing.  It
does not turn arbitrary weak coordinate representatives into classical derivatives and does not
perform measurable gluing.
-/

noncomputable section

open Bundle Set Filter MeasureTheory
open scoped ContDiff Manifold Topology

namespace SteklovLean.InducedCorrectedHessianBundle

open CovariantHessianTransition
open ImmersionCoordinates ImmersionPullbackMetric
open InducedLeviChristoffelTransition

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual induced Levi--Civita Christoffel coefficient is symmetric in its two tangent
inputs.  This is derived by subtracting the torsion identities for the induced connection and
the chart-flat connection. -/
theorem inducedLeviChristoffel_symm
    (F : C2Immersion (M := M) I) (x p : M) (hp : p ∈ (chartAt H x).source)
    (v w : E) :
    inducedLeviChristoffel F x p v w = inducedLeviChristoffel F x p w v := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  let cov := ImmersionLeviCivita.inducedLeviConnection F
  let X := chartConstantField (I := I) x v
  let Y := chartConstantField (I := I) x w
  have hX := chartConstantField_mdifferentiableAt (I := I) x p v hp
  have hY := chartConstantField_mdifferentiableAt (I := I) x p w hp
  have ht : cov.torsion p (X p) (Y p) = 0 := by
    rw [ImmersionLeviCivita.inducedLeviConnection_torsion_eq_zero F]
    rfl
  rw [CovariantDerivative.torsion_apply cov hX hY] at ht
  have hflat := ChartConnection.flatOnTrivialization_torsion_eq_zero
    I x p X Y hX hY hp
  have hdiff :
      cov Y p (X p) - ChartConnection.flatOnTrivialization I x Y p (X p) =
        cov X p (Y p) - ChartConnection.flatOnTrivialization I x X p (Y p) := by
    rw [← hflat] at ht
    calc
      cov Y p (X p) - ChartConnection.flatOnTrivialization I x Y p (X p) =
          (cov Y p (X p) - cov X p (Y p) -
            (ChartConnection.flatOnTrivialization I x Y p (X p) -
              ChartConnection.flatOnTrivialization I x X p (Y p))) +
            (cov X p (Y p) - ChartConnection.flatOnTrivialization I x X p (Y p)) := by
        abel
      _ = 0 + (cov X p (Y p) -
          ChartConnection.flatOnTrivialization I x X p (Y p)) := by
        rw [show cov Y p (X p) - cov X p (Y p) -
            (ChartConnection.flatOnTrivialization I x Y p (X p) -
              ChartConnection.flatOnTrivialization I x X p (Y p)) = 0 by
          simpa only [X, Y] using ht]
      _ = cov X p (Y p) - ChartConnection.flatOnTrivialization I x X p (Y p) :=
        zero_add _
  unfold inducedLeviChristoffel
  change chartChristoffel cov x p v w = chartChristoffel cov x p w v
  rw [chartChristoffel_apply, chartChristoffel_apply]
  have hsv : (trivializationAt E (TangentSpace I (M := M)) x).symmL ℝ p v = X p := by
    exact (DFunLike.congr_fun (chartFrame_eq_symmL I hp) v).symm
  have hsw : (trivializationAt E (TangentSpace I (M := M)) x).symmL ℝ p w = Y p := by
    exact (DFunLike.congr_fun (chartFrame_eq_symmL I hp) w).symm
  rw [hsv, hsw]
  unfold chartFlatDifference
  rw [IsCovariantDerivativeOn.difference_apply
      (cov.isCovariantDerivativeOn (s := (chartAt H x).source))
      (ChartConnection.flatOnTrivialization_isCovariantDerivativeOn I x) hp hY,
    IsCovariantDerivativeOn.difference_apply
      (cov.isCovariantDerivativeOn (s := (chartAt H x).source))
      (ChartConnection.flatOnTrivialization_isCovariantDerivativeOn I x) hp hX]
  exact congrArg
    ((trivializationAt E (TangentSpace I (M := M)) x).continuousLinearMapAt ℝ p) hdiff


section DependentAEGlue

variable {P : Type*} [MeasurableSpace P] {Fiber : P → Type*}


end DependentAEGlue


end SteklovLean.InducedCorrectedHessianBundle

section AxiomCheck


end AxiomCheck
