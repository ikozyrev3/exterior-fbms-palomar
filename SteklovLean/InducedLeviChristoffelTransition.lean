module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import SteklovLean.ImmersionLeviCivita
public import SteklovLean.ImmersionPointwiseSecondFundamentalForm
public import SteklovLean.RiemannianVolume

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.CovariantHessianTransition
end SteklovLean.CovariantHessianTransition

@[expose] public section

/-!
# Actual Levi--Civita Christoffel coefficients and their chart transition

This file reads a genuine bundled covariant derivative in a tangent-chart trivialization.  Its
Christoffel coefficient is the tensorial difference between that connection and the chart-flat
connection.  The inhomogeneous chart-transition law is then derived from the actual second
derivative of the extended coordinate change.
-/

noncomputable section

open Bundle Set Filter
open scoped ContDiff Manifold Topology

namespace SteklovLean.InducedLeviChristoffelTransition

open CovariantHessianTransition
open ImmersionCoordinates ImmersionLeviCivita ImmersionPullbackMetric
open ImmersionPointwiseSecondFundamentalForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I 2 M]

/-- The tangent field whose coordinates in the chart based at `x` are the constant vector `w`.
Only its germ on the chart source is used. -/
def chartConstantField (x : M) (w : E) : (q : M) → TangentSpace I q :=
  fun q ↦ chartFrameFib I x q w

theorem chartConstantField_mdifferentiableAt (x p : M) (w : E)
    (hp : p ∈ (chartAt H x).source) :
    MDifferentiableAt I I.tangent
      (fun q ↦ (⟨q, chartConstantField (I := I) x w q⟩ : TangentBundle I M)) p := by
  let τ := trivializationAt E (TangentSpace I (M := M)) x
  apply (τ.mdifferentiableAt_section_iff I (chartConstantField (I := I) x w) hp).mpr
  apply mdifferentiableAt_const.congr_of_eventuallyEq
  filter_upwards [τ.open_baseSet.mem_nhds hp] with q hq
  have hframe : chartConstantField (I := I) x w q = τ.symmL ℝ q w := by
    exact DFunLike.congr_fun (chartFrame_eq_symmL I hq) w
  change ((τ ⟨q, chartConstantField (I := I) x w q⟩).2 : E) = w
  rw [hframe, ← τ.continuousLinearMapAt_apply_of_mem ℝ hq,
    τ.continuousLinearMapAt_symmL hq]

theorem trivializationCoords_chartConstantField (x p : M) (w : E)
    (hp : p ∈ (chartAt H x).source) :
    ChartConnection.trivializationCoords I x (chartConstantField (I := I) x w) p = w := by
  let τ := trivializationAt E (TangentSpace I (M := M)) x
  have hframe : chartConstantField (I := I) x w p = τ.symmL ℝ p w := by
    exact DFunLike.congr_fun (chartFrame_eq_symmL I hp) w
  change ((τ ⟨p, chartConstantField (I := I) x w p⟩).2 : E) = w
  rw [hframe, ← τ.continuousLinearMapAt_apply_of_mem ℝ hp,
    τ.continuousLinearMapAt_symmL hp]

theorem trivializationCoords_chartConstantField_eventually (x p : M) (w : E)
    (hp : p ∈ (chartAt H x).source) :
    ChartConnection.trivializationCoords I x (chartConstantField (I := I) x w) =ᶠ[𝓝 p]
      (fun _ ↦ w) := by
  filter_upwards [(chartAt H x).open_source.mem_nhds hp] with q hq
  exact trivializationCoords_chartConstantField (I := I) x q w hq

theorem flatOnTrivialization_chartConstantField_eq_zero (x p : M) (w : E)
    (hp : p ∈ (chartAt H x).source) :
    ChartConnection.flatOnTrivialization I x (chartConstantField (I := I) x w) p = 0 := by
  apply ContinuousLinearMap.ext
  intro V
  let X := tangentExtension (I := I) p V
  have hX : X p = V := tangentExtension_apply_self p V
  rw [← hX]
  rw [ChartConnection.flatOnTrivialization_apply_eq_symmL_mfderiv I x p
    (chartConstantField (I := I) x w) X
    (chartConstantField_mdifferentiableAt (I := I) x p w hp) hp]
  rw [(trivializationCoords_chartConstantField_eventually (I := I) x p w hp).mfderiv_eq,
    mfderiv_const]
  change (trivializationAt E (TangentSpace I (M := M)) x).symmL ℝ p (0 : E) = 0
  exact map_zero _


section GenericConnection


variable [RiemannianBundle (fun p : M ↦ TangentSpace I p)]

/-- The actual tensorial difference between a bundled connection and the flat connection in the
chart at `x`.  Outside the chart source Mathlib's local difference is defined to be zero. -/
def chartFlatDifference
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p)) (x p : M) :
    TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] TangentSpace I p :=
  (cov.isCovariantDerivativeOn (s := (chartAt H x).source)).difference
    (ChartConnection.flatOnTrivialization_isCovariantDerivativeOn I x) p

/-- The Christoffel coefficient of an actual bundled connection in the tangent trivialization
based at `x`, evaluated at `p`.  The first input is the differentiating direction and the second
is the differentiated vector. -/
def chartChristoffel
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p)) (x p : M) :
    E →L[ℝ] E →L[ℝ] E :=
  let τ := trivializationAt E (TangentSpace I (M := M)) x
  let sx : E →L[ℝ] TangentSpace I p := τ.symmL ℝ p
  let cx : TangentSpace I p →L[ℝ] E := τ.continuousLinearMapAt ℝ p
  (ContinuousLinearMap.postcomp E cx).comp
    ((chartFlatDifference cov x p).flip.bilinearComp sx sx)

@[simp]
theorem chartChristoffel_apply
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p)) (x p : M) (v w : E) :
    chartChristoffel cov x p v w =
      (trivializationAt E (TangentSpace I (M := M)) x).continuousLinearMapAt ℝ p
        (chartFlatDifference cov x p
          ((trivializationAt E (TangentSpace I (M := M)) x).symmL ℝ p w)
          ((trivializationAt E (TangentSpace I (M := M)) x).symmL ℝ p v)) := by
  simp only [chartChristoffel, chartFlatDifference, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.postcomp_apply, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.flip_apply]

/-- On the chart source, the Christoffel coefficient is the coordinate reading of the actual
connection applied to the chart-constant field; the chart-flat derivative of that field vanishes
by proof, not by a premise. -/
theorem chartChristoffel_apply_eq_connection
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p)) (x p : M) (v w : E)
    (hp : p ∈ (chartAt H x).source) :
    chartChristoffel cov x p v w =
      (trivializationAt E (TangentSpace I (M := M)) x).continuousLinearMapAt ℝ p
        (cov (chartConstantField (I := I) x w) p
          ((trivializationAt E (TangentSpace I (M := M)) x).symmL ℝ p v)) := by
  rw [chartChristoffel_apply]
  have hfield :
      (trivializationAt E (TangentSpace I (M := M)) x).symmL ℝ p w =
        chartConstantField (I := I) x w p := by
    exact (DFunLike.congr_fun (chartFrame_eq_symmL I hp) w).symm
  rw [hfield]
  unfold chartFlatDifference
  rw [IsCovariantDerivativeOn.difference_apply
    (cov.isCovariantDerivativeOn (s := (chartAt H x).source))
    (ChartConnection.flatOnTrivialization_isCovariantDerivativeOn I x) hp
    (chartConstantField_mdifferentiableAt (I := I) x p w hp)]
  rw [flatOnTrivialization_chartConstantField_eq_zero (I := I) x p w hp]
  simp


end GenericConnection

/-- The actual induced Levi--Civita Christoffel coefficient. -/
def inducedLeviChristoffel
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] [T2Space M] [IsManifold I ∞ M]
    (F : C2Immersion (M := M) I) (x p : M) : E →L[ℝ] E →L[ℝ] E :=
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  chartChristoffel (inducedLeviConnection F) x p


end SteklovLean.InducedLeviChristoffelTransition

section AxiomCheck


end AxiomCheck
