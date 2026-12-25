module

public import SteklovLean.C2ChartScalarDerivatives
public import SteklovLean.ConnectionCompatibleWeakW22
public import SteklovLean.MetricHessianDirectional
public import SteklovLean.RiemannianLeviCivita

@[expose] public section

/-!
# Intrinsic Levi--Civita Hessian in chart coordinates

This file gives the smooth coordinate identity for the intrinsic connection.
It first uses the actual bundled chart Christoffel field.  Identification of
that field with the explicit Gram-matrix formula in
`RiemannianMetricChristoffel` is kept as the next, purely metric, step.
-/

noncomputable section

open Bundle Manifold Set Filter
open scoped ContDiff Manifold Topology RealInnerProductSpace

namespace SteklovLean.RiemannianChartHessian

open ClosableManifold ClassicalWeakChartDerivative
open InducedLeviChristoffelTransition

set_option autoImplicit false

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
  (b : Module.Basis (Fin 2) ℝ E)

/-- Actual chart coefficients of the intrinsic Levi--Civita connection. -/
def coefficients : ConnectionCompatibleWeakW22.Coefficients (E := E) (M := M) :=
  fun centre p v w ↦ chartChristoffel (RiemannianLeviCivita.connection (M := M) I)
    centre p v w

/-- Torsion freedom makes the actual chart coefficient symmetric in its two
model-vector inputs on the chart source. -/
theorem coefficients_symm (centre p : M) (hp : p ∈ (chartAt H centre).source)
    (v w : E) :
    coefficients I centre p v w = coefficients I centre p w v := by
  let cov := RiemannianLeviCivita.connection (M := M) I
  let X := chartConstantField (I := I) centre v
  let Y := chartConstantField (I := I) centre w
  have hX := chartConstantField_mdifferentiableAt (I := I) centre p v hp
  have hY := chartConstantField_mdifferentiableAt (I := I) centre p w hp
  have ht : cov.torsion p (X p) (Y p) = 0 := by
    rw [RiemannianLeviCivita.connection_torsion_eq_zero (M := M) I]
    rfl
  rw [CovariantDerivative.torsion_apply cov hX hY] at ht
  have hflat := ChartConnection.flatOnTrivialization_torsion_eq_zero
    I centre p X Y hX hY hp
  have hdiff :
      cov Y p (X p) - ChartConnection.flatOnTrivialization I centre Y p (X p) =
        cov X p (Y p) - ChartConnection.flatOnTrivialization I centre X p (Y p) := by
    rw [← hflat] at ht
    calc
      cov Y p (X p) - ChartConnection.flatOnTrivialization I centre Y p (X p) =
          (cov Y p (X p) - cov X p (Y p) -
            (ChartConnection.flatOnTrivialization I centre Y p (X p) -
              ChartConnection.flatOnTrivialization I centre X p (Y p))) +
            (cov X p (Y p) - ChartConnection.flatOnTrivialization I centre X p (Y p)) := by
        abel
      _ = 0 + (cov X p (Y p) -
          ChartConnection.flatOnTrivialization I centre X p (Y p)) := by
        rw [show cov Y p (X p) - cov X p (Y p) -
            (ChartConnection.flatOnTrivialization I centre Y p (X p) -
              ChartConnection.flatOnTrivialization I centre X p (Y p)) = 0 by
          simpa only [X, Y] using ht]
      _ = cov X p (Y p) - ChartConnection.flatOnTrivialization I centre X p (Y p) :=
        zero_add _
  unfold coefficients
  rw [chartChristoffel_apply, chartChristoffel_apply]
  have hsv : (trivializationAt E (TangentSpace I (M := M)) centre).symmL ℝ p v = X p :=
    (DFunLike.congr_fun (chartFrame_eq_symmL I hp) v).symm
  have hsw : (trivializationAt E (TangentSpace I (M := M)) centre).symmL ℝ p w = Y p :=
    (DFunLike.congr_fun (chartFrame_eq_symmL I hp) w).symm
  rw [hsv, hsw]
  unfold chartFlatDifference
  rw [IsCovariantDerivativeOn.difference_apply
      (cov.isCovariantDerivativeOn (s := (chartAt H centre).source))
      (ChartConnection.flatOnTrivialization_isCovariantDerivativeOn I centre) hp hY,
    IsCovariantDerivativeOn.difference_apply
      (cov.isCovariantDerivativeOn (s := (chartAt H centre).source))
      (ChartConnection.flatOnTrivialization_isCovariantDerivativeOn I centre) hp hX]
  exact congrArg
    ((trivializationAt E (TangentSpace I (M := M)) centre).continuousLinearMapAt ℝ p) hdiff


/-- The lowered intrinsic Hessian, with the input order matching ordered
coordinate differentiation. -/
def hessianField (f : M → ℝ) (p : M) :
    TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ :=
  ((innerSL ℝ).comp
    (CovariantHessian.hessian I
      (RiemannianLeviCivita.connection (M := M) I) f p)).flip

@[simp] theorem hessianField_apply (f : M → ℝ) (p : M)
    (v w : TangentSpace I p) :
    hessianField I f p v w = inner ℝ
      (CovariantHessian.hessian I
        (RiemannianLeviCivita.connection (M := M) I) f p w) v := rfl

/-- The corrected ordered chart derivative is the genuine intrinsic metric
Hessian.  This is the desired `d²f - Γ·df` identity for the actual bundled
Levi--Civita connection. -/
theorem component (centre : M) {S : Set M} (hS : IsOpen S) {f : M → ℝ}
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) 2 f S) (p : M)
    (hp : p ∈ (chartAt H centre).source) (hpS : p ∈ S)
    (hy : extChartAt I centre p ∈ chartU I centre) (v w : E) :
    fderiv ℝ (fun y ↦ fderiv ℝ (chartRep I centre f) y v)
        (extChartAt I centre p) w -
      fderiv ℝ (chartRep I centre f) (extChartAt I centre p)
        (coefficients I centre p v w) =
      hessianField I f p (chartConstantField (I := I) centre v p)
        (chartConstantField (I := I) centre w p) := by
  have hg := (LocalMetricGradient.grad_contMDiffAt I hS hf hpS).mdifferentiableAt one_ne_zero
  rw [hessianField_apply, MetricHessianDirectional.inner_hessian_eq I
    (RiemannianLeviCivita.connection (M := M) I)
    (RiemannianLeviCivita.connection_metric (M := M) I) f
    (chartConstantField (I := I) centre w)
    (chartConstantField (I := I) centre v) p
    (chartConstantField_mdifferentiableAt centre p w hp)
    (chartConstantField_mdifferentiableAt centre p v hp) hg,
    C2ChartScalarDerivatives.second I centre hS hf p hp hpS hy w v]
  congr 1
  have hps : p ∈ (extChartAt I centre).source := by
    simpa only [extChartAt_source] using hp
  have hleft := (extChartAt I centre).left_inv hps
  have hpS' : (extChartAt I centre).symm (extChartAt I centre p) ∈ S := by
    rwa [hleft]
  have hyS : extChartAt I centre p ∈ modelDomain I centre S := ⟨hy, hpS'⟩
  rw [coefficients_symm I centre p hp v w]
  have hd := fderiv_chartRep_reading I centre hS (hf.of_le (by norm_num)) hyS
    (coefficients I centre p w v)
  rw [hleft] at hd
  rw [hd]
  apply congrArg (fun X : TangentSpace I p ↦ mvfderiv I f p X)
  change chartFrame I centre p
      (chartChristoffel (RiemannianLeviCivita.connection (M := M) I)
        centre p w v) = _
  rw [chartChristoffel_apply_eq_connection _ centre p w v hp,
    chartFrame_eq_symmL I hp]
  let tau := trivializationAt E (TangentSpace I (M := M)) centre
  let Z : TangentSpace I p :=
    (RiemannianLeviCivita.connection (M := M) I)
      (chartConstantField (I := I) centre v) p (tau.symmL ℝ p w)
  change tau.symmL ℝ p (tau.continuousLinearMapAt ℝ p Z) =
    (RiemannianLeviCivita.connection (M := M) I)
      (chartConstantField (I := I) centre v) p
        (chartConstantField (I := I) centre w p)
  calc
    tau.symmL ℝ p (tau.continuousLinearMapAt ℝ p Z) = Z :=
      tau.symmL_continuousLinearMapAt hp Z
    _ = _ := congrArg
      ((RiemannianLeviCivita.connection (M := M) I)
        (chartConstantField (I := I) centre v) p)
      ((DFunLike.congr_fun (chartFrame_eq_symmL I hp) w).symm)


end SteklovLean.RiemannianChartHessian

section AxiomCheck


end AxiomCheck
