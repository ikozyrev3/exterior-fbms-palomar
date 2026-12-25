module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import SteklovLean.RiemannianGradient
import all Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/

@[expose] public section

/-!
# Correcting a connection to a metric-compatible connection

For a connection `D` on a finite-rank Riemannian vector bundle, its differentiated metric
tensor `Q = Dg` is symmetric in the two bundle arguments.  Raising the last bundle index of
`Q / 2` therefore gives an endomorphism-valued one-form `A`, and `D + A` is metric-compatible.
This file carries out that standard construction with Mathlib's bundled
`CovariantDerivative`.

## Limitations

This is one step toward a Levi--Civita connection. The connection itself is constructed in `SteklovLean.GlobalLeviCandidate` (`exists_metricCompatible_torsionFree_connection_of_smooth`).

* A starting connection is still an input.  `SteklovLean.LocallyFiniteConnection` proves the
  algebraic locally finite gluing law and its generic `C^n` upgrade, and the chart-local and global
  chart connections satisfy generic `C^n` regularity statements under their stated manifold
  hypotheses.  This file proves the regularity of the metric correction for order zero (`correctionActionContMDiff_zero_of_smooth`) and, for higher order, from the premise `CorrectionActionContMDiff`.
* On the tangent bundle, this correction need not be torsion-free.  The contorsion correction and its preservation of metric compatibility are proved in `SteklovLean.TangentContorsion`.
* `contMDiff_derivMetricTensor_apply_zero` proves the scalar `C^0` nonmetricity value for three
  **globally** regular fields, and `contMDiff_derivMetricTensor_apply` gives the corresponding
  `C^n` closure when the Riemannian bundle metric is `C^(n+1)`.  The local-frame coordinates and their Hom-bundle assembly are treated by the later theorems of this file.
* `ofConnection_contMDiffCovariantDerivative` turns an explicit action-smoothness premise for
  `correctionAt` into `C^n` regularity.  For order zero the premise is proved here; for order one and the connection glued from the charts the regularity is proved in `SteklovLean.GlobalLeviCandidate` (`ofPartition_contMDiffCovariantDerivative_one_of_smooth`). This file does not define the paper's Hessian, Laplace--Beltrami
  operator, or weighted `W^{2,2}` space.
-/

open Bundle NormedSpace
open scoped Manifold ContDiff

noncomputable section

namespace SteklovLean.MetricConnection

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)] [FiberBundle F V]
  [VectorBundle ℝ F V] [IsContMDiffRiemannianBundle I 1 F V]
  [ContMDiffVectorBundle 1 F V I] [FiniteDimensional ℝ F]

/-- The differentiated metric tensor is symmetric in its two bundle arguments. -/
theorem derivMetricTensor_symm (cov : CovariantDerivative I F V) (x : M) (u v : V x) :
    cov.derivMetricTensor x u v = cov.derivMetricTensor x v u := by
  ext X
  rw [CovariantDerivative.derivMetricTensor_apply_eq_extend,
    CovariantDerivative.derivMetricTensor_apply_eq_extend]
  have hfun :
      (fun y => inner ℝ ((FiberBundle.extend F u) y) ((FiberBundle.extend F v) y)) =
      (fun y => inner ℝ ((FiberBundle.extend F v) y) ((FiberBundle.extend F u) y)) := by
    funext y
    exact real_inner_comm _ _
  rw [hfun]
  rw [real_inner_comm (cov (FiberBundle.extend F u) x X) v]
  rw [real_inner_comm u (cov (FiberBundle.extend F v) x X)]
  ring

section Correction

variable [FiniteDimensional ℝ E]
  [RiemannianBundle (fun x : M => TangentSpace I x)]

/-- The half-nonmetricity correction, with the last bundle index raised by the Riesz map.
Its argument order follows Mathlib's connection convention: bundle value first, tangent
direction second. -/
def correctionAt (cov : CovariantDerivative I F V) (x : M) :
    V x →L[ℝ] TangentSpace I x →L[ℝ] V x := by
  letI : FiniteDimensional ℝ (V x) := VectorBundle.finiteDimensional ℝ F V x
  letI : CompleteSpace (V x) := FiniteDimensional.complete ℝ (V x)
  letI : FiniteDimensional ℝ (TangentSpace I x) :=
    inferInstanceAs (FiniteDimensional ℝ E)
  let toVec := (InnerProductSpace.toDual ℝ (V x)).symm
  let innerMap : V x →ₗ[ℝ] (TangentSpace I x →L[ℝ] V x) :=
    { toFun := fun u => LinearMap.toContinuousLinearMap
        { toFun := fun X => (2 : ℝ)⁻¹ • toVec ((cov.derivMetricTensor x u).flip X)
          map_add' := by
            intro X Y
            simp
          map_smul' := by
            intro c X
            simp
            module }
      map_add' := by
        intro u v
        ext X
        simp
      map_smul' := by
        intro c u
        ext X
        simp
        module }
  exact LinearMap.toContinuousLinearMap innerMap

set_option linter.style.haveILetI false in
/-- The defining Riesz identity for `correctionAt`. -/
theorem inner_correctionAt (cov : CovariantDerivative I F V) (x : M)
    (u v : V x) (X : TangentSpace I x) :
    inner ℝ (correctionAt cov x u X) v =
      (2 : ℝ)⁻¹ * cov.derivMetricTensor x u v X := by
  letI : FiniteDimensional ℝ (V x) := VectorBundle.finiteDimensional ℝ F V x
  letI : CompleteSpace (V x) := FiniteDimensional.complete ℝ (V x)
  change inner ℝ ((2 : ℝ)⁻¹ •
      (InnerProductSpace.toDual ℝ (V x)).symm ((cov.derivMetricTensor x u).flip X)) v = _
  rw [inner_smul_left]
  rw [InnerProductSpace.toDual_symm_apply]
  rfl


/-- Add the half-nonmetricity one-form to a supplied connection. -/
def ofConnection (cov : CovariantDerivative I F V) : CovariantDerivative I F V :=
  cov.addOneForm (correctionAt cov)

variable [IsManifold I 1 M]

set_option linter.unusedSectionVars false in
/-- A `C¹` scalar field has a `C⁰` differential value on every `C⁰` tangent field.

This is a global statement because `ContMDiff.contMDiff_tangentMap` is global.  It is the
scalar part of the nonmetricity-regularity calculation, not a local-frame or Hom-bundle
assembly theorem. -/
theorem contMDiff_mvfderiv_apply_zero
    {f : M → ℝ} {X : Π x : M, TangentSpace I x}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f)
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) 0 (T% X)) :
    ContMDiff I 𝓘(ℝ, ℝ) 0 (fun y ↦ d% f y (X y)) := by
  have htan : ContMDiff I (𝓘(ℝ, ℝ).tangent) 0
      (fun y ↦ tangentMap% f (TotalSpace.mk' E y (X y))) := by
    exact (hf.contMDiff_tangentMap (by norm_num)).comp hX
  have hsnd := contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ) (n := 0)
  convert hsnd.comp htan using 1
  funext y
  rfl

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
set_option linter.style.haveILetI false in
/-- A `C^(n+1)` scalar field has a `C^n` directional derivative along a `C^n` tangent field.

This is the order-parametrized version of `contMDiff_mvfderiv_apply_zero`.  It is a genuine
coordinate-free regularity closure for the scalar differential only; it does not construct a
connection, a Hessian, or a regularity theorem for a metric-correction Hom-bundle section. -/
theorem contMDiff_mvfderiv_apply
    {n : ℕ∞ω} {f : M → ℝ} {X : Π x : M, TangentSpace I x}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (n + 1) f)
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) n (T% X)) :
    ContMDiff I 𝓘(ℝ, ℝ) n (fun y ↦ d% f y (X y)) := by
  have htan : ContMDiff I (𝓘(ℝ, ℝ).tangent) n
      (fun y ↦ tangentMap% f (TotalSpace.mk' E y (X y))) := by
    exact (hf.contMDiff_tangentMap (m := n) le_rfl).comp hX
  have hsnd := contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ) (n := n)
  convert hsnd.comp htan using 1
  funext y
  rfl

/-- For a `C⁰` covariant derivative, the scalar differentiated-metric value is `C⁰` on
globally `C¹` bundle sections and a globally `C⁰` tangent field.

The conclusion is deliberately only a scalar-value theorem.  The correction construction still
needs this fact for local atlas frames and then a local-to-global Hom-bundle reconstruction; this
theorem alone therefore does not discharge `CorrectionActionContMDiff`. -/
theorem contMDiff_derivMetricTensor_apply_zero
    (cov : CovariantDerivative I F V) (hcov : cov.ContMDiffCovariantDerivative 0)
    {σ τ : Π x : M, V x} {X : Π x : M, TangentSpace I x}
    (hσ : ContMDiff I (I.prod 𝓘(ℝ, F)) 1 (T% σ))
    (hτ : ContMDiff I (I.prod 𝓘(ℝ, F)) 1 (T% τ))
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) 0 (T% X)) :
    ContMDiff I 𝓘(ℝ, ℝ) 0
      (fun y ↦ cov.derivMetricTensor y (σ y) (τ y) (X y)) := by
  have hinter : ContMDiff I 𝓘(ℝ, ℝ) 1 (fun y ↦ inner ℝ (σ y) (τ y)) :=
    hσ.inner_bundle hτ
  have hderiv : ContMDiff I 𝓘(ℝ, ℝ) 0
      (fun y ↦ d% (fun z ↦ inner ℝ (σ z) (τ z)) y (X y)) :=
    contMDiff_mvfderiv_apply_zero hinter hX
  have hcovσ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] F)) 0
      (fun y ↦ (TotalSpace.mk' (E →L[ℝ] F) y (cov σ y) :
        TotalSpace (E →L[ℝ] F) (fun x ↦ TangentSpace I x →L[ℝ] V x))) := by
    rw [← contMDiffOn_univ]
    exact hcov.contMDiff.contMDiff (by
      simpa only [contMDiffOn_univ] using (show ContMDiff I (I.prod 𝓘(ℝ, F)) (0 + 1) (T% σ) by
        convert hσ using 1; norm_num))
  have hcovτ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] F)) 0
      (fun y ↦ (TotalSpace.mk' (E →L[ℝ] F) y (cov τ y) :
        TotalSpace (E →L[ℝ] F) (fun x ↦ TangentSpace I x →L[ℝ] V x))) := by
    rw [← contMDiffOn_univ]
    exact hcov.contMDiff.contMDiff (by
      simpa only [contMDiffOn_univ] using (show ContMDiff I (I.prod 𝓘(ℝ, F)) (0 + 1) (T% τ) by
        convert hτ using 1; norm_num))
  have hDXσ : ContMDiff I (I.prod 𝓘(ℝ, F)) 0 (T% fun y ↦ cov σ y (X y)) :=
    hcovσ.clm_bundle_apply hX
  have hDXτ : ContMDiff I (I.prod 𝓘(ℝ, F)) 0 (T% fun y ↦ cov τ y (X y)) :=
    hcovτ.clm_bundle_apply hX
  have hright : ContMDiff I 𝓘(ℝ, ℝ) 0
      (fun y ↦ inner ℝ (cov σ y (X y)) (τ y)) :=
    hDXσ.inner_bundle (hτ.of_le (by norm_num))
  have hleft : ContMDiff I 𝓘(ℝ, ℝ) 0
      (fun y ↦ inner ℝ (σ y) (cov τ y (X y))) :=
    (hσ.of_le (by norm_num)).inner_bundle hDXτ
  convert hderiv.sub (hright.add hleft) using 1
  funext y
  rw [CovariantDerivative.derivMetricTensor_apply _ y]
  · simp only [Pi.add_apply]
    ring
  · exact (hσ y).mdifferentiableAt (by norm_num)
  · exact (hτ y).mdifferentiableAt (by norm_num)

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
set_option linter.style.haveILetI false in
/-- A `C^n` covariant derivative has a `C^n` differentiated-metric scalar value on `C^(n+1)`
bundle sections and a `C^n` tangent field.

This is the exact scalar regularity calculation used by the metric-correction closure.  It
does not assemble the scalar values into a `C^n` Hom-bundle section and therefore does not prove
the `CorrectionActionContMDiff` premise for a chart-assembled connection. -/
theorem contMDiff_derivMetricTensor_apply
    {n : ℕ∞ω} [IsContMDiffRiemannianBundle I (n + 1) F V]
    (cov : CovariantDerivative I F V)
    (hcov : cov.ContMDiffCovariantDerivative n)
    {σ τ : Π x : M, V x} {X : Π x : M, TangentSpace I x}
    (hσ : ContMDiff I (I.prod 𝓘(ℝ, F)) (n + 1) (T% σ))
    (hτ : ContMDiff I (I.prod 𝓘(ℝ, F)) (n + 1) (T% τ))
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) n (T% X)) :
      ContMDiff I 𝓘(ℝ, ℝ) n
      (fun y ↦ cov.derivMetricTensor y (σ y) (τ y) (X y)) := by
  letI : IsContMDiffRiemannianBundle I n F V :=
    IsContMDiffRiemannianBundle.of_le (self_le_add_right n 1)
  have hinter : ContMDiff I 𝓘(ℝ, ℝ) (n + 1) (fun y ↦ inner ℝ (σ y) (τ y)) :=
    hσ.inner_bundle hτ
  have hderiv : ContMDiff I 𝓘(ℝ, ℝ) n
      (fun y ↦ d% (fun z ↦ inner ℝ (σ z) (τ z)) y (X y)) :=
    contMDiff_mvfderiv_apply hinter hX
  have hcovσ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] F)) n
      (fun y ↦ (TotalSpace.mk' (E →L[ℝ] F) y (cov σ y) :
        TotalSpace (E →L[ℝ] F) (fun x ↦ TangentSpace I x →L[ℝ] V x))) := by
    rw [← contMDiffOn_univ]
    exact hcov.contMDiff.contMDiff (by
      simpa only [contMDiffOn_univ] using hσ)
  have hcovτ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] F)) n
      (fun y ↦ (TotalSpace.mk' (E →L[ℝ] F) y (cov τ y) :
        TotalSpace (E →L[ℝ] F) (fun x ↦ TangentSpace I x →L[ℝ] V x))) := by
    rw [← contMDiffOn_univ]
    exact hcov.contMDiff.contMDiff (by
      simpa only [contMDiffOn_univ] using hτ)
  have hDXσ : ContMDiff I (I.prod 𝓘(ℝ, F)) n (T% fun y ↦ cov σ y (X y)) :=
    hcovσ.clm_bundle_apply hX
  have hDXτ : ContMDiff I (I.prod 𝓘(ℝ, F)) n (T% fun y ↦ cov τ y (X y)) :=
    hcovτ.clm_bundle_apply hX
  have hright : ContMDiff I 𝓘(ℝ, ℝ) n
      (fun y ↦ inner ℝ (cov σ y (X y)) (τ y)) :=
    hDXσ.inner_bundle (hτ.of_le (self_le_add_right n 1))
  have hleft : ContMDiff I 𝓘(ℝ, ℝ) n
      (fun y ↦ inner ℝ (σ y) (cov τ y (X y))) :=
    (hσ.of_le (self_le_add_right n 1)).inner_bundle hDXτ
  convert hderiv.sub (hright.add hleft) using 1
  funext y
  rw [CovariantDerivative.derivMetricTensor_apply _ y]
  · simp only [Pi.add_apply]
    ring
  · exact (hσ y).mdifferentiableAt (by simp)
  · exact (hτ y).mdifferentiableAt (by simp)

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
/-- The scalar `C^n` differentiated-metric value is local under eventual equality of the three
fields.  This is the order-parametrized germ bridge needed before applying the regularity theorem
to atlas-frame representatives; it does not assemble a Hom-bundle section or infer regularity of
the frame germs themselves. -/
theorem contMDiffAt_derivMetricTensor_apply_of_eventuallyEq
    {n : ℕ∞ω} [IsContMDiffRiemannianBundle I (n + 1) F V]
    (cov : CovariantDerivative I F V)
    (hcov : cov.ContMDiffCovariantDerivative n)
    {σ τ σ' τ' : Π x : M, V x} {X X' : Π x : M, TangentSpace I x} {x : M}
    (hσ' : ContMDiff I (I.prod 𝓘(ℝ, F)) (n + 1) (T% σ'))
    (hτ' : ContMDiff I (I.prod 𝓘(ℝ, F)) (n + 1) (T% τ'))
    (hX' : ContMDiff I (I.prod 𝓘(ℝ, E)) n (T% X'))
    (hσ : ∀ᶠ y in nhds x, σ y = σ' y)
    (hτ : ∀ᶠ y in nhds x, τ y = τ' y)
    (hX : ∀ᶠ y in nhds x, X y = X' y) :
    ContMDiffAt I 𝓘(ℝ, ℝ) n
      (fun y ↦ cov.derivMetricTensor y (σ y) (τ y) (X y)) x := by
  apply (contMDiff_derivMetricTensor_apply cov hcov hσ' hτ' hX').contMDiffAt
    |>.congr_of_eventuallyEq
  filter_upwards [hσ, hτ, hX] with y hσy hτy hXy
  simp only [hσy, hτy, hXy]

/-- A local `C⁰` differentiated-metric value follows from globally regular representatives of
the three fields on a neighbourhood of the point.

This is the precise germ-localization of
`contMDiff_derivMetricTensor_apply_zero`: it does not claim that a chart frame has such a global
representative.  For the selected atlas frames the extension is used in `correctionActionContMDiff_zero_of_smooth_local_frames`. -/
theorem contMDiffAt_derivMetricTensor_apply_zero_of_eventuallyEq
    (cov : CovariantDerivative I F V) (hcov : cov.ContMDiffCovariantDerivative 0)
    {σ τ σ' τ' : Π x : M, V x} {X X' : Π x : M, TangentSpace I x} {x : M}
    (hσ' : ContMDiff I (I.prod 𝓘(ℝ, F)) 1 (T% σ'))
    (hτ' : ContMDiff I (I.prod 𝓘(ℝ, F)) 1 (T% τ'))
    (hX' : ContMDiff I (I.prod 𝓘(ℝ, E)) 0 (T% X'))
    (hσ : ∀ᶠ y in nhds x, σ y = σ' y)
    (hτ : ∀ᶠ y in nhds x, τ y = τ' y)
    (hX : ∀ᶠ y in nhds x, X y = X' y) :
    ContMDiffAt I 𝓘(ℝ, ℝ) 0
      (fun y ↦ cov.derivMetricTensor y (σ y) (τ y) (X y)) x := by
  apply (contMDiff_derivMetricTensor_apply_zero cov hcov hσ' hτ' hX').contMDiffAt
    |>.congr_of_eventuallyEq
  filter_upwards [hσ, hτ, hX] with y hσy hτy hXy
  simp only [hσy, hτy, hXy]

/-- The `C⁰` differentiated-metric coordinates required by the metric correction are available
at a point once the actual target and tangent atlas-frame germs admit globally regular
representatives there.  The conclusion is exactly the coordinate premise consumed by the already
proved local Riesz/Hom assembly, at order zero.  No global extension theorem is asserted here. -/
theorem contMDiffAt_correction_coordinates_zero_of_frame_germs
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (τ : Trivialization F (π F V)) [τ.IsLinear ℝ]
    (fb : Module.Basis ι ℝ F) (tb : Module.Basis κ ℝ E)
    (cov : CovariantDerivative I F V) (hcov : cov.ContMDiffCovariantDerivative 0)
    {σ : Π x : M, V x} (hσ : ContMDiff I (I.prod 𝓘(ℝ, F)) 1 (T% σ)) {x : M}
    (hframe : ∀ i, ∃ τ' : Π y : M, V y,
      ContMDiff I (I.prod 𝓘(ℝ, F)) 1 (T% τ') ∧
        ∀ᶠ y in nhds x, RiemannianGradient.frame τ fb i y = τ' y)
    (htangent : ∀ j, ∃ X' : Π y : M, TangentSpace I y,
      ContMDiff I (I.prod 𝓘(ℝ, E)) 0 (T% X') ∧
        ∀ᶠ y in nhds x, RiemannianGradient.frame
          (trivializationAt E (TangentSpace I) x) tb j y = X' y) :
    ∀ j, ContMDiffAt I 𝓘(ℝ, ι → ℝ) 0
      (fun y i ↦ (2 : ℝ)⁻¹ * cov.derivMetricTensor y (σ y)
        (RiemannianGradient.frame τ fb i y)
        (RiemannianGradient.frame (trivializationAt E (TangentSpace I) x) tb j y)) x := by
  intro j
  apply contMDiffAt_pi_space.2
  intro i
  rcases hframe i with ⟨τ', hτ', hτeq⟩
  rcases htangent j with ⟨X', hX', hXeq⟩
  have hD : ContMDiffAt I 𝓘(ℝ, ℝ) 0
      (fun y ↦ cov.derivMetricTensor y (σ y)
        (RiemannianGradient.frame τ fb i y)
        (RiemannianGradient.frame (trivializationAt E (TangentSpace I) x) tb j y)) x :=
    contMDiffAt_derivMetricTensor_apply_zero_of_eventuallyEq cov hcov hσ hτ' hX'
      (Filter.Eventually.of_forall fun _ ↦ rfl) hτeq hXeq
  change ContMDiffAt I 𝓘(ℝ, ℝ) 0
    ((fun _ : M ↦ (2 : ℝ)⁻¹) * fun y ↦ cov.derivMetricTensor y (σ y)
      (RiemannianGradient.frame τ fb i y)
      (RiemannianGradient.frame (trivializationAt E (TangentSpace I) x) tb j y)) x
  exact (contMDiffAt_const (I := I) (I' := 𝓘(ℝ, ℝ)) (n := 0)
    (c := (2 : ℝ)⁻¹) (x := x)).mul hD


/-- The precise action-regularity obligation for the half-nonmetricity correction.

Keeping this premise as a named predicate lets later constructions compose regularity closures
with the Hom-bundle/Riesz calculation kept as an explicit premise. It is not an assertion that
the predicate holds. -/
def CorrectionActionContMDiff
    (n : ℕ∞ω) (cov : CovariantDerivative I F V) : Prop :=
  ∀ ⦃σ : Π x : M, V x⦄, CMDiff[Set.univ] (n + 1) (T% σ) →
    letI Aσ (x : M) : TotalSpace (E →L[ℝ] F)
        (fun x ↦ TangentSpace I x →L[ℝ] V x) := ⟨x, correctionAt cov x (σ x)⟩
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] F)) n Aσ

omit [IsManifold I 1 M] in
/-- Local `C^n` Riesz raising for the metric correction applied to one tangent field.  The
non-metricity coordinates in a local frame are the sole analytic input: the conclusion does not
claim that a regular connection supplies those coordinates, nor does it assemble the resulting
values into a smooth Hom-bundle section. -/
theorem contMDiffAt_correctionAt_apply_of_contMDiff_frame
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (τ : Trivialization F (π F V)) [τ.IsLinear ℝ] (fb : Module.Basis ι ℝ F)
    {n : ℕ∞ω} [IsContMDiffRiemannianBundle I n F V]
    (cov : CovariantDerivative I F V) {σ : Π x : M, V x}
    {Y : Π x : M, TangentSpace I x} {x : M} (hx : x ∈ τ.baseSet)
    (hframe : ∀ i, ContMDiffAt I (I.prod 𝓘(ℝ, F)) n
      (fun y ↦ (RiemannianGradient.frame τ fb i y : TotalSpace F V)) x)
    (hcoords : ContMDiffAt I 𝓘(ℝ, ι → ℝ) n
      (fun y i ↦ (2 : ℝ)⁻¹ * cov.derivMetricTensor y (σ y)
        (RiemannianGradient.frame τ fb i y) (Y y)) x) :
    ContMDiffAt I (I.prod 𝓘(ℝ, F)) n
      (fun y ↦ (correctionAt cov y (σ y) (Y y) : TotalSpace F V)) x := by
  apply RiemannianGradient.contMDiffAt_gradient_of_contMDiff_frame_manifold τ fb I hx
    (X := fun y ↦ correctionAt cov y (σ y) (Y y))
    (c := fun y i ↦ (2 : ℝ)⁻¹ * cov.derivMetricTensor y (σ y)
      (RiemannianGradient.frame τ fb i y) (Y y))
  · intro y i
    exact (inner_correctionAt cov y (σ y) (RiemannianGradient.frame τ fb i y) (Y y)).symm
  · exact hframe
  · exact hcoords

set_option linter.style.haveILetI false in
/-- Local Hom-bundle assembly for the metric correction.  Smoothness is reduced, without any
hidden connection-regularity claim, to the displayed coordinates of the differentiated metric
tensor on a target frame and on the canonical source tangent frame. -/
theorem contMDiffAt_correctionAt_of_contMDiff_frame_coordinates
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (τ : Trivialization F (π F V)) [τ.IsLinear ℝ] [MemTrivializationAtlas τ]
    (fb : Module.Basis ι ℝ F) (tb : Module.Basis κ ℝ E)
    {n : ℕ∞ω} [IsManifold I (n + 1) M] [ContMDiffVectorBundle n F V I]
    [IsContMDiffRiemannianBundle I n F V]
    (cov : CovariantDerivative I F V) {σ : Π x : M, V x} {x : M} (hx : x ∈ τ.baseSet)
    (hcoords : ∀ j, ContMDiffAt I 𝓘(ℝ, ι → ℝ) n
      (fun y i ↦ (2 : ℝ)⁻¹ * cov.derivMetricTensor y (σ y)
        (RiemannianGradient.frame τ fb i y)
        (RiemannianGradient.frame (trivializationAt E (TangentSpace I) x) tb j y)) x) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] F)) n
      (fun y ↦ (TotalSpace.mk' (E →L[ℝ] F) y (correctionAt cov y (σ y)))) x := by
  letI : ContMDiffVectorBundle n E (TangentSpace I) I :=
    TangentBundle.contMDiffVectorBundle (I := I) (M := M) (n := n)
  apply RiemannianGradient.contMDiffAt_hom_of_contMDiff_apply_frame
    (G := E) (W := TangentSpace I) (gb := tb) I
  intro j
  apply contMDiffAt_correctionAt_apply_of_contMDiff_frame τ fb cov hx
    (Y := fun y ↦ RiemannianGradient.frame (trivializationAt E (TangentSpace I) x) tb j y)
  · intro i
    exact RiemannianGradient.contMDiffAt_frame_of_mem τ fb I hx i
  · exact hcoords j

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I 1 M] in
/-- Constant scalar multiplication preserves a local finite-coordinate `ContMDiffAt` family.
Keeping this elementary conversion in the generic vector-bundle context avoids reopening tangent
bundle instance choices when the non-metricity coordinates are used by a later specialization. -/
theorem contMDiffAt_const_smul_pi {ι : Type*} [Fintype ι] {n : ℕ∞ω}
    {x : M} {f : M → ι → ℝ} (c : ℝ)
    (hf : ContMDiffAt I 𝓘(ℝ, ι → ℝ) n f x) :
    ContMDiffAt I 𝓘(ℝ, ι → ℝ) n (fun y i ↦ c * f y i) x := by
  apply contMDiffAt_pi_space.2
  intro i
  change ContMDiffAt I 𝓘(ℝ, ℝ) n ((fun _ : M ↦ c) * fun y ↦ f y i) x
  exact (contMDiffAt_const (I := I) (I' := 𝓘(ℝ, ℝ)) (n := n) (c := c) (x := x)).mul
    (contMDiffAt_pi_space.1 hf i)

set_option linter.style.haveILetI false in
/-- The metric-correction action premise follows from local non-metricity coordinates on actual
target and tangent frames.  This is a local-to-global packaging of the preceding Hom theorem;
it deliberately leaves the coordinate premise as an input rather than claiming it from an
arbitrary covariant derivative. -/
theorem correctionActionContMDiff_of_local_frame_coordinates
    {n : ℕ∞ω} [IsManifold I (n + 1) M] [ContMDiffVectorBundle n F V I]
    [IsContMDiffRiemannianBundle I n F V] (cov : CovariantDerivative I F V)
    (hcoords : ∀ ⦃σ : Π x : M, V x⦄, CMDiff[Set.univ] (n + 1) (T% σ) → ∀ x,
      ∃ (ι κ : Type) (_ : Fintype ι) (_ : DecidableEq ι) (_ : Fintype κ) (_ : DecidableEq κ)
        (τ : Trivialization F (π F V)) (_ : τ.IsLinear ℝ) (_ : MemTrivializationAtlas τ)
        (fb : Module.Basis ι ℝ F) (tb : Module.Basis κ ℝ E), x ∈ τ.baseSet ∧
          ∀ j, ContMDiffAt I 𝓘(ℝ, ι → ℝ) n
            (fun y i ↦ (2 : ℝ)⁻¹ * cov.derivMetricTensor y (σ y)
              (RiemannianGradient.frame τ fb i y)
              (RiemannianGradient.frame (trivializationAt E (TangentSpace I) x) tb j y)) x) :
    CorrectionActionContMDiff n cov := by
  intro σ hσ x
  rcases hcoords hσ x with ⟨ι, κ, hι, hδι, hκ, hδκ, τ, hτlin, hτatlas, fb, tb, hx, hcoord⟩
  letI : Fintype ι := hι
  letI : DecidableEq ι := hδι
  letI : Fintype κ := hκ
  letI : DecidableEq κ := hδκ
  letI : τ.IsLinear ℝ := hτlin
  letI : MemTrivializationAtlas τ := hτatlas
  exact contMDiffAt_correctionAt_of_contMDiff_frame_coordinates τ fb tb cov hx hcoord


set_option linter.style.haveILetI false in
/-- At order zero, the metric-correction action premise follows from regular global germs of the
actual local target and tangent frames.  This consumes the localized scalar `Dg` bridge above and
the existing Riesz/Hom reconstruction.  It leaves the frame-germ extension hypothesis explicit;
in particular it does not claim a global extension theorem for arbitrary atlas frames. -/
theorem correctionActionContMDiff_zero_of_frame_germs
    (cov : CovariantDerivative I F V) (hcov : cov.ContMDiffCovariantDerivative 0)
    (hgerms : ∀ ⦃σ : Π x : M, V x⦄, CMDiff[Set.univ] 1 (T% σ) → ∀ x,
      ∃ (ι κ : Type) (_ : Fintype ι) (_ : DecidableEq ι) (_ : Fintype κ) (_ : DecidableEq κ)
        (τ : Trivialization F (π F V)) (_ : τ.IsLinear ℝ) (_ : MemTrivializationAtlas τ)
        (fb : Module.Basis ι ℝ F) (tb : Module.Basis κ ℝ E), x ∈ τ.baseSet ∧
          (∀ i, ∃ τ' : Π y : M, V y,
            ContMDiff I (I.prod 𝓘(ℝ, F)) 1 (T% τ') ∧
              ∀ᶠ y in nhds x, RiemannianGradient.frame τ fb i y = τ' y) ∧
          (∀ j, ∃ X' : Π y : M, TangentSpace I y,
            ContMDiff I (I.prod 𝓘(ℝ, E)) 0 (T% X') ∧
              ∀ᶠ y in nhds x, RiemannianGradient.frame
                (trivializationAt E (TangentSpace I) x) tb j y = X' y)) :
    CorrectionActionContMDiff 0 cov := by
  let _ : IsManifold I (0 + 1) M := by
    norm_num
    infer_instance
  apply correctionActionContMDiff_of_local_frame_coordinates (n := 0) cov
  intro σ hσ x
  rcases hgerms hσ x with
    ⟨ι, κ, hι, hδι, hκ, hδκ, τ, hτlin, hτatlas, fb, tb, hx, hframe, htangent⟩
  letI : Fintype ι := hι
  letI : DecidableEq ι := hδι
  letI : Fintype κ := hκ
  letI : DecidableEq κ := hδκ
  letI : τ.IsLinear ℝ := hτlin
  letI : MemTrivializationAtlas τ := hτatlas
  refine ⟨ι, κ, hι, hδι, hκ, hδκ, τ, hτlin, hτatlas, fb, tb, hx, ?_⟩
  have hσ' : ContMDiff I (I.prod 𝓘(ℝ, F)) 1 (T% σ) := by
    rw [← contMDiffOn_univ]
    exact hσ
  intro j
  exact contMDiffAt_correction_coordinates_zero_of_frame_germs τ fb tb cov hcov hσ'
    hframe htangent j

set_option linter.unusedVariables false in
set_option linter.style.haveILetI false in
/-- On a Hausdorff smooth manifold, the frame-germ premise is discharged by the bump-extension
theorem for the selected local atlas frames.  The remaining input merely chooses the local target
and tangent frames; no arbitrary global frame is assumed. -/
theorem correctionActionContMDiff_zero_of_smooth_local_frames
    [T2Space M] [IsManifold I ∞ M]
    (cov : CovariantDerivative I F V) (hcov : cov.ContMDiffCovariantDerivative 0)
    (hframes : ∀ ⦃σ : Π x : M, V x⦄, CMDiff[Set.univ] 1 (T% σ) → ∀ x,
      ∃ (ι κ : Type) (_ : Fintype ι) (_ : DecidableEq ι) (_ : Fintype κ) (_ : DecidableEq κ)
        (τ : Trivialization F (π F V)) (_ : τ.IsLinear ℝ) (_ : MemTrivializationAtlas τ)
        (fb : Module.Basis ι ℝ F) (tb : Module.Basis κ ℝ E), x ∈ τ.baseSet) :
    CorrectionActionContMDiff 0 cov := by
  apply correctionActionContMDiff_zero_of_frame_germs cov hcov
  intro σ hσ x
  rcases hframes hσ x with ⟨ι, κ, hι, hδι, hκ, hδκ, τ, hτlin, hτatlas, fb, tb, hx⟩
  letI : Fintype ι := hι
  letI : DecidableEq ι := hδι
  letI : Fintype κ := hκ
  letI : DecidableEq κ := hδκ
  letI : τ.IsLinear ℝ := hτlin
  letI : MemTrivializationAtlas τ := hτatlas
  refine ⟨ι, κ, hι, hδι, hκ, hδκ, τ, hτlin, hτatlas, fb, tb, hx, ?_, ?_⟩
  · intro i
    exact RiemannianGradient.exists_contMDiff_global_germ_frame_of_mem τ fb I hx i
  · intro j
    exact RiemannianGradient.exists_contMDiff_global_germ_frame_of_mem
      (trivializationAt E (TangentSpace I) x) tb I
      (mem_baseSet_trivializationAt E (TangentSpace I) x) j

set_option linter.style.haveILetI false in
/-- A finite-dimensional vector bundle has canonical local atlas data at every point, so on a
Hausdorff smooth manifold the bump-extension bridge gives the order-zero metric-correction action
for every `C⁰` supplied connection.  This proves only the metric-correction action; the contorsion action is treated in `SteklovLean.TangentContorsion` (`contorsionActionContMDiff_zero_of_smooth`). -/
theorem correctionActionContMDiff_zero_of_smooth
    [T2Space M] [IsManifold I ∞ M]
    (cov : CovariantDerivative I F V) (hcov : cov.ContMDiffCovariantDerivative 0) :
    CorrectionActionContMDiff 0 cov := by
  apply correctionActionContMDiff_zero_of_smooth_local_frames cov hcov
  intro σ hσ x
  let τ := trivializationAt F V x
  let fb : Module.Basis (Fin (Module.finrank ℝ F)) ℝ F := Module.finBasis ℝ F
  let tb : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E := Module.finBasis ℝ E
  refine ⟨Fin (Module.finrank ℝ F), Fin (Module.finrank ℝ E), inferInstance, inferInstance,
    inferInstance, inferInstance, τ, inferInstance, inferInstance, fb, tb, ?_⟩
  exact mem_baseSet_trivializationAt F V x


/-- A metric correction preserves `C^n` connection regularity once its action on every
`C^(n+1)` section is itself `C^n`.  This is a closure theorem only: the theorem assumes the displayed premise for `correctionAt`; for order zero it is proved in `correctionActionContMDiff_zero_of_smooth`. -/
theorem ofConnection_contMDiffCovariantDerivative
    (n : ℕ∞ω) (cov : CovariantDerivative I F V)
    (hcov : cov.ContMDiffCovariantDerivative n)
    (hcorr : ∀ ⦃σ : Π x : M, V x⦄, CMDiff[Set.univ] (n + 1) (T% σ) →
      letI Aσ (x : M) : TotalSpace (E →L[ℝ] F)
          (fun x ↦ TangentSpace I x →L[ℝ] V x) := ⟨x, correctionAt cov x (σ x)⟩
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] F)) n Aσ) :
    (ofConnection cov).ContMDiffCovariantDerivative n := by
  constructor
  constructor
  intro σ hσ
  simpa only [ofConnection, CovariantDerivative.addOneForm, Pi.add_apply] using
    (hcov.contMDiff.contMDiff hσ).add_section (hcorr hσ).contMDiffOn

/-- Named-predicate form of `ofConnection_contMDiffCovariantDerivative`.

This theorem is only a closure rule. In particular, the theorem assumes `CorrectionActionContMDiff`. -/
theorem ofConnection_contMDiffCovariantDerivative_of_action
    (n : ℕ∞ω) (cov : CovariantDerivative I F V)
    (hcov : cov.ContMDiffCovariantDerivative n)
    (hcorr : CorrectionActionContMDiff n cov) :
    (ofConnection cov).ContMDiffCovariantDerivative n :=
  ofConnection_contMDiffCovariantDerivative n cov hcov hcorr

/-- `ofConnection cov` is compatible with the given Riemannian bundle metric. -/
theorem ofConnection_isMetricCompatible (cov : CovariantDerivative I F V) :
    (ofConnection cov).IsMetricCompatible := by
  rw [CovariantDerivative.isMetricCompatible_iff]
  intro x X σ τ hX hσ hτ
  have hQ := CovariantDerivative.derivMetricTensor_apply (cov := cov) (X := X) x hσ hτ
  have hsym := congr($(derivMetricTensor_symm cov x (σ x) (τ x)) (X x))
  have hcorr2 :
      inner ℝ (σ x) (correctionAt cov x (τ x) (X x)) =
        (2 : ℝ)⁻¹ * cov.derivMetricTensor x (τ x) (σ x) (X x) := by
    rw [real_inner_comm]
    exact inner_correctionAt cov x (τ x) (σ x) (X x)
  change d% (fun y => inner ℝ (σ y) (τ y)) x (X x) =
    inner ℝ (cov σ x (X x) + correctionAt cov x (σ x) (X x)) (τ x) +
      inner ℝ (σ x) (cov τ x (X x) + correctionAt cov x (τ x) (X x))
  rw [inner_add_left, inner_add_right, inner_correctionAt, hcorr2]
  norm_num at *
  linarith

end Correction

end SteklovLean.MetricConnection

section AxiomCheck


end AxiomCheck
