module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

/-!
# Scalar coefficient in the conformal compactification metric

This file formalizes the scalar part of the metric construction in
`lem:compactification`.  If an end metric is written as `μ |dζ|²` and `χ` is
a cutoff, then the metric used across the filled puncture has coefficient

`μHat = χ + (1 - χ) μ`.

The results below retain all facts needed by the geometric gluing step:
smoothness, strict positivity, equality to the flat coefficient where
`χ = 1`, equality to the original coefficient where `χ = 0`, and the
positive smooth conformal multiplier `μHat / μ` on the punctured chart.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Metric Set Topology
open scoped Manifold

namespace SteklovLean.ConformalMetricPatching

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The coefficient of the patched metric in a conformal end coordinate. -/
def patchedCoefficient (χ μ : E → ℝ) (x : E) : ℝ :=
  χ x + (1 - χ x) * μ x

/-- The multiplier relating the patched metric to the original metric. -/
def conformalMultiplier (χ μ : E → ℝ) (x : E) : ℝ :=
  patchedCoefficient χ μ x / μ x

@[simp]
theorem patchedCoefficient_eq_one_of_eq_one {χ μ : E → ℝ} {x : E}
    (hχ : χ x = 1) :
    patchedCoefficient χ μ x = 1 := by
  simp [patchedCoefficient, hχ]

@[simp]
theorem patchedCoefficient_eq_original_of_eq_zero {χ μ : E → ℝ} {x : E}
    (hχ : χ x = 0) :
    patchedCoefficient χ μ x = μ x := by
  simp [patchedCoefficient, hχ]

/-- A convex interpolation between `1` and a positive coefficient remains
strictly positive, including both endpoints of the cutoff interval. -/
theorem patchedCoefficient_pos {χ μ : E → ℝ} {x : E}
    (hχ0 : 0 ≤ χ x) (hχ1 : χ x ≤ 1) (hμ : 0 < μ x) :
    0 < patchedCoefficient χ μ x := by
  by_cases hχ : χ x = 1
  · simp [patchedCoefficient, hχ]
  · have hχlt : χ x < 1 := lt_of_le_of_ne hχ1 hχ
    exact add_pos_of_nonneg_of_pos hχ0
      (mul_pos (sub_pos.mpr hχlt) hμ)

/-- Smooth cutoff and end coefficients give a smooth patched coefficient. -/
theorem contDiffOn_patchedCoefficient {n : WithTop ℕ∞} {χ μ : E → ℝ}
    {s : Set E} (hχ : ContDiffOn ℝ n χ s) (hμ : ContDiffOn ℝ n μ s) :
    ContDiffOn ℝ n (patchedCoefficient χ μ) s := by
  exact hχ.add ((contDiffOn_const.sub hχ).mul hμ)

/-- On the punctured chart the quotient by the original coefficient is a
smooth function. -/
theorem contDiffOn_conformalMultiplier {n : WithTop ℕ∞} {χ μ : E → ℝ}
    {s : Set E} (hχ : ContDiffOn ℝ n χ s) (hμ : ContDiffOn ℝ n μ s)
    (hμ0 : ∀ x ∈ s, μ x ≠ 0) :
    ContDiffOn ℝ n (conformalMultiplier χ μ) s := by
  exact (contDiffOn_patchedCoefficient hχ hμ).div hμ hμ0

/-- The conformal multiplier is positive wherever the original coefficient
is positive and the cutoff takes values in `[0,1]`. -/
theorem conformalMultiplier_pos {χ μ : E → ℝ} {x : E}
    (hχ0 : 0 ≤ χ x) (hχ1 : χ x ≤ 1) (hμ : 0 < μ x) :
    0 < conformalMultiplier χ μ x := by
  exact div_pos (patchedCoefficient_pos hχ0 hχ1 hμ) hμ

/-- Exact pointwise relation `μHat = φ μ` used to identify the patched
metric as a conformal rescaling of the original one. -/
theorem conformalMultiplier_mul_original {χ μ : E → ℝ} {x : E}
    (hμ : μ x ≠ 0) :
    conformalMultiplier χ μ x * μ x = patchedCoefficient χ μ x := by
  simp [conformalMultiplier, hμ]

@[simp]
theorem conformalMultiplier_eq_one_of_eq_zero {χ μ : E → ℝ} {x : E}
    (hχ : χ x = 0) (hμ : μ x ≠ 0) :
    conformalMultiplier χ μ x = 1 := by
  simp [conformalMultiplier, patchedCoefficient, hχ, hμ]


/-- Equality of the cutoff to one on a neighbourhood makes the patched
coefficient identically flat on that same neighbourhood. -/
theorem eventuallyEq_patchedCoefficient_one {χ μ : E → ℝ} {l : Filter E}
    (hχ : χ =ᶠ[l] 1) :
    patchedCoefficient χ μ =ᶠ[l] 1 := by
  filter_upwards [hχ] with x hx
  exact patchedCoefficient_eq_one_of_eq_one hx


/-- A strengthened version of the cutoff lemma used elsewhere in the
project, retaining the essential range condition `0 ≤ χ ≤ 1`. -/
theorem exists_contDiff_cutoff_one_on_compact_subset_open_Icc
    [FiniteDimensional ℝ E] {U K : Set E} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : E → ℝ,
      ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) χ ∧
      HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      (∀ᶠ z in 𝓝ˢ K, χ z = 1) ∧
      (∀ z, χ z ∈ Icc (0 : ℝ) 1) := by
  rcases exists_compact_closed_between hK hU hKU with
    ⟨L, hLc, hLclosed, hKL, hLU⟩
  rcases exists_contMDiffMap_one_nhds_of_subset_interior
      (𝓘(ℝ, E)) hK.isClosed hKL (n := (⊤ : ℕ∞)) with
    ⟨χ, hχone, hχzero, hχrange⟩
  have hsupport : Function.support (χ : E → ℝ) ⊆ L := by
    intro z hz
    by_contra hzL
    exact hz (hχzero z hzL)
  have hχsupp : tsupport (χ : E → ℝ) ⊆ L :=
    closure_minimal hsupport hLclosed
  exact ⟨χ, χ.contMDiff.contDiff, HasCompactSupport.intro hLc hχzero,
    hχsupp.trans hLU, hχone, hχrange⟩


end SteklovLean.ConformalMetricPatching

section AxiomCheck

open SteklovLean.ConformalMetricPatching


end AxiomCheck
