module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Geometry.Manifold.Immersion
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Tactic
public import SteklovLean.Palomar.Realization.Definitions

@[expose] public section

/-! Mathlib-only topology/end statements; the geometric construction and article bridge remain open. -/
open scoped ContDiff ContMDiff Manifold RealInnerProductSpace
noncomputable section
namespace RealizationChallenge
open Manifold


theorem SurfaceImmersion.contMDiff_two {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold SurfaceModel ∞ M]
    (X : SurfaceImmersion M) :
    ContMDiff SurfaceModel 𝓘(ℝ, Space) 2 X.toFun :=
  X.isImmersion.contMDiff.of_le (by simp)


namespace ExteriorFreeBoundaryPointData

variable {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold SurfaceModel ∞ M]
    {X : SurfaceImmersion M} {p : M}
    (G : ExteriorFreeBoundaryPointData X p)


end ExteriorFreeBoundaryPointData


namespace ExteriorImmersionData

variable {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold SurfaceModel ∞ M]
    {X : SurfaceImmersion M} (G : ExteriorImmersionData X)

end ExteriorImmersionData


/-- A homeomorphism induces a linear equivalence on first rational singular homology through the actual singular-homology functor. -/
def firstHomologyHomeomorph {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    (e : M ≃ₜ N) : FirstHomology M ≃ₗ[ℚ] FirstHomology N :=
  (((AlgebraicTopology.singularHomologyFunctor.{0} (ModuleCat.{0} ℚ) 1).obj
    (ModuleCat.of ℚ ℚ)).mapIso (TopCat.isoOfHomeo e)).toLinearEquiv
/-- The rational homological genus is invariant under homeomorphism. -/
theorem homologicalGenus_homeomorph {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    (e : M ≃ₜ N) (g : ℕ) : HasHomologicalGenus M g ↔ HasHomologicalGenus N g := by
  constructor
  · rintro ⟨h⟩
    exact ⟨(firstHomologyHomeomorph e).symm.trans h⟩
  · rintro ⟨h⟩
    exact ⟨(firstHomologyHomeomorph e).trans h⟩
/-! ### Compactification and disk capping

Topological data only: a compact connected Hausdorff carrier with `b`
disjoint embedded boundary circles and `ℓ` distinct punctures off the boundary.
It does not identify the carrier with a minimal immersion's compactification.
-/


namespace MarkedCompactificationData

variable {M : Type} [TopologicalSpace M] [CompactSpace M]
  [ConnectedSpace M] [T2Space M] {ℓ b : ℕ}


end MarkedCompactificationData
namespace MarkedCompactificationData
variable {K : Type} [TopologicalSpace K] [CompactSpace K]
  [ConnectedSpace K] [T2Space K] {ℓ b : ℕ}

end MarkedCompactificationData

namespace SurfaceCompactification

variable {M : Type} [TopologicalSpace M]
  [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold SurfaceModel ∞ M] {X : SurfaceImmersion M}
  {K : Type} [TopologicalSpace K] [CompactSpace K] [ConnectedSpace K]
  [T2Space K] {ℓ b : ℕ} {D : MarkedCompactificationData K ℓ b}
  (C : SurfaceCompactification X D)

end SurfaceCompactification


/-! ### Curvature density and finite total curvature

The density is the squared Hilbert--Schmidt norm of the normal Hessian, evaluated
in the Gram--Schmidt frame for the induced metric. Proper injectivity makes the
ambient image an embedded surface; integrating against its two-dimensional
Hausdorff measure is the geometric surface-area convention (the normalization
of Hausdorff measure does not affect finiteness).

The derivatives are taken within the model half-space. Differentiating the total
extension of a boundary chart would instead differentiate its clamped extension
outside the half-space, which is not the manifold-with-boundary derivative.
-/


theorem chartFrameE₁_ne_zero : chartFrameE₁ ≠ (0 : Plane) := by
  intro h
  have := congrArg (fun x : Plane => x 0) h
  simp [chartFrameE₁] at this

theorem chartFrameW_ne_zero (D : Plane →L[ℝ] Space) : chartFrameW D ≠ 0 := by
  intro h
  have h0 := congrArg (fun x : Plane => x 0) h
  have h1 := congrArg (fun x : Plane => x 1) h
  simp [chartFrameW, chartFrameE₁, chartFrameE₂] at h0 h1

theorem chartDifferential_frame_denominators_pos (D : Plane →L[ℝ] Space)
    (hD : Function.Injective D) :
    0 < ‖D chartFrameE₁‖ ∧ 0 < ‖D (chartFrameW D)‖ := by
  constructor
  · apply norm_pos_iff.mpr
    intro h
    exact chartFrameE₁_ne_zero (hD (by simpa using h))
  · apply norm_pos_iff.mpr
    intro h
    exact chartFrameW_ne_zero D (hD (by simpa using h))

theorem chartFrameFirst_unit (D : Plane →L[ℝ] Space)
    (hD : Function.Injective D) : ‖D (chartFrameFirst D)‖ = 1 := by
  have hu := (chartDifferential_frame_denominators_pos D hD).1
  simp [chartFrameFirst, ne_of_gt hu, map_smul, norm_smul]

theorem chartFrameSecond_unit (D : Plane →L[ℝ] Space)
    (hD : Function.Injective D) : ‖D (chartFrameSecond D)‖ = 1 := by
  have hw := (chartDifferential_frame_denominators_pos D hD).2
  simp [chartFrameSecond, ne_of_gt hw, map_smul, norm_smul]

theorem chartFrameFirstSecond_orthogonal (D : Plane →L[ℝ] Space)
    (hD : Function.Injective D) :
    inner ℝ (D (chartFrameFirst D)) (D (chartFrameSecond D)) = 0 := by
  have hu := (chartDifferential_frame_denominators_pos D hD).1
  have hw := (chartDifferential_frame_denominators_pos D hD).2
  have hbase : inner ℝ (D chartFrameE₁) (D (chartFrameW D)) = 0 := by
    simp [chartFrameW, chartFrameE₂, chartFrameE₁, map_sub, map_smul,
      inner_sub_right, inner_smul_right]
    field_simp [ne_of_gt hu]
    apply mul_eq_zero.mpr
    right
    change 1 - ‖D chartFrameE₁‖ / ‖D chartFrameE₁‖ = 0
    rw [div_self (ne_of_gt hu)]
    simp
  simp [chartFrameFirst, chartFrameSecond, ne_of_gt hu, ne_of_gt hw,
    map_smul, inner_smul_left, inner_smul_right, hbase]


theorem chartDifferential_orthonormalChartCoords_first_unit {M : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold SurfaceModel ∞ M] (X : SurfaceImmersion M) (p : M)
    (hD : Function.Injective (chartDifferential X p)) :
    ‖chartDifferential X p (orthonormalChartCoords X p 0)‖ = 1 := by
  simpa [orthonormalChartCoords] using chartFrameFirst_unit (chartDifferential X p) hD

theorem chartDifferential_orthonormalChartCoords_second_unit {M : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold SurfaceModel ∞ M] (X : SurfaceImmersion M) (p : M)
    (hD : Function.Injective (chartDifferential X p)) :
    ‖chartDifferential X p (orthonormalChartCoords X p 1)‖ = 1 := by
  simpa [orthonormalChartCoords] using chartFrameSecond_unit (chartDifferential X p) hD

theorem chartDifferential_orthonormalChartCoords_orthogonal {M : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold SurfaceModel ∞ M] (X : SurfaceImmersion M) (p : M)
    (hD : Function.Injective (chartDifferential X p)) :
    inner ℝ (chartDifferential X p (orthonormalChartCoords X p 0))
      (chartDifferential X p (orthonormalChartCoords X p 1)) = 0 := by
  simpa [orthonormalChartCoords] using
    chartFrameFirstSecond_orthogonal (chartDifferential X p) hD


theorem curvatureDensityOnImage_eq_of_value {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold SurfaceModel ∞ M]
    (X : SurfaceImmersion M) (G : ExteriorImmersionData X)
    {p : M} {y : Space} (h : X.toFun p = y) :
    curvatureDensityOnImage X G y = chartSecondFundamentalNormSq X p := by
  classical
  have hy : y ∈ Set.range X.toFun := ⟨p, h⟩
  rw [curvatureDensityOnImage, dif_pos hy]
  congr 1
  apply G.injective
  calc
    X.toFun (Classical.choose hy) = y := Classical.choose_spec hy
    _ = X.toFun p := h.symm


end RealizationChallenge
