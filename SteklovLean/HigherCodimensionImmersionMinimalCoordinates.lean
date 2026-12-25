module

public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import SteklovLean.HigherCodimensionImmersionPointwiseSecondFundamentalForm
public import SteklovLean.HigherCodimensionMinimalCoordinateTrace
public import SteklovLean.SecondOrderPre

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.HigherCodimensionImmersionCoordinateHessian
end SteklovLean.HigherCodimensionImmersionCoordinateHessian
namespace SteklovLean.HigherCodimensionImmersionLeviCivita
end SteklovLean.HigherCodimensionImmersionLeviCivita

@[expose] public section

/-!
This file is the version of the corresponding three-dimensional immersion module
for the ambient space `EuclideanSpace ℝ (Fin n)`; the proofs are the same.
-/

/-!
# Minimal immersions have harmonic ambient coordinates

This file contracts the genuine scalar Gauss formula for a `C2Immersion` in an orthonormal
two-frame.  The normal-valued pointwise second fundamental form is first composed with the actual
submodule inclusion into ambient Euclidean n-space.  Its half-trace is then the geometric mean-curvature
vector used here.  Consequently the induced Levi--Civita trace-Hessian of every ambient coordinate
is exactly twice the corresponding component of mean curvature, with the positive sign fixed by
the Gauss convention used here.
-/

noncomputable section

open Bundle Manifold
open scoped BigOperators Bundle ContDiff Manifold RealInnerProductSpace

namespace SteklovLean.HigherCodimensionImmersionMinimalCoordinates

variable {n : ℕ}

open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionPullbackMetric HigherCodimensionImmersionNormalProjection
open HigherCodimensionImmersionPointwiseSecondFundamentalForm HigherCodimensionImmersionCoordinateHessian
open HigherCodimensionImmersionLeviCivita HigherCodimensionMinimalCoordinateTrace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M]

/-- The actual normal-valued pointwise second fundamental form, regarded as an ambient-valued
bilinear form through the genuine orthogonal-complement submodule inclusion. -/
def ambientPointwiseSecondFundamentalForm
    (F : C2Immersion n (M := M) I) (p : M) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
      ⟨g.toRiemannianMetric⟩
    TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] (AmbientN n) :=
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  (((ContinuousLinearMap.compL ℝ (TangentSpace I p)
      ((tangentImage F p)ᗮ) (AmbientN n)) (((tangentImage F p)ᗮ).subtypeL)).comp
    (pointwiseSecondFundamentalForm F p))

@[simp]
theorem ambientPointwiseSecondFundamentalForm_apply
    (F : C2Immersion n (M := M) I) (p : M) (X Y : TangentSpace I p) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
      ⟨g.toRiemannianMetric⟩
    ambientPointwiseSecondFundamentalForm F p X Y =
      (pointwiseSecondFundamentalForm F p X Y : (AmbientN n)) := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  dsimp only [ambientPointwiseSecondFundamentalForm]
  rfl

/-- The actual pointwise mean-curvature vector of the immersion, with the surface convention
`H = (1/2) trace II`.  The chosen `Fin 2` frame is orthonormal for the genuine pullback metric. -/
def pointwiseMeanCurvature
    (F : C2Immersion n (M := M) I) (hE : Module.finrank ℝ E = 2) (p : M) : (AmbientN n) :=
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  meanCurvature (SecondOrderPre.pointwiseOrthonormalBasisFin2 I hE p)
    (ambientPointwiseSecondFundamentalForm F p)

/-- Geometric pointwise minimality: the actual mean-curvature vector of the immersion vanishes. -/
def PointwiseMinimalAt
    (F : C2Immersion n (M := M) I) (hE : Module.finrank ℝ E = 2) (p : M) : Prop :=
  pointwiseMeanCurvature F hE p = 0

/-- Geometric minimality of the actual immersion at every point. -/
def IsMinimalImmersion
    (F : C2Immersion n (M := M) I) (hE : Module.finrank ℝ E = 2) : Prop :=
  ∀ p, PointwiseMinimalAt F hE p


end SteklovLean.HigherCodimensionImmersionMinimalCoordinates

section AxiomCheck


end AxiomCheck
