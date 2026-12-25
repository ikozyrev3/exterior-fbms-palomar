module

public import Mathlib.Analysis.Distribution.Sobolev
public import SteklovLean.BoundaryInteriorAtlas
public import SteklovLean.HalfSpaceW22SeamClosure

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.AffineHaarWeakTransport
end SteklovLean.AffineHaarWeakTransport
namespace SteklovLean.GenuineWeakW22
end SteklovLean.GenuineWeakW22
namespace SteklovLean.InvariantWeakW22
end SteklovLean.InvariantWeakW22
namespace SteklovLean.LeviCompatibleWeakW22
end SteklovLean.LeviCompatibleWeakW22
namespace SteklovLean.WeakDeriv
end SteklovLean.WeakDeriv

@[expose] public section

/-!
# Affine transport of the common geometric weak jet

All seven slots are transported by one actual affine map and its derived Haar
measure comparison. The global scalar projection is preserved, and weak tests
remain inside the transformed model. A centered half-space model is handled
without assuming volume preservation of its chosen linear coordinates.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators

namespace SteklovLean.FullChartAffineWeakJet

open GenuineWeakW22 InvariantWeakW22 LeviCompatibleWeakW22 ImmersionCoordinates
open BoundaryInteriorAtlas WeakDeriv AffineHaarWeakTransport

section SevenSlots

variable {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]


end SevenSlots

section GeometricJet

variable {E H M D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
  (C : CountableChartCover (M := M) I)
  (F : C2Immersion (M := M) I) (rho : M → ℝ) (δ : ℝ)
  (hE : Module.finrank ℝ E = 2) (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
  (n : ℕ) {K : Set E} (hK : IsCompact K)
  (hKT : K ⊆ (extChartAt I (C.centres n)).target)
  (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ)
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [MeasurableSpace D] [BorelSpace D] (ν : Measure D) [ν.IsAddHaarMeasure]
  (L : E ≃L[ℝ] D) (a : D)


end GeometricJet

section HalfSpaceModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E) (z : E)

/-- A basis aligned with the half-space axes in the chosen ambient
model. The associated linear change is allowed to change Haar volume. -/
def halfSpaceBasis : Module.Basis (Fin 2) ℝ E :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map e.toLinearEquiv

theorem halfSpaceBasis_image (i : Fin 2) :
    e.symm (halfSpaceBasis e i) = EuclideanSpace.single i 1 := by
  simp [halfSpaceBasis, EuclideanSpace.basisFun_apply]


/-- Coordinates in the existing flat trace library. Its first coordinate
is the same inward normal model coordinate; no permutation is needed. -/
def coordinateFrame : E ≃L[ℝ] HalfSpaceW22Extension.CoordinatePlane :=
  e.symm.trans HalfSpaceW22Extension.modelCoordinateEquiv

theorem coordinateFrame_basis (i : Fin 2) :
    coordinateFrame e (halfSpaceBasis e i) = HalfSpaceW22SeamClosure.coordinateAxis i := by
  change HalfSpaceW22Extension.modelCoordinateEquiv (e.symm (halfSpaceBasis e i)) = _
  rw [halfSpaceBasis_image]
  ext j
  simp [HalfSpaceW22Extension.modelCoordinateEquiv_apply,
    HalfSpaceW22SeamClosure.coordinateAxis_apply, eq_comm]


end HalfSpaceModel

section CenteredGeometricJet

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  (μ : Measure E) [μ.IsAddHaarMeasure]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
  (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p) (n : ℕ)
  {K : Set E} (hK : IsCompact K)
  (hKT : K ⊆ (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) (C.centres n)).target)
  (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ) (z : E)


end CenteredGeometricJet


end SteklovLean.FullChartAffineWeakJet
