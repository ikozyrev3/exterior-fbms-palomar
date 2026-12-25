module

public import Mathlib.LinearAlgebra.CrossProduct
public import SteklovLean.Realization.Finite.ExteriorMinimalCore

@[expose] public section

/-! Smooth orientability expressed intrinsically by local positive tangent
frames. Their smooth immersed images are derived from the smooth immersion,
not included in this intrinsic orientation input. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Bundle Manifold Set
open scoped ContDiff Manifold
namespace SteklovLean.Realization.Finite
open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionInducedMetric

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M]

/-- A smooth orientation of the actual tangent bundle: its pointwise
orientations are locally represented by smooth positively oriented bases.
This is an intrinsic local-frame definition of smooth orientability. -/
structure SmoothTangentOrientation (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] where
  orientation : ∀ p : M, Orientation ℝ (TangentSpace (𝓡∂ 2) p) (Fin 2)
  localFrames : ∀ p : M, ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
    ∃ b : ∀ q : M, Module.Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) q),
      (∀ q ∈ U, (b q).orientation = orientation q) ∧
      ContMDiffOn (𝓡∂ 2) (𝓡∂ 2).tangent ∞
        (fun q ↦ (⟨q, b q 0⟩ : TangentBundle (𝓡∂ 2) M)) U ∧
      ContMDiffOn (𝓡∂ 2) (𝓡∂ 2).tangent ∞
        (fun q ↦ (⟨q, b q 1⟩ : TangentBundle (𝓡∂ 2) M)) U

/-- Smooth local tangent sections have smooth ambient pushforwards under
the actual infinitely smooth immersion. The domain set is arbitrary. -/
theorem article_pushforward_contMDiffOn
    (F : C2Immersion 3 (M := M) (𝓡∂ 2))
    (hF : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ExteriorAmbient) ∞ F.toFun)
    (Y : ∀ p : M, TangentSpace (𝓡∂ 2) p) (U : Set M)
    (hY : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2).tangent ∞
      (fun p ↦ (⟨p, Y p⟩ : TangentBundle (𝓡∂ 2) M)) U) :
    ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ExteriorAmbient) ∞
      (fun p ↦ ambientDifferential F p (Y p)) U := by
  have ht : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ExteriorAmbient).tangent ∞
      (fun p ↦ tangentMap (𝓡∂ 2) 𝓘(ℝ, ExteriorAmbient) F.toFun
        (⟨p, Y p⟩ : TangentBundle (𝓡∂ 2) M)) U :=
    (hF.contMDiff_tangentMap (m := ∞) (by simp)).comp_contMDiffOn hY
  exact (contMDiff_snd_tangentBundle_modelSpace ExteriorAmbient 𝓘(ℝ, ExteriorAmbient)).comp_contMDiffOn ht


variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]


/-- The literal article definition on an arbitrary actual smooth immersed
surface. These are DEFINING hypotheses; this package is not an existence
theorem. Compact physical boundary and the smooth normal are consequences. -/
structure ArticleExteriorMinimalSurface (F : C2Immersion 3 (M := M) (𝓡∂ 2)) where
  connected : ConnectedSpace M
  orientation : SmoothTangentOrientation M
  boundary_nonempty : ((𝓡∂ 2).boundary M).Nonempty
  geometry : ArticleExteriorMinimalCore F

variable {F : C2Immersion 3 (M := M) (𝓡∂ 2)}


/-- The sign identity is DERIVED from the genuine geometric interface in
this constructor. Orientability is intrinsic, not normal field data. -/
def ArticleExteriorMinimalSurface.ofGeometry [ConnectedSpace M]
    (O : SmoothTangentOrientation M)
    (G : HigherCodimensionStandardExteriorFBMS.ExteriorFBMS F) :
    ArticleExteriorMinimalSurface F where
  connected := inferInstance
  orientation := O
  boundary_nonempty := exteriorFBMS_boundary_nonempty G
  geometry := exteriorFBMS_articleCore G


end SteklovLean.Realization.Finite


