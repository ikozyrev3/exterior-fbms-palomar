module

public import Mathlib.Analysis.InnerProductSpace.TwoDim
public import SteklovLean.Realization.Assembly.SurfaceWitness
public import SteklovLean.Realization.Finite.NativeEndPlaneLimits

@[expose] public section

/-! # The compactification in the model statement

A finite conformal compactification of the surface, with its boundary circles and the genus of its capping, gives the compactification of
the model statement; each end of the surface converges to its puncture. -/

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set Topology Filter Function Manifold
open scoped Manifold ContDiff RealInnerProductSpace
namespace SteklovLean.Realization.Assembly
open SteklovLean.Realization.Finite SteklovLean.CompactComplementEnds
open SteklovLean.HigherCodimensionImmersionCoordinates SteklovLean.HigherCodimensionImmersionPullbackMetric

local notation "E3" => ExteriorAmbient

variable {S : Set E3} (P : (X : ↥S) → SmoothPatch S X)

/-- The compactification of the model statement, with the correspondence between the ends and the punctures. -/
def markedSurface (ℓ b γ : ℕ) : Prop := letI := surfaceCharts P; haveI := surface_isManifold P
  ∃ (N : Type) (_ : TopologicalSpace N) (_ : CompactSpace N) (_ : ConnectedSpace N) (_ : T2Space N)
    (_ : ChartedSpace (EuclideanHalfSpace 2) N) (_ : IsManifold (𝓡∂ 2) ∞ N) (D : RealizationChallenge.MarkedCompactificationData N ℓ b)
    (C : RealizationChallenge.SurfaceCompactification (surfaceImmersion P) D),
    Nonempty (RealizationChallenge.ConformalCompactification (surfaceImmersion P) C) ∧ D.HasCappedHomologicalGenus γ ∧
    ∃ e : SourceEnd ↥S ≃ Fin ℓ, ∀ a, Tendsto (fun p => (C.sourceHomeomorph p).val) (nativeSourceEndFilter a) (𝓝 (D.puncture (e a)))


end SteklovLean.Realization.Assembly
