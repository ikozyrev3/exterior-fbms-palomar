module

public import SteklovLean.Realization.Finite.ComplexRightHalfPlaneModel
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.FinitePunctureValueGluing
end SteklovLean.FinitePunctureValueGluing

@[expose] public section

/-! Bordered complex atlas data with geometric smooth compatibility, and
its actual construction on the annulus filling. All atlas obligations in
the example are discharged by previously proved geometric theorems. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Filter Topology Manifold
open scoped ContDiff Manifold
namespace SteklovLean.Realization.Finite
open FraserSargentProperEmbedding (HalfCylinder)
open FinitePunctureValueGluing


/-- A complex bordered atlas compatible with an existing smooth real surface.
Its charts are genuine partial diffeomorphisms, and its transitions extend
holomorphically near every overlap point, including boundary points. -/
structure BorderedComplexAtlas (M J : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] where
  chart : J → PartialDiffeomorph (𝓡∂ 2) complexRightHalfPlaneModel M ComplexRightHalfPlane ∞
  cover : ∀ x : M, ∃ j, x ∈ (chart j).source
  holomorphic : ∀ a b x, x ∈ (chart a).source → x ∈ (chart b).source →
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F (chart a x : ℂ) ∧
      ∀ y, y ∈ (chart a).source → y ∈ (chart b).source →
        (chart b y : ℂ) = F (chart a y : ℂ)

section General
variable {M J : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]


end General


/-- Topological hypotheses for a compact connected bordered Riemann surface,
together with a geometrically compatible complex atlas. -/
structure CompactBorderedComplexSurface (M J : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] where
  complexAtlas : BorderedComplexAtlas M J
  compactSpace : CompactSpace M
  hausdorff : T2Space M
  secondCountable : SecondCountableTopology M
  connected : ConnectedSpace M


end SteklovLean.Realization.Finite


