module

public import SteklovLean.Realization.Finite.BorderedComplexSurface
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.FinitePunctureValueGluing
end SteklovLean.FinitePunctureValueGluing

@[expose] public section

/-! General metric-compatible finite conformal compactification data, and
its explicit geometric construction for the literal article annulus. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Bundle Set Filter Topology Manifold
open scoped Bundle ContDiff Manifold RealInnerProductSpace
namespace SteklovLean.Realization.Finite
local notation "Model2" => EuclideanSpace ℝ (Fin 2)

/-- A compact bordered complex surface equipped with a genuine smooth metric
whose full tangent tensor is conformal in every actual complex chart. -/
structure MetricBorderedComplexSurface (N J : Type*) [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 2) N] [IsManifold (𝓡∂ 2) ∞ N] where
  surface : CompactBorderedComplexSurface N J
  metric : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ Model2 (fun p : N => TangentSpace (𝓡∂ 2) p)
  chartFactor : J → N → ℝ
  factor_pos : ∀ j p, p ∈ (surface.complexAtlas.chart j).source → 0 < chartFactor j p
  factor_smooth : ∀ j p, p ∈ (surface.complexAtlas.chart j).source →
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (chartFactor j) p
  tensor : ∀ j p, p ∈ (surface.complexAtlas.chart j).source → ∀ v w : Model2,
    metric.inner p v w = chartFactor j p *
      inner ℝ (mvfderiv (𝓡∂ 2) (fun x => (surface.complexAtlas.chart j x : ℂ)) p v)
        (mvfderiv (𝓡∂ 2) (fun x => (surface.complexAtlas.chart j x : ℂ)) p w)

/-- A finite conformal compactification of an EXISTING metric surface.
All source/target carriers, metrics, punctures, map and scalar factor remain
explicit. Its geometric construction for an example must prove all fields. -/
structure FiniteConformalCompactification (M N J : Type*) [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 2) M] [ChartedSpace (EuclideanHalfSpace 2) N]
    [IsManifold (𝓡∂ 2) ∞ M] [IsManifold (𝓡∂ 2) ∞ N] (ℓ : ℕ)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) 1 Model2 (fun p : M => TangentSpace (𝓡∂ 2) p)) where
  compactSurface : MetricBorderedComplexSurface N J
  puncture : Fin ℓ → N
  puncture_injective : Function.Injective puncture
  puncture_interior : ∀ i, (𝓡∂ 2).IsInteriorPoint (puncture i)
  inclusion : M → N
  openEmbedding : IsOpenEmbedding inclusion
  localDiffeomorph : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ inclusion
  range_eq : range inclusion = (range puncture)ᶜ
  factor : M → ℝ
  factor_pos : ∀ p, 0 < factor p
  factor_smooth : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ factor
  pullback : ∀ p (v w : Model2),
    compactSurface.metric.inner (inclusion p)
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) inclusion p v)
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) inclusion p w) = factor p * g.inner p v w


open FraserSargentProperEmbedding (HalfCylinder)
open FinitePunctureValueGluing


end SteklovLean.Realization.Finite


