module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import SteklovLean.Realization.Finite.CircleFourierBridge

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.FraserSargentHalfCylinderCharts
end SteklovLean.FraserSargentHalfCylinderCharts

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Filter Bundle Manifold
open scoped ContDiff Manifold Topology BigOperators
namespace SteklovLean.Realization.Finite
open FraserSargentProperEmbedding (HalfCylinder)
open FraserSargentHalfCylinderCharts
open HigherCodimensionStandardExteriorFBMS (standardBasis)


/-- The literal coordinate Jacobi operator is the sum of actual partials. -/
theorem cylinderJacobi_partial_formula {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (t θ : ℝ) :
    cylinderJacobi (fun r φ => f (r, φ)) t θ = radialPartial (radialPartial f) (t, θ) +
      angularPartial (angularPartial f) (t, θ) + (2 / Real.cosh t ^ 2) * f (t, θ) := by
  rw [radialPartial_second_eq_deriv hf, angularPartial_second_eq_deriv hf]
  rfl


/-- The ACTUAL coordinate operator preserves the original angular period;
periodicity of both actual pure second partials is proved, not assumed. -/
theorem cylinderJacobi_periodic {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : ∀ t, Function.Periodic (fun θ => f (t, θ)) (2 * Real.pi)) :
    ∀ t, Function.Periodic (fun θ => cylinderJacobi (fun r φ => f (r, φ)) t θ) (2 * Real.pi) := by
  have hr := radialPartial_periodic (radialPartial_contDiff hf) (radialPartial_periodic hf hp)
  have ha := angularPartial_periodic (angularPartial_contDiff hf) (angularPartial_periodic hf hp)
  intro t θ
  change cylinderJacobi (fun r φ => f (r, φ)) t (θ + 2 * Real.pi) = cylinderJacobi (fun r φ => f (r, φ)) t θ
  have hr0 := hr t θ
  have ha0 := ha t θ
  have hp0 := hp t θ
  change radialPartial (radialPartial f) (t, θ + 2 * Real.pi) = radialPartial (radialPartial f) (t, θ) at hr0
  change angularPartial (angularPartial f) (t, θ + 2 * Real.pi) = angularPartial (angularPartial f) (t, θ) at ha0
  change f (t, θ + 2 * Real.pi) = f (t, θ) at hp0
  rw [cylinderJacobi_partial_formula hf, cylinderJacobi_partial_formula hf, hr0, ha0, hp0]


end SteklovLean.Realization.Finite


