module

public import SteklovLean.Realization.Analytic.PolarCartesianReconstruction

@[expose] public section

/-! Locality of the literal polar differential operator on positive radii. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_07acd47d_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem holePolarOperatorValue_congr_positive {α : ℝ≥0}
    (br bθ V : Source (AddCircle (2*Real.pi)) α)
    {u v : ℝ → AddCircle (2*Real.pi) → ℝ}
    (he : ∀ r, 0<r → ∀ θ, u r θ=v r θ) {r : ℝ} (hr : 0<r) (θ : ℝ) :
    holePolarOperatorValue br bθ V u r θ=holePolarOperatorValue br bθ V v r θ := by
  have hrad : (fun x => u x (θ : AddCircle (2*Real.pi))) =ᶠ[nhds r]
      (fun x => v x (θ : AddCircle (2*Real.pi))) := by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    exact he x hx _
  have hang : (fun φ : ℝ => u r (φ : AddCircle (2*Real.pi)))=
      (fun φ : ℝ => v r (φ : AddCircle (2*Real.pi))) := funext (fun φ => he r hr _)
  unfold holePolarOperatorValue
  rw [hrad.deriv_eq,hrad.deriv.deriv_eq,hang,he r hr]

theorem holePolarOperatorValue_reconstruction {α : ℝ≥0}
    (br bθ V : Source (AddCircle (2*Real.pi)) α)
    (F : ℝ → AddCircle (2*Real.pi) → ℝ) {r : ℝ} (hr : 0<r) (θ : ℝ) :
    holePolarOperatorValue br bθ V (holeCartesianPolarValue (polarScalarCartesian F)) r θ=
      holePolarOperatorValue br bθ V F r θ :=
  holePolarOperatorValue_congr_positive br bθ V
    (fun _ hx φ => holeCartesianPolarValue_reconstruction F hx φ) hr θ

end Steklov.Realization.Analytic
