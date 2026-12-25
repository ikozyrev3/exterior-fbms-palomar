module

public import SteklovLean.Realization.Analytic.NeckClassicalCylinderField

@[expose] public section

/-! # Addition preserves actual classical cylinder regularity -/
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder MeasureTheory
local instance localInstance_6ca5f562_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def ClassicalCylinderField.add (f g : ClassicalCylinderField) : ClassicalCylinderField where
  value := f.value + g.value
  radial := f.radial + g.radial
  radial2 := f.radial2 + g.radial2
  angular := f.angular + g.angular
  angular2 := f.angular2 + g.angular2
  radial_deriv θ t := (f.radial_deriv θ t).add (g.radial_deriv θ t)
  radial2_deriv θ t := (f.radial2_deriv θ t).add (g.radial2_deriv θ t)
  angular_deriv t θ := (f.angular_deriv t θ).add (g.angular_deriv t θ)
  angular2_deriv t θ := (f.angular2_deriv t θ).add (g.angular2_deriv t θ)

theorem classicalCylinderJacobiSlice_add (f g : ClassicalCylinderField) (t : ℝ)
    (θ : AddCircle (2 * Real.pi)) :
    classicalCylinderJacobiSlice (f.add g) t θ =
      classicalCylinderJacobiSlice f t θ + classicalCylinderJacobiSlice g t θ := by
  change (f.radial2 (t, θ) + g.radial2 (t, θ)) + (f.angular2 (t, θ) + g.angular2 (t, θ)) +
    (2 * neckPotential t) * (f.value (t, θ) + g.value (t, θ)) =
    (f.radial2 (t, θ) + f.angular2 (t, θ) + (2 * neckPotential t) * f.value (t, θ)) +
    (g.radial2 (t, θ) + g.angular2 (t, θ) + (2 * neckPotential t) * g.value (t, θ))
  ring


end Steklov.Realization.Analytic.Neck
