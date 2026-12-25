module

public import SteklovLean.Realization.Analytic.FilledCylinderUnitSource
public import SteklovLean.Realization.Analytic.Holder.QuotientHolderBound

@[expose] public section

/-! Recovery of the full closed-cylinder Holder Source norm from all
actual unit patch Source norms, with a uniform factor two. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Set
local instance localInstance_ce10ebde_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem filledUnit_source_norm_le_of_patch_bound {a A : ℝ} {α : ℝ≥0}
    (f : FilledCylinderSource a α) (hA : 0≤A)
    (hpatch : ∀ (t : Ici a) (θ : ℝ), ‖filledUnitPatchSource t θ f‖≤A) : ‖f‖≤2*A := by
  have hv (t : Ici a) (θ : ℝ) (x : FilledUnitPatch t.val) :
      |values f (filledUnitPatchMap t θ x)|≤A := by
    exact (abs_values_le_norm (filledUnitPatchSource t θ f) x).trans (hpatch t θ)
  have hh (t : Ici a) (θ : ℝ) (x y : FilledUnitPatch t.val) :
      |values f (filledUnitPatchMap t θ x)-values f (filledUnitPatchMap t θ y)|≤A*dist x y^(α : ℝ) := by
    have h := abs_values_sub_le_quotient_norm (filledUnitPatchSource t θ f) x y
    exact h.trans (mul_le_mul_of_nonneg_right
      ((norm_snd_le (filledUnitPatchSource t θ f).val).trans (hpatch t θ)) (by positivity))
  have hn := norm_source_le_of_value_holder_bounds f hA
    (show 0≤2*A by positivity) (filledUnit_value_bound (values f) hv)
    (filledUnit_global_holder_bound (values f) hv hh hA)
  exact hn.trans (max_le (by linarith) le_rfl)

end Steklov.Realization.Analytic
