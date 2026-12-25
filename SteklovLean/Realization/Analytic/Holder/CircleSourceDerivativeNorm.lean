module

public import SteklovLean.Realization.Analytic.Holder.CircleIntegral
public import SteklovLean.Realization.Analytic.Holder.ClosedCylinderDerivativeLift

@[expose] public section

/-! A genuine circle Source norm from bounded values and an actual
angular derivative, with no replacement trace data. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
open Neck
local instance localInstance_65997898_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem norm_circleSource_le_of_derivative_bounds {α : ℝ≥0} (hα1 : (α : ℝ)≤1)
    (q : Source (AddCircle (2*Real.pi)) α) (g : AddCircle (2*Real.pi)→ℝ)
    {M L : ℝ} (hM : 0≤M) (hL : 0≤L)
    (hv : ∀ θ, |values q θ|≤M) (hg : ∀ θ, |g θ|≤L)
    (hd : ∀ x : ℝ, HasDerivAt (fun y : ℝ => values q (y : AddCircle (2*Real.pi)))
      (g (x : AddCircle (2*Real.pi))) x) : ‖q‖≤max (2*M) L := by
  have hl := circle_lipschitz_of_derivative_bound (values q) g hd hg
  let F : C(AddCircle (2*Real.pi),ℝ) := sourceToContinuousCLM α q
  let Q := boundedLipschitzHolderSource hα1 F M L hv hL hl
  have he : q=Q := source_ext (fun _ => rfl)
  rw [he]
  exact norm_boundedLipschitzHolderSource_le hα1 F M L hM hv hL hl

theorem abs_circle_tangent_pair_le (θ : AddCircle (2*Real.pi)) (a b : ℝ) :
    |-circleSine (2*Real.pi) 1 θ*a+circleCosine (2*Real.pi) 1 θ*b|≤|a|+|b| := by
  calc
    _ ≤ |circleSine (2*Real.pi) 1 θ| *|a|+|circleCosine (2*Real.pi) 1 θ| *|b| := by
      simpa only [abs_mul,abs_neg] using abs_add_le (-circleSine (2*Real.pi) 1 θ*a) (circleCosine (2*Real.pi) 1 θ*b)
    _ ≤ _ := add_le_add
      ((mul_le_mul_of_nonneg_right (abs_circleSine_le_one (2*Real.pi) 1 θ) (abs_nonneg a)).trans_eq (one_mul _))
      ((mul_le_mul_of_nonneg_right (abs_circleCosine_le_one (2*Real.pi) 1 θ) (abs_nonneg b)).trans_eq (one_mul _))

end Steklov.Realization.Analytic.Holder
