module

public import SteklovLean.Realization.Analytic.Holder.CirclePoissonHarmonic

@[expose] public section

/-! Exact scalar linearity of the genuine radial/angular kernel integrals. -/
noncomputable section
namespace Steklov.Realization.Analytic.Holder
open MeasureTheory
local instance localInstance_42008489_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

theorem circlePoissonRadialValue_smul (r c : ℝ) (F : C(AddCircle (2*Real.pi),ℝ))
    (θ : AddCircle (2*Real.pi)) :
    circlePoissonRadialValue r (c • F) θ=c*circlePoissonRadialValue r F θ := by
  unfold circlePoissonRadialValue
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun y => by change _*(c*F (θ-y))=c*(_*F (θ-y)); ring)

theorem circlePoissonAngularValue_smul (r c : ℝ) (F : C(AddCircle (2*Real.pi),ℝ))
    (θ : AddCircle (2*Real.pi)) :
    circlePoissonAngularValue r (c • F) θ=c*circlePoissonAngularValue r F θ := by
  unfold circlePoissonAngularValue
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun y => by change _*(c*F (θ-y))=c*(_*F (θ-y)); ring)

end Steklov.Realization.Analytic.Holder
