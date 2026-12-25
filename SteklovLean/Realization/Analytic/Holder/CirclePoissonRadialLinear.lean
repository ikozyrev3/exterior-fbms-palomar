module

public import SteklovLean.Realization.Analytic.Holder.CirclePoissonRadial

@[expose] public section

/-! Linearity of the actual differentiated Poisson integral. -/
noncomputable section
namespace Steklov.Realization.Analytic.Holder
open MeasureTheory Set
local instance localInstance_5ad313a7_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem circlePoissonRadialValue_sub {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (F G : C(AddCircle (2 * Real.pi),ℝ)) (θ : AddCircle (2 * Real.pi)) :
    circlePoissonRadialValue r (F-G) θ =
      circlePoissonRadialValue r F θ-circlePoissonRadialValue r G θ := by
  have hk : Continuous (circlePoissonRadialKernel r) :=
    continuousOn_circlePoissonRadialKernel_joint.comp_continuous
      (continuous_const.prodMk continuous_id) (fun y => ⟨⟨hr0,hr1⟩,mem_univ y⟩)
  have hi (H : C(AddCircle (2 * Real.pi),ℝ)) :
      Integrable (fun y => circlePoissonRadialKernel r y * H (θ-y)) AddCircle.haarAddCircle :=
    (hk.mul (H.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold circlePoissonRadialValue
  simp only [ContinuousMap.sub_apply,mul_sub]
  exact integral_sub (hi F) (hi G)

end Steklov.Realization.Analytic.Holder
