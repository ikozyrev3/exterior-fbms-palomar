module

public import SteklovLean.Realization.Analytic.Holder.CirclePoissonRadial

@[expose] public section

/-! Continuity of actual radial Poisson averaging with a varying continuous profile. -/
noncomputable section
namespace Steklov.Realization.Analytic.Holder
open MeasureTheory Set
local instance localInstance_2d9f11f0_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem continuous_circlePoissonRadialValue_parametric {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [FirstCountableTopology X] (r : X → Ioo (0 : ℝ) 1)
    (F : X → C(AddCircle (2*Real.pi),ℝ)) (θ : X → AddCircle (2*Real.pi))
    (hr : Continuous r) (hF : Continuous F) (hθ : Continuous θ) :
    Continuous (fun x => circlePoissonRadialValue (r x).val (F x) (θ x)) := by
  have hp : Continuous (fun p : X × AddCircle (2*Real.pi) => ((r p.1).val,p.2)) :=
    (continuous_subtype_val.comp (hr.comp continuous_fst)).prodMk continuous_snd
  have hk : Continuous (fun p : X × AddCircle (2*Real.pi) => circlePoissonRadialKernel (r p.1).val p.2) :=
    continuousOn_circlePoissonRadialKernel_joint.comp_continuous hp
      (fun p => ⟨(r p.1).property,mem_univ _⟩)
  have he : Continuous (fun p : X × AddCircle (2*Real.pi) => F p.1 (θ p.1-p.2)) :=
    continuous_eval.comp ((hF.comp continuous_fst).prodMk ((hθ.comp continuous_fst).sub continuous_snd))
  have hi := continuous_parametric_integral_of_continuous
    (f := fun x => fun y : AddCircle (2*Real.pi) =>
      circlePoissonRadialKernel (r x).val y * F x (θ x-y))
    (μ := (AddCircle.haarAddCircle : Measure (AddCircle (2*Real.pi)))) (hk.mul he) isCompact_univ
  simpa only [circlePoissonRadialValue,Measure.restrict_univ] using! hi

end Steklov.Realization.Analytic.Holder
