module

public import SteklovLean.Realization.Analytic.HalfResidualLinearExtension

@[expose] public section

/-! The actual exterior residual is uniquely specified by closed annular
readings and the outer zero cutoff. Existence is already geometric. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory
local instance localInstance_c83da5dd_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem circleMeanZeroC2Jet_integral_zero {α : ℝ≥0} (f : CircleMeanZeroC2Jet α) :
    (∫ θ, f.val.val.1 θ ∂AddCircle.haarAddCircle)=0 :=
  (mem_circleMeanZeroC2Submodule_iff f.val).mp f.property

section
variable {d R : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) (t : Ici (filledDoublingA d)) (θ0 : ℝ)
    (hcentre : t.val=filledDoublingA d) (hR : 0<R) (hR1 : R≤1)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)

def halfExteriorResidualReadings (f : CircleMeanZeroC2Jet α) (e : Source (halfClosedExterior R) α) : Prop :=
  let S := filledDoublingComplexEndDomain d (filledDoublingScale d t.val) (t.val,θ0)
  let q := halfExteriorSourceExtensionCLM hR α e
  (∀ s : Icc R 1, ∀ x : {z : ℂ // z∈S ∧ s.val≤‖z‖ ∧ ‖z‖≤2*s.val},
    values q x.val=values (holeGlobalUnnormalizedResidualSource hd0 hd t hR s.property.1 s.property.2
      hα hα1 f.val (circleMeanZeroC2Jet_integral_zero f))
      (holeAnnularEndInclusion S (hR.trans_le s.property.1) x)) ∧
  (∀ z : ℂ, 2≤‖z‖ → values q z=0)

local notation "P" => halfExteriorResidualReadings hd0 hd t θ0 hR hα hα1

include hcentre hR1

theorem exists_halfExteriorResidual_readings_bound (f : CircleMeanZeroC2Jet α) :
    ∃ e : Source (halfClosedExterior R) α, P f e ∧
      sourceScaledHolderNorm R e≤5*(holeGlobalMetricResidualConstant α*R/R^2*‖f‖) := by
  obtain ⟨e,hen,hq⟩ := exists_holeResidualSharpCompactSource_half_linear_extension hd0 hd t θ0 hcentre hR hR1
    hα hα1 f.val (circleMeanZeroC2Jet_integral_zero f)
  refine ⟨e,?_,hen⟩
  exact ⟨hq.1,hq.2.2.2.2.2.2.2.2⟩

theorem halfExteriorResidual_readings_unique (f : CircleMeanZeroC2Jet α)
    (e1 e2 : Source (halfClosedExterior R) α) (h1 : P f e1) (h2 : P f e2) : e1=e2 := by
  apply source_ext
  intro z
  rw [← halfExteriorSourceExtension_on_exterior hR e1 z,← halfExteriorSourceExtension_on_exterior hR e2 z]
  by_cases hz2 : 2≤‖z.val‖
  · rw [h1.2 z.val hz2,h2.2 z.val hz2]
  · have hzS : z.val∈filledDoublingComplexEndDomain d (filledDoublingScale d t.val) (t.val,θ0) := by
      apply (mem_filledDoublingComplexEndDomain_iff (filledDoublingScale_pos hd0 hd t.property) (t.val,θ0) z.val).2
      simpa only [hcentre,sub_self,mul_zero] using z.property.1
    let s : Icc R 1 := ⟨max R (‖z.val‖/2),le_max_left _ _,max_le hR1 (by linarith only [lt_of_not_ge hz2])⟩
    have hslo : s.val≤‖z.val‖ := max_le z.property.2 (by linarith only [norm_nonneg z.val])
    have hshi : ‖z.val‖≤2*s.val := by
      have hm := le_max_right R (‖z.val‖/2)
      change ‖z.val‖≤2*max R (‖z.val‖/2)
      linarith only [hm]
    exact (h1.1 s ⟨z.val,hzS,hslo,hshi⟩).trans (h2.1 s ⟨z.val,hzS,hslo,hshi⟩).symm

end
end Steklov.Realization.Analytic
