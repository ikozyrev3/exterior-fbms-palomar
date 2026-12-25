module

public import SteklovLean.Realization.Analytic.FilledCylinderCandidateRobin
public import SteklovLean.Realization.Analytic.FilledCylinderPositiveHigherRobin

@[expose] public section

/-! Genuine candidate regularity and equations for every c>0. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Set Holder Neck
local instance localInstance_4dd3442b_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem hasDerivWithinAt_filledCylinderCandidate_robin_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hc : 0<c) (hcritical : d=1-2*c^2) (hd0 : d≠0)
    (hw : zeroField a=c)  (hδ : 0<δ) (hδ1 : δ<1)
    (f : FilledCylinderSource a α) (θ : AddCircle (2*Real.pi)) :
    HasDerivWithinAt (filledCylinderCandidateRadialContinuation hα c d δ f θ)
      (c*filledCylinderCandidateRadialContinuation hα c d δ f θ a) (Ici a) a := by
  have hcabs : |c|≤1 := by rw [← hw]; exact abs_zeroField_le a
  have hz : HasDerivWithinAt (filledCylinderZeroMode hα c d δ f)
      (c*filledCylinderZeroMode hα c d δ f a) (Ici a) a :=
    hasDerivWithinAt_filledZeroCandidate_robin hd0 hcabs hδ (norm_nonneg f) hw hcritical
      (continuous_filledCylinderPhysicalMeanSource hα δ f)
      (fun t _ => filledCylinderPhysicalMeanSource_decay hα δ f t)
  have hfirst (sine : Bool) : HasDerivWithinAt (filledCylinderFirstMode hα c δ f sine)
      (c*filledCylinderFirstMode hα c δ f sine a) (Ici a) a :=
    hasDerivWithinAt_filledFirstPotential_robin hδ.le (show 0≤2*‖f‖ by positivity)
      (continuous_filledCylinderModeSource hα δ f sine 1)
      (fun t _ => filledCylinderModeSource_decay hα δ f sine 1 t)
  have hh := hasDerivWithinAt_filledCylinderHigher_unweighted_robin_positive hα hc hcritical hδ.le hδ1.le hw f θ
  apply (((hz.add ((hfirst false).mul_const (circleCosine (2*Real.pi) 1 θ))).add
    ((hfirst true).mul_const (circleSine (2*Real.pi) 1 θ))).add hh).congr_deriv
  unfold filledCylinderCandidateRadialContinuation
  ring

theorem derivWithin_filledCylinderCandidate_robin_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hc : 0<c) (hcritical : d=1-2*c^2) (hd0 : d≠0)
    (hw : zeroField a=c)  (hδ : 0<δ) (hδ1 : δ<1)
    (f : FilledCylinderSource a α) (θ : AddCircle (2*Real.pi)) :
    derivWithin (filledCylinderCandidateRadialContinuation hα c d δ f θ) (Ici a) a=
      c*filledCylinderCandidate hα c d δ f (⟨a,by change a≤a; exact le_rfl⟩,θ) := by
  rw [(hasDerivWithinAt_filledCylinderCandidate_robin_positive hα hc hcritical hd0 hw hδ hδ1 f θ).derivWithin
    (uniqueDiffWithinAt_Ici a)]
  rw [filledCylinderCandidateRadialContinuation_on_end hα f θ (⟨a,by change a≤a; exact le_rfl⟩ : Ici a)]

end Steklov.Realization.Analytic
