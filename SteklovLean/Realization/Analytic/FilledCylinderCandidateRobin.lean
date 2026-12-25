module

public import SteklovLean.Realization.Analytic.FilledCylinderHigherRobin
public import SteklovLean.Realization.Analytic.FilledCylinderLowModes

@[expose] public section

/-! Genuine radial Robin derivative of the full zero/first/higher candidate. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Set Holder Neck
local instance localInstance_d0dbb012_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def filledCylinderCandidateRadialContinuation {a : ℝ} {α : ℝ≥0} (hα : 0<(α : ℝ))
    (c d δ : ℝ) (f : FilledCylinderSource a α) (θ : AddCircle (2*Real.pi)) (t : ℝ) : ℝ :=
  filledCylinderZeroMode hα c d δ f t+
    filledCylinderFirstMode hα c δ f false t*circleCosine (2*Real.pi) 1 θ+
    filledCylinderFirstMode hα c δ f true t*circleSine (2*Real.pi) 1 θ+
    Real.exp (-δ*t)*filledCylinderWeightedContinuation hα c d δ f θ t

theorem filledCylinderCandidateRadialContinuation_on_end {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (f : FilledCylinderSource a α) (θ : AddCircle (2*Real.pi)) (t : Ici a) :
    filledCylinderCandidateRadialContinuation hα c d δ f θ t.val=filledCylinderCandidate hα c d δ f (t,θ) := by
  have he : halfLineRetraction a t.val=t := Subtype.ext (halfLineRetraction_eq t.property)
  unfold filledCylinderCandidateRadialContinuation filledCylinderCandidate filledCylinderWeightedContinuation
  rw [he]

theorem hasDerivWithinAt_filledCylinderCandidate_robin {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hc : 1/2≤c) (hd : d≤1/2) (hd0 : d≠0)
    (hw : zeroField a=c) (hcritical : d=1-2*c^2) (hδ : 0<δ) (hδ1 : δ<1)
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
  have hh := hasDerivWithinAt_filledCylinderHigher_unweighted_robin hα hc hd hδ.le hδ1.le hw hcritical f θ
  apply (((hz.add ((hfirst false).mul_const (circleCosine (2*Real.pi) 1 θ))).add
    ((hfirst true).mul_const (circleSine (2*Real.pi) 1 θ))).add hh).congr_deriv
  unfold filledCylinderCandidateRadialContinuation
  ring

theorem derivWithin_filledCylinderCandidate_robin {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hc : 1/2≤c) (hd : d≤1/2) (hd0 : d≠0)
    (hw : zeroField a=c) (hcritical : d=1-2*c^2) (hδ : 0<δ) (hδ1 : δ<1)
    (f : FilledCylinderSource a α) (θ : AddCircle (2*Real.pi)) :
    derivWithin (filledCylinderCandidateRadialContinuation hα c d δ f θ) (Ici a) a=
      c*filledCylinderCandidate hα c d δ f (⟨a,by change a≤a; exact le_rfl⟩,θ) := by
  rw [(hasDerivWithinAt_filledCylinderCandidate_robin hα hc hd hd0 hw hcritical hδ hδ1 f θ).derivWithin
    (uniqueDiffWithinAt_Ici a)]
  rw [filledCylinderCandidateRadialContinuation_on_end hα f θ (⟨a,by change a≤a; exact le_rfl⟩ : Ici a)]

end Steklov.Realization.Analytic
