module

public import SteklovLean.Realization.Analytic.FilledCylinderCandidateC1
public import SteklovLean.Realization.Analytic.FilledCylinderCandidateC2
public import SteklovLean.Realization.Analytic.FilledCylinderHigherPointwise

@[expose] public section

/-! The full actual filled-cylinder candidate satisfies the classical
pointwise Jacobi equation on the open end for the original Holder source. -/
noncomputable section
open scoped NNReal ContDiff Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_523191bd_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

theorem cylinderJacobi_filledCylinderCandidateLift
    {a c d δ t : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 1/2≤c) (hd : d≤1/2) (hd0 : d≠0)
    (ha : 0≤a) (hw : zeroField a=c) (hδ : 0<δ) (hδ1 : δ≤1)
    (f : FilledCylinderSource a α) (ht : a<t) (x : ℝ) :
    cylinderJacobi (filledCylinderCandidateLift hα c d δ f) (t,x)=
      filledCylinderPhysicalSource δ f t (x : AddCircle (2*Real.pi)) := by
  let Z : ℝ × ℝ → ℝ := fun p => filledCylinderZeroMode hα c d δ f p.1
  let B (sine : Bool) : ℝ × ℝ → ℝ := fun p =>
    filledCylinderFirstMode hα c δ f sine p.1*
      realAngularMode (2*Real.pi) sine 1 (p.2 : AddCircle (2*Real.pi))
  let U : ℝ × ℝ → ℝ := fun p => Real.exp (-δ*p.1)*filledCylinderLift hα c d δ f p
  have hcabs : |c|≤1 := by rw [← hw]; exact abs_zeroField_le a
  have hz := contDiffOn_two_filledZeroCandidate (t₀ := a) hd0 hcabs hδ (norm_nonneg f)
    (continuous_filledCylinderPhysicalMeanSource hα δ f)
    (fun s _ => filledCylinderPhysicalMeanSource_decay hα δ f s)
  have hZ : ContDiffAt ℝ 2 Z (t,x) :=
    (hz.contDiffAt (Ici_mem_nhds ht)).comp (t,x) contDiff_fst.contDiffAt
  have hn := (filledFirstDenominator_pos (by linarith : 0<c) hw).ne'
  have hB (sine : Bool) : ContDiffAt ℝ 2 (B sine) (t,x) := by
    have hf := contDiffOn_two_filledFirstPotential hn hδ.le (show 0≤2*‖f‖ by positivity)
      (continuous_filledCylinderModeSource hα δ f sine 1)
      (fun s _ => filledCylinderModeSource_decay hα δ f sine 1 s)
    exact ((hf.contDiffAt (Ici_mem_nhds ht)).comp (t,x) contDiff_fst.contDiffAt).mul
      ((contDiff_realAngularMode_two sine 1).contDiffAt.comp (t,x) contDiff_snd.contDiffAt)
  have hU : ContDiffAt ℝ 2 U (t,x) :=
    (contDiffOn_two_filledCylinderHigherLift hα hα1 hc hd ha hδ.le hδ1 f).contDiffAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht,mem_univ x⟩)
  have eZ : cylinderJacobi Z (t,x)=filledCylinderPhysicalMeanSource hα δ f t := by
    have hzEq := zeroJacobi_filledZeroCandidate_of_decay hd0 hcabs hδ (norm_nonneg f) ht
      (continuous_filledCylinderPhysicalMeanSource hα δ f)
      (fun s _ => filledCylinderPhysicalMeanSource_decay hα δ f s)
    simpa [cylinderJacobi,Z,zeroJacobi,filledCylinderZeroMode] using! hzEq
  have eB (sine : Bool) : cylinderJacobi (B sine) (t,x)=
      filledCylinderModeSource hα δ f sine 1 t*
        realAngularMode (2*Real.pi) sine 1 (x : AddCircle (2*Real.pi)) := by
    change cylinderJacobi (separatedNeckTest (filledCylinderFirstMode hα c δ f sine) sine 1) (t,x)=_
    rw [cylinderJacobi_separated_test]
    simp only [Int.cast_one,filledCylinderFirstMode]
    rw [modeJacobi_filledFirstPotential_of_decay hn hδ.le
      (show 0≤2*‖f‖ by positivity) ht
      (continuous_filledCylinderModeSource hα δ f sine 1)
      (fun s _ => filledCylinderModeSource_decay hα δ f sine 1 s)]
  have he : filledCylinderCandidateLift hα c d δ f=
      fun p => ((Z p+B false p)+B true p)+U p := rfl
  rw [he,cylinderJacobi_add_of_contDiffAt t x ((hZ.add (hB false)).add (hB true)) hU,
    cylinderJacobi_add_of_contDiffAt t x (hZ.add (hB false)) (hB true),
    cylinderJacobi_add_of_contDiffAt t x hZ (hB false),eZ,eB false,eB true,
    cylinderJacobi_filledCylinderHigherLift hα hα1 hc hd ha hδ.le hδ1 f ht x]
  exact (filledCylinderPhysicalSource_decomposition hα hα1 δ f t (x : AddCircle (2*Real.pi))).symm

end Steklov.Realization.Analytic
