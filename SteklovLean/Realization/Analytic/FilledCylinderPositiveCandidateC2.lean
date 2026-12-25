module

public import SteklovLean.Realization.Analytic.FilledCylinderPositiveHigherRadialC2
public import SteklovLean.Realization.Analytic.WholeCylinderFlatC2

@[expose] public section

/-! Genuine candidate regularity and equations for every c>0. -/
noncomputable section
open scoped NNReal ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_43ac6197_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

theorem contDiffOn_two_filledCylinderHigherLift_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) :
    ContDiffOn ℝ 2 (fun p : ℝ × ℝ => Real.exp (-δ*p.1)*filledCylinderLift hα c d δ f p)
      (Ioi a ×ˢ univ) := by
  let Q := filledCylinderHigherFlatGlobalSource_positive hα hα1 hc hcritical ha hδ hδ1 f
  have hq (t : ℝ) : globalSourceMomentBounded Q false 0 t=0 :=
    filledCylinderHigherFlatGlobalSource_moment_low_positive hα hα1 hc hcritical ha hδ hδ1 f false 0 (by omega) t
  have hp := (contDiff_two_wholeCylinderFlatLift hα Q hq).contDiffOn (s := Ioi a ×ˢ univ)
  have hcor := (contDiffOn_filledCylinderFlatCorrectionLift_positive hα hα1 hc hcritical ha hδ hδ1 f).of_le
    (by norm_num : (2 : ℕ∞ω)≤∞)
  apply (hp.add hcor).congr
  intro p hp
  exact filledCylinderHigherLift_flat_decomposition_positive hα hα1 hc hcritical ha hδ hδ1 f
    (⟨p.1,by change a≤p.1; exact (show a<p.1 from hp.1).le⟩ : Ici a) p.2


end Steklov.Realization.Analytic
