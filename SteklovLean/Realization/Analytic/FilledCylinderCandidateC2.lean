module

public import SteklovLean.Realization.Analytic.FilledCylinderHigherRadialC2
public import SteklovLean.Realization.Analytic.WholeCylinderFlatC2

@[expose] public section

/-! Genuine joint C2 regularity of the original higher field and complete
filled-cylinder candidate, using the exact flat decomposition and the
actual scalar low-mode regularity. -/
noncomputable section
open scoped NNReal ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_de5d1d14_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

theorem contDiffOn_two_filledCylinderHigherLift {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) :
    ContDiffOn ℝ 2 (fun p : ℝ × ℝ => Real.exp (-δ*p.1)*filledCylinderLift hα c d δ f p)
      (Ioi a ×ˢ univ) := by
  let Q := filledCylinderHigherFlatGlobalSource hα hα1 hc hd ha hδ hδ1 f
  have hq (t : ℝ) : globalSourceMomentBounded Q false 0 t=0 :=
    filledCylinderHigherFlatGlobalSource_moment_low hα hα1 hc hd ha hδ hδ1 f false 0 (by omega) t
  have hp := (contDiff_two_wholeCylinderFlatLift hα Q hq).contDiffOn (s := Ioi a ×ˢ univ)
  have hcor := (contDiffOn_filledCylinderFlatCorrectionLift hα hα1 hc hd ha hδ hδ1 f).of_le
    (by norm_num : (2 : ℕ∞ω)≤∞)
  apply (hp.add hcor).congr
  intro p hp
  exact filledCylinderHigherLift_flat_decomposition hα hα1 hc hd ha hδ hδ1 f
    (⟨p.1,by change a≤p.1; exact (show a<p.1 from hp.1).le⟩ : Ici a) p.2


end Steklov.Realization.Analytic
