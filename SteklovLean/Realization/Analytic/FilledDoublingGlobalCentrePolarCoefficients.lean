module

public import SteklovLean.Realization.Analytic.FilledDoublingCentrePolarCoefficients
public import SteklovLean.Realization.Analytic.FilledDoublingGlobalCentreBounds

@[expose] public section

/-! Actual global physical drift rotated into polar components, retaining
explicit end admissibility for geometric value readings. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_7bfb617a_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def filledDoublingGlobalCentreRadialDriftSource {d s : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (t : Ici (filledDoublingA d)) (hs : 0≤s) {α : ℝ≥0} (hα1 : (α : ℝ)≤1) : Source HoleDyadicCylinder α :=
  sourceProduct (filledDoublingGlobalCentreDriftSource hd0 hd t hs hα1) (holeDyadicAngularModeSource hα1 false)

def filledDoublingGlobalCentreAngularDriftSource {d s : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (t : Ici (filledDoublingA d)) (hs : 0≤s) {α : ℝ≥0} (hα1 : (α : ℝ)≤1) : Source HoleDyadicCylinder α :=
  -sourceProduct (filledDoublingGlobalCentreDriftSource hd0 hd t hs hα1) (holeDyadicAngularModeSource hα1 true)

theorem norm_filledDoublingGlobalCentreRadialDriftSource_le {d s : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (t : Ici (filledDoublingA d)) (hs : 0≤s) (hs1 : s≤1) {α : ℝ≥0} (hα1 : (α : ℝ)≤1) :
    ‖filledDoublingGlobalCentreRadialDriftSource hd0 hd t hs hα1‖≤
      8*max (2*filledDoublingGlobalDriftSize) (6*filledDoublingGlobalDriftLipschitzSize) := by
  have hK : 0≤max (2*filledDoublingGlobalDriftSize) (6*filledDoublingGlobalDriftLipschitzSize) :=
    le_trans (mul_nonneg (by norm_num) filledDoublingGlobalDriftSize_nonneg) (le_max_left _ _)
  have hb := norm_filledDoublingGlobalCentreDriftSource_uniform_le hd0 hd t hs hs1 hα1
  have hc := norm_holeDyadicAngularModeSource_le hα1 false
  have hm := mul_le_mul hb hc (norm_nonneg _) (by positivity)
  exact (norm_sourceProduct_le _ _).trans (by nlinarith only [hm])

theorem norm_filledDoublingGlobalCentreAngularDriftSource_le {d s : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (t : Ici (filledDoublingA d)) (hs : 0≤s) (hs1 : s≤1) {α : ℝ≥0} (hα1 : (α : ℝ)≤1) :
    ‖filledDoublingGlobalCentreAngularDriftSource hd0 hd t hs hα1‖≤
      8*max (2*filledDoublingGlobalDriftSize) (6*filledDoublingGlobalDriftLipschitzSize) := by
  rw [filledDoublingGlobalCentreAngularDriftSource,norm_neg]
  have hK : 0≤max (2*filledDoublingGlobalDriftSize) (6*filledDoublingGlobalDriftLipschitzSize) :=
    le_trans (mul_nonneg (by norm_num) filledDoublingGlobalDriftSize_nonneg) (le_max_left _ _)
  have hb := norm_filledDoublingGlobalCentreDriftSource_uniform_le hd0 hd t hs hs1 hα1
  have hc := norm_holeDyadicAngularModeSource_le hα1 true
  have hm := mul_le_mul hb hc (norm_nonneg _) (by positivity)
  exact (norm_sourceProduct_le _ _).trans (by nlinarith only [hm])

theorem filledDoublingGlobalCentreRadialDriftSource_values {d s : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (t : Ici (filledDoublingA d)) (hs : 0≤s) {α : ℝ≥0} (hα1 : (α : ℝ)≤1) (p : HoleDyadicCylinder)
    (hp : filledDoublingA d≤holeDyadicProfileMap t.val (s/filledDoublingScale d t.val) p) :
    values (filledDoublingGlobalCentreRadialDriftSource hd0 hd t hs hα1) p=
      (filledDoublingGlobalDrift d (holeDyadicProfileMap t.val (s/filledDoublingScale d t.val) p)/
        filledDoublingScale d t.val)*circleCosine (2*Real.pi) 1 p.2 := by
  change values (filledDoublingGlobalCentreDriftSource hd0 hd t hs hα1) p*circleCosine (2*Real.pi) 1 p.2=_
  rw [filledDoublingGlobalCentreDriftSource_values hd0 hd t hs hα1 p hp]


end Steklov.Realization.Analytic
