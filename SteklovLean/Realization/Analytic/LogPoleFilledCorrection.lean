module

public import SteklovLean.Realization.Analytic.FilledPeriodizedCorrectionCLM
public import SteklovLean.Realization.Analytic.LogPoleJointMetricResidual

@[expose] public section

/-! The actual filled inverse applied to the continued metric log residual.
This solves its periodized forcing with closed Robin data; cancellation with
the singular seed on the punctured end is not part of this module. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set

def logPoleCompactMetricResidual {d R : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1/2)
    {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (t : Ici (filledDoublingA d))
    (hR : 0 < R) (hR1 : R ≤ 1) : CompactFourSource α :=
  ⟨logPoleContinuedMetricResidualSource hd0 hd hα1 t hR hR1,
    fun z hz => logPoleContinuedMetricResidualSource_zero_outer hd0 hd hα1 t hR hR1 z
      ((by norm_num : (2 : ℝ) ≤ 4).trans hz)⟩

def logPoleFilledCorrection {d δ R : ℝ} {α : ℝ≥0} (hd0 : FilledPole d) (hd : d ≤ 1/2)
    (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (hδ : 0 < δ) (hδ1 : δ < 1)
    (t : Ici (filledDoublingA d)) (θ0 : ℝ) (hR : 0 < R) (hR1 : R ≤ 1) :
    ℝ × FilledC2HolderJet (filledDoublingA d) α :=
  filledPeriodizedCorrectionCLM hd0 hd hα hα1 hδ hδ1 t θ0
    (logPoleCompactMetricResidual hd0.le hd hα1.le t hR hR1)

theorem logPoleFilledCorrection_spec {d δ R : ℝ} {α : ℝ≥0} (hd0 : FilledPole d) (hd : d ≤ 1/2)
    (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (hδ : 0 < δ) (hδ1 : δ < 1)
    (t : Ici (filledDoublingA d)) (θ0 : ℝ) (hR : 0 < R) (hR1 : R ≤ 1) :
    filledPeriodizedCorrectionSpec (δ := δ) hd0 hd hα1 t θ0
      (logPoleCompactMetricResidual hd0.le hd hα1.le t hR hR1)
      (logPoleFilledCorrection hd0 hd hα hα1 hδ hδ1 t θ0 hR hR1) :=
  filledPeriodizedCorrectionCLM_spec hd0 hd hα hα1 hδ hδ1 t θ0 _


end Steklov.Realization.Analytic
