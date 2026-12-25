module

public import SteklovLean.Realization.Analytic.ClampedFilledProfile
public import SteklovLean.Realization.Analytic.FilledDoublingGlobalCoefficientSources

@[expose] public section

/-! Uniform coefficient extensions for complete physical coordinate circles.
They coincide with the actual global coefficients on the genuine end. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Neck

def filledDoublingGlobalDriftExtended {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) : C(ℝ,ℝ) :=
  clampedFilledProfile (filledDoublingA d)
    ⟨filledDoublingGlobalDrift d,(contDiff_filledDoublingGlobalDrift hd0 hd).continuous⟩

def filledDoublingGlobalPotentialExtended {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) : C(ℝ,ℝ) :=
  clampedFilledProfile (filledDoublingA d)
    ⟨filledDoublingGlobalPotential d,(contDiff_filledDoublingGlobalPotential hd0 hd).continuous⟩

theorem filledDoublingGlobalDriftExtended_eq {d t : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (ht : filledDoublingA d≤t) : filledDoublingGlobalDriftExtended hd0 hd t=filledDoublingGlobalDrift d t :=
  clampedFilledProfile_eq _ ht

theorem filledDoublingGlobalPotentialExtended_eq {d t : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (ht : filledDoublingA d≤t) : filledDoublingGlobalPotentialExtended hd0 hd t=filledDoublingGlobalPotential d t :=
  clampedFilledProfile_eq _ ht

theorem abs_filledDoublingGlobalDriftExtended_le {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) (t : ℝ) :
    |filledDoublingGlobalDriftExtended hd0 hd t|≤filledDoublingGlobalDriftSize :=
  abs_clampedFilledProfile_le _ (fun _ ht => abs_filledDoublingGlobalDrift_le hd0 hd ht) t

theorem abs_filledDoublingGlobalPotentialExtended_le {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) (t : ℝ) :
    |filledDoublingGlobalPotentialExtended hd0 hd t|≤filledDoublingGlobalPotentialSize :=
  abs_clampedFilledProfile_le _ (fun _ ht => abs_filledDoublingGlobalPotential_le hd0 hd ht) t

theorem filledDoublingGlobalDriftExtended_lipschitz {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) (x y : ℝ) :
    |filledDoublingGlobalDriftExtended hd0 hd x-filledDoublingGlobalDriftExtended hd0 hd y|≤
      filledDoublingGlobalDriftLipschitzSize*|x-y| :=
  clampedFilledProfile_lipschitz _
    (fun t => ((contDiff_filledDoublingGlobalDrift hd0 hd).differentiable (by simp)).differentiableAt.hasDerivAt)
    filledDoublingGlobalDriftLipschitzSize_nonneg
    (fun _ ht => abs_deriv_filledDoublingGlobalDrift_le hd0 hd ht) x y

theorem filledDoublingGlobalPotentialExtended_lipschitz {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) (x y : ℝ) :
    |filledDoublingGlobalPotentialExtended hd0 hd x-filledDoublingGlobalPotentialExtended hd0 hd y|≤
      filledDoublingGlobalPotentialLipschitzSize*|x-y| :=
  clampedFilledProfile_lipschitz _
    (fun t => ((contDiff_filledDoublingGlobalPotential hd0 hd).differentiable (by simp)).differentiableAt.hasDerivAt)
    filledDoublingGlobalPotentialLipschitzSize_nonneg
    (fun _ ht => abs_deriv_filledDoublingGlobalPotential_le hd0 hd ht) x y

end Steklov.Realization.Analytic
