module

public import SteklovLean.Realization.Analytic.FilledDoublingGlobalExtendedProfiles
public import SteklovLean.Realization.Analytic.HoleDyadicProfileCoordinates

@[expose] public section

/-! Genuine physical centre coefficient sources, using endpoint extensions
only to define complete circles; end points recover the actual coefficients. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_93bd4106_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def filledDoublingGlobalCentreDriftSource {d s : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (t : Ici (filledDoublingA d)) (hs : 0≤s) {α : ℝ≥0} (hα1 : (α : ℝ)≤1) : Source HoleDyadicCylinder α :=
  (1/filledDoublingScale d t.val) • holeDyadicProfileSource hα1
    (filledDoublingGlobalDriftExtended hd0 hd) (div_nonneg hs (filledDoublingScale_pos hd0 hd t.property).le)
    (abs_filledDoublingGlobalDriftExtended_le hd0 hd) filledDoublingGlobalDriftLipschitzSize_nonneg
    (filledDoublingGlobalDriftExtended_lipschitz hd0 hd) t.val

def filledDoublingGlobalCentrePotentialSource {d s : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (t : Ici (filledDoublingA d)) (hs : 0≤s) {α : ℝ≥0} (hα1 : (α : ℝ)≤1) : Source HoleDyadicCylinder α :=
  (1/(filledDoublingScale d t.val)^2) • holeDyadicProfileSource hα1
    (filledDoublingGlobalPotentialExtended hd0 hd) (div_nonneg hs (filledDoublingScale_pos hd0 hd t.property).le)
    (abs_filledDoublingGlobalPotentialExtended_le hd0 hd) filledDoublingGlobalPotentialLipschitzSize_nonneg
    (filledDoublingGlobalPotentialExtended_lipschitz hd0 hd) t.val

theorem filledDoublingGlobalCentreDriftSource_values {d s : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (t : Ici (filledDoublingA d)) (hs : 0≤s) {α : ℝ≥0} (hα1 : (α : ℝ)≤1) (p : HoleDyadicCylinder)
    (hp : filledDoublingA d≤holeDyadicProfileMap t.val (s/filledDoublingScale d t.val) p) :
    values (filledDoublingGlobalCentreDriftSource hd0 hd t hs hα1) p=
      filledDoublingGlobalDrift d (holeDyadicProfileMap t.val (s/filledDoublingScale d t.val) p)/filledDoublingScale d t.val := by
  change (1/filledDoublingScale d t.val)*filledDoublingGlobalDriftExtended hd0 hd
    (holeDyadicProfileMap t.val (s/filledDoublingScale d t.val) p)=_
  rw [filledDoublingGlobalDriftExtended_eq hd0 hd hp]
  ring

theorem filledDoublingGlobalCentrePotentialSource_values {d s : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (t : Ici (filledDoublingA d)) (hs : 0≤s) {α : ℝ≥0} (hα1 : (α : ℝ)≤1) (p : HoleDyadicCylinder)
    (hp : filledDoublingA d≤holeDyadicProfileMap t.val (s/filledDoublingScale d t.val) p) :
    values (filledDoublingGlobalCentrePotentialSource hd0 hd t hs hα1) p=
      filledDoublingGlobalPotential d (holeDyadicProfileMap t.val (s/filledDoublingScale d t.val) p)/(filledDoublingScale d t.val)^2 := by
  change (1/(filledDoublingScale d t.val)^2)*filledDoublingGlobalPotentialExtended hd0 hd
    (holeDyadicProfileMap t.val (s/filledDoublingScale d t.val) p)=_
  rw [filledDoublingGlobalPotentialExtended_eq hd0 hd hp]
  ring

theorem norm_filledDoublingGlobalCentreDriftSource_le {d s : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (t : Ici (filledDoublingA d)) (hs : 0≤s) {α : ℝ≥0} (hα1 : (α : ℝ)≤1) :
    ‖filledDoublingGlobalCentreDriftSource hd0 hd t hs hα1‖≤
      (1/filledDoublingScale d t.val)*max (2*filledDoublingGlobalDriftSize)
        (3*(s/filledDoublingScale d t.val)*filledDoublingGlobalDriftLipschitzSize) := by
  rw [filledDoublingGlobalCentreDriftSource,norm_smul,Real.norm_eq_abs,
    abs_of_pos (div_pos (by norm_num) (filledDoublingScale_pos hd0 hd t.property))]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (by norm_num) (filledDoublingScale_pos hd0 hd t.property).le)
  exact norm_holeDyadicProfileSource_le hα1 _ _ filledDoublingGlobalDriftSize_nonneg _ _ _ _

theorem norm_filledDoublingGlobalCentrePotentialSource_le {d s : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (t : Ici (filledDoublingA d)) (hs : 0≤s) {α : ℝ≥0} (hα1 : (α : ℝ)≤1) :
    ‖filledDoublingGlobalCentrePotentialSource hd0 hd t hs hα1‖≤
      (1/(filledDoublingScale d t.val)^2)*max (2*filledDoublingGlobalPotentialSize)
        (3*(s/filledDoublingScale d t.val)*filledDoublingGlobalPotentialLipschitzSize) := by
  rw [filledDoublingGlobalCentrePotentialSource,norm_smul,Real.norm_eq_abs,
    abs_of_pos (div_pos (by norm_num) (sq_pos_of_pos (filledDoublingScale_pos hd0 hd t.property)))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact norm_holeDyadicProfileSource_le hα1 _ _ filledDoublingGlobalPotentialSize_nonneg _ _ _ _

end Steklov.Realization.Analytic
