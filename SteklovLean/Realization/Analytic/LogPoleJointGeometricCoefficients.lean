module

public import SteklovLean.Realization.Analytic.FilledDoublingGlobalExtendedProfiles
public import SteklovLean.Realization.Analytic.Holder.LipschitzSourcePullback

@[expose] public section

/-! Genuine joint Cartesian coefficient Sources with exact readings on the end. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck

def logPolePhysicalHeight (t0 k : ℝ) : C(ℂ,ℝ) :=
  ⟨fun z => t0+z.re/k,continuous_const.add (Complex.continuous_re.div_const k)⟩

theorem logPolePhysicalHeight_lipschitz (t0 : ℝ) {k : ℝ} (hk : 0 < k) :
    LipschitzWith ⟨1/k,by positivity⟩ (logPolePhysicalHeight t0 k) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  change |(t0+z.re/k)-(t0+w.re/k)| ≤ (1/k)*dist z w
  rw [add_sub_add_left_eq_sub,← sub_div,abs_div,abs_of_pos hk]
  have h : |z.re-w.re| ≤ dist z w := by
    simpa only [dist_eq_norm,Complex.sub_re] using Complex.abs_re_le_norm (z-w)
  exact (div_le_div_of_nonneg_right h hk.le).trans_eq (by ring)

def logPoleDriftProfileSource {d : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1/2)
    {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) : Source ℝ α :=
  boundedLipschitzHolderSource hα1 (filledDoublingGlobalDriftExtended hd0 hd)
    filledDoublingGlobalDriftSize filledDoublingGlobalDriftLipschitzSize
    (abs_filledDoublingGlobalDriftExtended_le hd0 hd)
    filledDoublingGlobalDriftLipschitzSize_nonneg
    (fun x y => by simpa only [Real.dist_eq] using filledDoublingGlobalDriftExtended_lipschitz hd0 hd x y)

def logPolePotentialProfileSource {d : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1/2)
    {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) : Source ℝ α :=
  boundedLipschitzHolderSource hα1 (filledDoublingGlobalPotentialExtended hd0 hd)
    filledDoublingGlobalPotentialSize filledDoublingGlobalPotentialLipschitzSize
    (abs_filledDoublingGlobalPotentialExtended_le hd0 hd)
    filledDoublingGlobalPotentialLipschitzSize_nonneg
    (fun x y => by simpa only [Real.dist_eq] using filledDoublingGlobalPotentialExtended_lipschitz hd0 hd x y)

def logPolePhysicalDriftSource {d k : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1/2)
    {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (t0 : ℝ) (hk : 0 < k) : Source ℂ α :=
  (1/k) • lipschitzSourcePullback (logPolePhysicalHeight t0 k)
    (logPolePhysicalHeight_lipschitz t0 hk) (logPoleDriftProfileSource hd0 hd hα1)

def logPolePhysicalPotentialSource {d k : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1/2)
    {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (t0 : ℝ) (hk : 0 < k) : Source ℂ α :=
  (1/k^2) • lipschitzSourcePullback (logPolePhysicalHeight t0 k)
    (logPolePhysicalHeight_lipschitz t0 hk) (logPolePotentialProfileSource hd0 hd hα1)

theorem logPolePhysicalDriftSource_values {d k : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1/2)
    {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (t0 : ℝ) (hk : 0 < k) (z : ℂ)
    (hend : filledDoublingA d ≤ t0+z.re/k) :
    values (logPolePhysicalDriftSource hd0 hd hα1 t0 hk) z =
      filledDoublingGlobalDrift d (t0+z.re/k)/k := by
  change (1/k)*filledDoublingGlobalDriftExtended hd0 hd (t0+z.re/k) = _
  rw [filledDoublingGlobalDriftExtended_eq hd0 hd hend]
  ring

theorem logPolePhysicalPotentialSource_values {d k : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1/2)
    {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (t0 : ℝ) (hk : 0 < k) (z : ℂ)
    (hend : filledDoublingA d ≤ t0+z.re/k) :
    values (logPolePhysicalPotentialSource hd0 hd hα1 t0 hk) z =
      filledDoublingGlobalPotential d (t0+z.re/k)/k^2 := by
  change (1/k^2)*filledDoublingGlobalPotentialExtended hd0 hd (t0+z.re/k) = _
  rw [filledDoublingGlobalPotentialExtended_eq hd0 hd hend]
  ring

end Steklov.Realization.Analytic
