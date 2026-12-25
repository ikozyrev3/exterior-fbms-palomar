module

public import SteklovLean.Realization.Analytic.HalfSheetSuperposition

@[expose] public section

/-! For lem:sheet, half centres: monopoles, lifts and their superpositions are bounded at the end of the sheet. -/

noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_5011a310_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- `u` is bounded at the end `t → ∞` of the sheet. -/
def BoundedAtEnd (u : ℝ × ℝ → ℝ) : Prop := ∃ T M : ℝ, ∀ p : ℝ × ℝ, T ≤ p.1 → |u p| ≤ M

theorem BoundedAtEnd.add {u v : ℝ × ℝ → ℝ} (hu : BoundedAtEnd u) (hv : BoundedAtEnd v) :
    BoundedAtEnd (fun q => u q + v q) := by
  obtain ⟨T, M, h⟩ := hu
  obtain ⟨T', M', h'⟩ := hv
  exact ⟨max T T', M + M', fun p hp => (abs_add_le _ _).trans
    (add_le_add (h p ((le_max_left _ _).trans hp)) (h' p ((le_max_right _ _).trans hp)))⟩

theorem BoundedAtEnd.const_mul {u : ℝ × ℝ → ℝ} (c : ℝ) (hu : BoundedAtEnd u) : BoundedAtEnd (fun q => c * u q) := by
  obtain ⟨T, M, h⟩ := hu
  refine ⟨T, |c| * M, fun p hp => ?_⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h p hp) (abs_nonneg c)


theorem logPoleSeed_zero_far {d θ0 : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) (p : ℝ × ℝ)
    (hp : filledDoublingA d + 4 ≤ p.1) : logPolePhysicalPeriodizedSeed (boundaryHeight d) θ0 p = 0 := by
  have hk : 1 / 2 ≤ filledDoublingScale d (filledDoublingA d) := by
    rw [filledDoublingScale_at_boundary_height hd0 hd]
    exact filledDoublingC_lower hd
  unfold logPolePhysicalPeriodizedSeed physicalCentrePeriodization verticalPeriodization
  refine (tsum_congr fun n => logPoleComplexSeed_zero_outer _ ?_).trans tsum_zero
  refine le_trans ?_ (Complex.re_le_norm _)
  have he : ((⟨filledDoublingScale d (filledDoublingA d) * (p.1 - filledDoublingA d),
      filledDoublingScale d (filledDoublingA d) * (p.2 - θ0)⟩ : ℂ) +
      (((n : ℝ) * (2 * Real.pi * filledDoublingScale d (filledDoublingA d)) : ℝ) : ℂ) * Complex.I).re =
        filledDoublingScale d (filledDoublingA d) * (p.1 - filledDoublingA d) := by simp
  refine le_trans ?_ he.symm.le
  nlinarith

theorem boundaryMonopole_bound {d δ R : ℝ} {α : ℝ≥0} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (hα : 0 < (α : ℝ))
    (hα1 : (α : ℝ) < 1) (hδ : 0 < δ) (hδ1 : δ < 1) (θ0 : ℝ) (hR : 0 < R) (hR1 : R < 1) :
    ∃ M : ℝ, ∀ p : ℝ × ℝ, filledDoublingA d + 4 ≤ p.1 → |boundaryMonopole hd0 hd hα hα1 hδ hδ1 θ0 hR hR1 p| ≤ M := by
  let z := logPoleFilledCorrection hd0 hd hα hα1 hδ hδ1 (boundaryHeight d) θ0 hR hR1.le
  refine ⟨‖filledNativeCorrectionC2Jet hd0.le hd hα1.le hδ.le hδ1.le z.1 z.2‖, fun p hp => ?_⟩
  have hc := filledNativeCorrectionC2Jet_value hd0.le hd hα1.le hδ.le hδ1.le z.1 z.2 p (by linarith)
  have h : boundaryMonopole hd0 hd hα hα1 hδ hδ1 θ0 hR hR1 p =
      -values ((filledNativeCorrectionC2Jet hd0.le hd hα1.le hδ.le hδ1.le z.1 z.2).val 0)
        (halfLineRetraction (filledDoublingA d) p.1, (p.2 : AddCircle (2 * Real.pi))) := by
    rw [hc]
    exact (congrArg (fun x => x - _) (logPoleSeed_zero_far hd0.le hd p hp)).trans (zero_sub _)
  rw [h, abs_neg]
  exact abs_filledC2HolderJet_values_le _ 0 _


end Steklov.Realization.Analytic
