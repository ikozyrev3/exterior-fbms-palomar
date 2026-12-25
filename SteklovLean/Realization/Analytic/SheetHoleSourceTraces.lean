module

public import SteklovLean.Realization.Analytic.LogPoleRegularTrace
public import SteklovLean.Realization.Analytic.SheetHoleSource
public import SteklovLean.Realization.Analytic.SheetLiftRegular

@[expose] public section

/-! For lem:sheet, particular solutions: the solution for a source near one half hole is a field on the sheet with that
source, and has traces `O(M(1+|log R|)^44)` on every half cut. -/

noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory Filter
local instance localInstance_c0f876fa_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Solutions on the filled sheet are fields on the sheet with holes, with the source multiplied by `λ²`. -/
theorem correction_isSheetField {ι : Type*} {d δ : ℝ} {α : ℝ≥0} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) (hα1 : (α : ℝ) ≤ 1)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (C : ℝ) (U : FilledC2HolderJet (filledDoublingA d) α)
    (hRobin : ∀ θ, filledWeightedEndRobin (filledDoublingC d) δ C U θ = 0) {P : FilledCylinder (filledDoublingA d) → ℝ}
    (hP : ∀ p, filledDoublingA d < p.1.val →
      filledWeightedEndJacobi δ C U p = filledNativeToCylinderFactor d p.1.val * P p) (hPc : Continuous P)
    (c : ι → ℝ) (Sh : ℝ) {T1 : ℝ} (hT1 : filledDoublingA d ≤ T1) :
    IsSheetField hd0 hd c Sh T1 (filledNativeOmegaCorrection hd hα1 hδ hδ1 C U)
      (fun y => (filledDoublingScale d y.1) ^ 2 * P (sheetJetPoint (filledDoublingA d) y)) := by
  have hkc : Continuous (filledDoublingScale d) := by
    unfold filledDoublingScale
    fun_prop
  refine ⟨fun y hy _ => filledCorrection_regularAt hd0 hd hα1 hδ hδ1 C U hy, fun y _ _ =>
    (((hkc.comp continuous_fst).pow 2).mul (hPc.comp (continuous_sheetJetPoint _))).continuousWithinAt, fun y hy _ => ?_,
    fun θ _ => ?_, filledCorrection_periodic hd0 hd hα1 hδ hδ1 C U, ?_⟩
  · have hf (s : ℝ) : filledNativeToCylinderFactor d s ≠ 0 :=
      (mul_pos (pow_pos (filledDoublingScale_pos_all hd0 hd s) 2) (Real.exp_pos _)).ne'
    have hz : filledDoublingA d < (halfLineRetraction (filledDoublingA d) y.1).val := by rwa [halfLineRetraction_eq hy.le]
    have h := filledNativeOmegaCorrection_native hd0 hd hα1 hδ hδ1 C U
      (fun s => filledWeightedEndJacobi δ C U s / filledNativeToCylinderFactor d s.1.val)
      (fun s => (mul_div_cancel₀ _ (hf _)).symm) y hy
    refine congrArg ((filledDoublingScale d y.1) ^ 2 * ·) (h.trans ?_)
    exact (div_eq_iff (hf _)).mpr ((hP (_, _) hz).trans (mul_comm _ _))
  · have h := filledNativeOmegaCorrection_boundary_hasDerivWithinAt hd0 hd hα1 hδ hδ1 C U θ
    rw [hRobin] at h
    exact h.derivWithin (uniqueDiffOn_Ici _ _ self_mem_Ici)
  · refine ⟨‖filledNativeCorrectionC2Jet hd0 hd hα1 hδ hδ1 C U‖, fun y hy => ?_⟩
    exact le_of_eq_of_le (congrArg abs (filledNativeCorrectionC2Jet_value hd0 hd hα1 hδ hδ1 C U y (hT1.trans hy)).symm)
      (abs_filledC2HolderJet_values_le _ 0 _)

/-- The solution for a source near one half centre is a sheet field with that source. -/
theorem holeSourceField_isSheetField {ι : Type*} {d δ : ℝ} {α : ℝ≥0} (hd0 : FilledPole d) (hd : d ≤ 1 / 2)
    (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (hδ : 0 < δ) (hδ1 : δ < 1) (t : Ici (filledDoublingA d)) (θ0 : ℝ)
    (q : CompactFourSource α) (c : ι → ℝ) (Sh : ℝ) {T1 : ℝ} (hT1 : filledDoublingA d ≤ T1) :
    IsSheetField hd0.le hd c Sh T1 (holeSourceField hd0 hd hα hα1 hδ hδ1 t θ0 q)
      (fun y => (filledDoublingScale d y.1) ^ 2 *
        filledPhysicalPeriodizedForcing t θ0 q.val (sheetJetPoint (filledDoublingA d) y)) :=
  let hc := filledPeriodizedCorrectionCLM_spec hd0 hd hα hα1 hδ hδ1 t θ0 q
  correction_isSheetField hd0.le hd hα1.le hδ.le hδ1.le _ _ hc.2.1 (fun p _ => hc.1 p)
    (continuous_filledPhysicalPeriodizedForcing hd0.le hd t θ0 q.val q.property) c Sh hT1


end Steklov.Realization.Analytic
