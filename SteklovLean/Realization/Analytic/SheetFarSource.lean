module

public import SteklovLean.Realization.Analytic.SheetHoleSourceTraces

@[expose] public section

/-! For lem:sheet, particular solutions: the part of the source away from the holes, with the weight `e^{δt}` at the end.
The solution of lem:filled has traces `O((1+1/|d|)‖F‖)` on every half cut. -/

noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory Filter
local instance localInstance_5190e3ed_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Scaled patch norms at radius at most one are controlled by the norm of the jet. -/
theorem filledPhysicalScaledPatchC2Norm_le_norm (d : ℝ) {k R : ℝ} (hk : 0 < k) (hklo : 1 / 2 ≤ k) (hR : 0 ≤ R)
    (hR1 : R ≤ 1) (base : ℝ × ℝ) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (Z : Set (filledDoublingComplexEndDomain d k base)) (E : FilledC2HolderJet (filledDoublingA d) α) :
    filledPhysicalScaledPatchC2Norm d hk base R Z E ≤ 46080 * ‖E‖ := by
  have hn := norm_nonneg E
  have hh0 : 0 ≤ R / 8 / k := by positivity
  have hh1 : R / 8 / k ≤ 1 := (div_le_one hk).mpr (by linarith)
  have hv (i : Fin 6) (n : ℕ) (p : FilledCylinder (filledDoublingA d)) :
      (R / 8 / k) ^ n * |values (E.val i) p| ≤ ‖E‖ := by
    have h1 := mul_le_mul (pow_le_one₀ hh0 hh1 : (R / 8 / k) ^ n ≤ 1) (abs_filledC2HolderJet_values_le E i p)
      (abs_nonneg _) zero_le_one
    linarith
  have h1 := filledScaledPatchC2Norm_le E (filledDoublingPhysicalEndCylinderMap d k base '' Z) hh0 hn hn
    (fun p _ => abs_filledC2HolderJet_values_le E 0 p)
    (fun i p _ => by have := hv ⟨i.val + 1, by omega⟩ 1 p; rw [pow_one] at this; linarith)
    (fun i p _ => by have := hv ⟨i.val + 3, by omega⟩ 2 p; linarith)
    (fun i => by
      have hq : ‖quotient (E.val i)‖ ≤ ‖E‖ := by
        have h : ‖quotient (E.val i)‖ ≤ ‖E.val i‖ := by rw [norm_source_eq]; exact le_max_right _ _
        exact h.trans (norm_filledC2HolderJet_coordinate_le E i)
      have hp : (R / 8 / k) ^ 2 * (R / 8 / k) ^ (α : ℝ) ≤ 1 :=
        mul_le_one₀ (pow_le_one₀ hh0 hh1) (Real.rpow_nonneg hh0 _) (Real.rpow_le_one hh0 hh1 α.property)
      have := mul_le_mul hp hq (norm_nonneg _) zero_le_one
      linarith)
  have h2 := filledPhysicalScaledPatchC2Norm_le d hk (by positivity : 0 ≤ R / 8) base Z E
  have h3 := filledPhysicalScaledPatchC2Norm_eight_le d hk (by positivity : 0 ≤ R / 8) base hα1 Z E
  rw [show 8 * (R / 8) = R by ring] at h3
  linarith

/-- The solution of lem:filled for a source `F` with the weight `e^{δt}`. -/
def farSourceField {d δ : ℝ} {α : ℝ≥0} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (hδ : 0 < δ) (hδ1 : δ < 1) (F : FilledCylinderSource (filledDoublingA d) α) : ℝ × ℝ → ℝ :=
  let z := filledDoublingInverseCLM hd0 hd hα hα1 hδ hδ1 F
  filledNativeOmegaCorrection hd hα1.le hδ.le hδ1.le z.1 z.2

/-- It is a sheet field; the source in the native equation is `e^{-δt} F` divided by the conjugation factor. -/
theorem farSourceField_isSheetField {ι : Type*} {d δ : ℝ} {α : ℝ≥0} (hd0 : FilledPole d) (hd : d ≤ 1 / 2)
    (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (hδ : 0 < δ) (hδ1 : δ < 1) (F : FilledCylinderSource (filledDoublingA d) α)
    (c : ι → ℝ) (Sh : ℝ) {T1 : ℝ} (hT1 : filledDoublingA d ≤ T1) :
    IsSheetField hd0.le hd c Sh T1 (farSourceField hd0 hd hα hα1 hδ hδ1 F)
      (fun y => (filledDoublingScale d y.1) ^ 2 * (Real.exp (-δ * (sheetJetPoint (filledDoublingA d) y).1.val) *
        values F (sheetJetPoint (filledDoublingA d) y) /
          filledNativeToCylinderFactor d (sheetJetPoint (filledDoublingA d) y).1.val)) := by
  have hf (s : ℝ) : filledNativeToCylinderFactor d s ≠ 0 :=
    (mul_pos (pow_pos (filledDoublingScale_pos_all hd0.le hd s) 2) (Real.exp_pos _)).ne'
  have hc := filledDoublingInverseCLM_spec hd0 hd hα hα1 hδ hδ1 F
  have ht : Continuous fun p : FilledCylinder (filledDoublingA d) => p.1.val := continuous_subtype_val.comp continuous_fst
  refine correction_isSheetField hd0.le hd hα1.le hδ.le hδ1.le _ _ hc.2.2.1
    (P := fun p => Real.exp (-δ * p.1.val) * values F p / filledNativeToCylinderFactor d p.1.val)
    (fun p hp => (hc.2.1 p hp).trans (mul_div_cancel₀ _ (hf _)).symm) ?_ c Sh hT1
  exact ((Real.continuous_exp.comp (continuous_const.mul ht)).mul (values F).continuous).div
    ((contDiff_filledNativeToCylinderFactor hd0.le hd).continuous.comp ht) fun p => hf _

/-- **Traces for the part of the source away from the holes**: `B (1 + 1/|d|) ‖F‖` on every half cut, with `B` depending
only on `α` and `δ`. -/
theorem farSourceField_cut_traces {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {d R : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (t : Ici (filledDoublingA d)) (θ1 : ℝ),
      t.val = filledDoublingA d → 0 < R → R ≤ 1 → ∀ F : FilledCylinderSource (filledDoublingA d) α,
        HalfCutNeumannTraces α d t.val θ1 R (farSourceField hd0 hd hα hα1 hδ hδ1 F) (fun _ => 0) (fun _ => 0)
          (B * (1 + |d|⁻¹) * ‖F‖) := by
  have hK := filledCylinderCompleteC2Constant_nonneg α hδ hδ1
  have hΩ : 0 ≤ filledOmegaC2JetBound :=
    (norm_nonneg _).trans (norm_filledOmegaC2Jet_le (d := 1 / 2) (α := α) (FilledRange.of_nonneg (by norm_num)) le_rfl hα1.le)
  refine ⟨(256 * (1 + 2 * Real.exp 2) + 1) * (320 * (46080 * (16 * filledOmegaC2JetBound *
    (16 * filledCylinderCompleteC2Constant α δ)))), by positivity, ?_⟩
  intro d R hd0 hd t θ1 hcentre hR hR1 F
  let z := filledDoublingInverseCLM hd0 hd hα hα1 hδ hδ1 F
  have hc := filledDoublingInverseCLM_spec hd0 hd hα hα1 hδ hδ1 F
  have hk := filledDoublingScale_pos hd0.le hd t.property
  have hklo := le_trans (filledDoublingC_lower hd) (filledDoublingScale_lower hd0.le hd t.property)
  have h1 := filledNativeBoundaryCircleJets_pair_norm_le hd0.le hd hα hα1.le hδ.le hδ1.le z.1 z.2 hc.2.2.1 hk hklo hR.le hR1 θ1
  have h2 := filledPhysicalScaledPatchC2Norm_le_norm d hk hklo hR.le hR1 (filledDoublingA d + 3, θ1) hα1.le
    (filledBoundaryCirclePatch d (filledDoublingScale d t.val) θ1)
    (filledNativeShiftedNeumannJet hd0.le hd hα hα1.le hδ.le hδ1.le z.1 z.2 hc.2.2.1 3)
  have h3 := norm_filledNativeShiftedNeumannJet_le hd0.le hd hα hα1.le hδ.le hδ1.le z.1 z.2 hc.2.2.1 3
  have h4 : |z.1| + 16 * ‖z.2‖ ≤ 16 * (filledCylinderCompleteC2Constant α δ * (1 + |d|⁻¹) * ‖F‖) := by
    have := hc.2.2.2.1
    have h0 := abs_nonneg z.1
    change |z.1| + ‖z.2‖ ≤ _ at this
    linarith
  have h5 := h3.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
  have h6 := h1.trans (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h5 (by norm_num))) (by norm_num))
  refine (correction_halfCut_traces hd0.le hd hα hα1.le hδ.le hδ1.le z.1 z.2 hc.2.2.1 t θ1 hk hklo hR hR1 hcentre h6).mono
    (le_of_eq ?_)
  ring


end Steklov.Realization.Analytic
