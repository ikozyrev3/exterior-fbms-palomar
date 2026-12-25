module

public import SteklovLean.Realization.Analytic.HoleGlobalCorrectionValueBound

@[expose] public section

/-! Genuine global point-value coefficient is monotone in observation
displacement. A finite radial strip and its forward rectangles have an
explicit cap; no near-source coordinate disk is imposed. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set

theorem holeGlobalCorrectionValueBound_mono_displacement {d R N u v : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (hα : 0<(α : ℝ)) (hR : 0≤R) (hN : 0≤N)
    (t : Ici (filledDoublingA d)) (huv : |u-t.val|≤|v-t.val|) :
    holeGlobalCorrectionValueBound α d t.val u R N≤holeGlobalCorrectionValueBound α d t.val v R N := by
  have hk := filledDoublingScale_pos hd0 hd t.property
  have hM : 0≤Real.pi*holeResidualSharpCompactConstant α*R*N+
      (2+|Real.log R|/Real.log 2)*(4*Real.pi*holeGlobalMetricResidualConstant α*R*N) := by
    positivity [holeResidualSharpCompactConstant_nonneg hα,holeGlobalMetricResidualConstant_nonneg hα]
  unfold holeGlobalCorrectionValueBound
  dsimp only
  gcongr

theorem observation_displacement_le_forward_strip_cap {a t b s h : ℝ}
    (hs : a≤s) (hsb : s≤b+2*h) (hh : 2*h≤1) :
    |s-t|≤|t+(|a-t|+|b+1-t|)-t| := by
  have hcap : 0≤|a-t|+|b+1-t| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  rw [add_sub_cancel_left,abs_of_nonneg hcap]
  apply abs_le.mpr
  constructor <;> linarith [neg_abs_le (a-t),le_abs_self (b+1-t),abs_nonneg (a-t),abs_nonneg (b+1-t)]

end Steklov.Realization.Analytic
