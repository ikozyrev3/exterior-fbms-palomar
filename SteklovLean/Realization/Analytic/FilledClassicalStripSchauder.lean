module

public import SteklovLean.Realization.Analytic.FilledRadiallyLocalInteriorSchauder
public import SteklovLean.Realization.Analytic.FilledStripRestrictionNorm

@[expose] public section

/-! Radially local estimates stated using the ordinary supremum plus
Mathlib Holder seminorm on an explicit enlarged strip. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Set

def filledStripClassicalSourceNorm {a : ℝ} {α : ℝ≥0} (L R : ℝ)
    (f : FilledCylinderSource a α) : ℝ :=
  ‖values (sourceRestriction (filledRadialStrip a L R) f)‖+
    (nnHolderNorm α (values (sourceRestriction (filledRadialStrip a L R) f)) : ℝ)

theorem filledStripClassicalSourceNorm_nonneg {a : ℝ} {α : ℝ≥0} (L R : ℝ)
    (f : FilledCylinderSource a α) : 0≤filledStripClassicalSourceNorm L R f := by
  exact add_nonneg (norm_nonneg _) (NNReal.coe_nonneg _)


theorem filledInterior_classical_strip_schauder {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) :
    ∃ C : ℝ, 0<C ∧ ∀ {a A : ℝ} (t : Ici a) (ht : a+2≤t.val)
      (U : FilledC2HolderJet a α), 0≤A →
      (∀ p : FilledCylinder a, p.1.val∈Icc (t.val-2) (t.val+3) → |values (U.val 0) p|≤A) → ∀ θ : ℝ,
      filledUnitC2Size U t θ≤
        C*(filledStripClassicalSourceNorm (t.val-5) (t.val+6) (filledJetJacobiSource hα1.le U)+A) := by
  obtain ⟨D,hD,hbound⟩ := filledInterior_radially_local_chart_schauder_bound hα hα1
  have hB : 0≤filledIntervalCutoffProfileBound :=
    (by norm_num : (0 : ℝ)≤1).trans filledIntervalCutoffProfileBound_one_le
  refine ⟨D*(4*filledIntervalCutoffProfileBound+1),by positivity,?_⟩
  intro a A t ht U hA hv θ
  have he := hbound t ht U hA hv θ
  have hp := norm_filledInteriorLocalSource_le_classical_restriction t.val hα hα1.le (filledJetJacobiSource hα1.le U)
  change ‖filledInteriorLocalSource t.val hα1.le (filledJetJacobiSource hα1.le U)‖≤
    4*filledIntervalCutoffProfileBound*filledStripClassicalSourceNorm (t.val-5) (t.val+6) (filledJetJacobiSource hα1.le U) at hp
  have hm := mul_le_mul_of_nonneg_left hp hD.le
  have hKA := mul_nonneg (mul_nonneg hD.le (mul_nonneg (by norm_num : (0 : ℝ)≤4) hB)) hA
  have hq := filledStripClassicalSourceNorm_nonneg (t.val-5) (t.val+6) (filledJetJacobiSource hα1.le U)
  nlinarith only [he,hm,hKA,mul_nonneg hD.le hq]

end Steklov.Realization.Analytic
