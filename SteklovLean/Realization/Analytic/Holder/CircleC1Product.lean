module

public import Mathlib.Topology.MetricSpace.Snowflaking
public import SteklovLean.Realization.Analytic.Holder.CircleC1Jet
public import SteklovLean.Realization.Analytic.Holder.SourceProduct

@[expose] public section

/-! Actual Leibniz products in the complete compatible C1 Holder circle
carrier, without requiring second angular derivatives of the data. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder

def circleC1JetProduct {α : ℝ≥0} (f g : CircleC1Jet α) : CircleC1Jet α := by
  refine ⟨(sourceProduct f.val.1 g.val.1,
    sourceProduct f.val.2 g.val.1+sourceProduct f.val.1 g.val.2),?_⟩
  apply (mem_circleC1JetSubmodule_iff_derivative _).mpr
  intro t
  exact (circleC1Jet_hasDerivAt f t).mul (circleC1Jet_hasDerivAt g t)


theorem norm_circleC1JetProduct_le {α : ℝ≥0} (f g : CircleC1Jet α) :
    ‖circleC1JetProduct f g‖≤4*‖f‖*‖g‖ := by
  have hf0 : ‖f.val.1‖≤‖f‖ := norm_fst_le f.val
  have hf1 : ‖f.val.2‖≤‖f‖ := norm_snd_le f.val
  have hg0 : ‖g.val.1‖≤‖g‖ := norm_fst_le g.val
  have hg1 : ‖g.val.2‖≤‖g‖ := norm_snd_le g.val
  have hp (u v : Source (AddCircle (2*Real.pi)) α) (hu : ‖u‖≤‖f‖) (hv : ‖v‖≤‖g‖) :
      ‖sourceProduct u v‖≤2*‖f‖*‖g‖ :=
    (norm_sourceProduct_le _ _).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hu (by norm_num)) hv (norm_nonneg _) (by positivity))
  change max ‖sourceProduct f.val.1 g.val.1‖
    ‖sourceProduct f.val.2 g.val.1+sourceProduct f.val.1 g.val.2‖≤_
  apply max_le
  · exact (hp _ _ hf0 hg0).trans (by nlinarith [mul_nonneg (norm_nonneg f) (norm_nonneg g)])
  · exact (norm_add_le _ _).trans ((add_le_add (hp _ _ hf1 hg0) (hp _ _ hf0 hg1)).trans_eq (by ring))


end Steklov.Realization.Analytic.Holder
