module

public import SteklovLean.Realization.Finite.BridgeForceRing

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder
set_option maxHeartbeats 1800000

theorem force_tail_parameter {q y r a : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hq : q = a/r) (hs : q ≤ 1/(2*Real.cosh 1)) (hy : 1/2 < y) :
    q < y ∧ 1 ≤ y*r/a ∧ 1 < Real.arcosh (y*r/a) := by
  subst q
  have hc := Real.one_le_cosh 1
  have hp := Real.cosh_pos 1
  have ht := (le_div_iff₀ (by positivity : 0 < 2*Real.cosh 1)).mp hs
  have hu : a/r*Real.cosh 1 < y := by linarith
  refine ⟨by nlinarith [div_pos ha hr],?_⟩
  have hv : Real.cosh 1 < y*r/a := by
    field_simp at hu ⊢
    linarith
  refine ⟨hc.trans hv.le,?_⟩
  simpa only [Real.arcosh_cosh zero_le_one] using
    Real.strictMonoOn_arcosh (mem_Ioi.mpr hp) (mem_Ioi.mpr (hp.trans hv)) hv


