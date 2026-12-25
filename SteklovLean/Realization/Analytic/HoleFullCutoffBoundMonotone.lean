module

public import SteklovLean.Realization.Analytic.HoleJointFullCutoffBound

@[expose] public section

/-! Fixed coefficient envelopes give a linear-in-hole-radius residual bound. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck

theorem holeJointFullCutoffBoundValue_envelope (α : ℝ≥0) {R s v n a b c d B C : ℝ}
    (hR : 0≤R) (hs : 0≤s) (hs1 : s≤1) (hv : 0≤v) (hn : 0≤n) (ha : 0≤a)
    (hb0 : 0≤b) (hc0 : 0≤c) (hd0 : 0≤d) (hb : b≤B) (hc : c≤B) (hd : d≤C) :
    holeJointFullCutoffBoundValue α R s v n a b c d≤
      R*holeJointFullCutoffBoundValue α 1 1 v n a B B C := by
  have hW := weightedPoissonJointConstant_nonneg α
  have hC0 := holeDyadicCutoffConstant_nonneg 0
  have hC1 := holeDyadicCutoffConstant_nonneg 1
  have hB : 0≤B := hb0.trans hb
  have hC : 0≤C := hd0.trans hd
  have hmono : holeJointFullCutoffBoundValue α R s v n a b c d≤
      holeJointFullCutoffBoundValue α R 1 v n a B B C := by
    unfold holeJointFullCutoffBoundValue
    gcongr
  exact hmono.trans_eq (by unfold holeJointFullCutoffBoundValue; ring)

end Steklov.Realization.Analytic
