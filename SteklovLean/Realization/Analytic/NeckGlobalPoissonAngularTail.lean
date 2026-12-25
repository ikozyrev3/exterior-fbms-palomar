module

public import SteklovLean.Realization.Analytic.NeckGlobalPoissonAngularDifferences
public import SteklovLean.Realization.Analytic.NeckGlobalPoissonRadialFarTail

@[expose] public section

/-! Exact evaluation and angular difference bound for the actual far Bochner tail. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set MeasureTheory
local instance localInstance_7b969142_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem globalPoissonRadialFarTail_value {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (q : Source GlobalAngularCylinder α) (s : ℝ) {L : ℝ} (hL : 0 ≤ L) (θ : AddCircle (2*Real.pi)) :
    globalPoissonRadialFarTail q L s θ = ∫ d in Ioi L, globalPoissonRadialDefect q s d θ := by
  have hi := integrableOn_globalPoissonRadialDefectCircle_tail hα0 q hL s
  have h := (ContinuousMap.evalCLM (R := ℝ) θ).integral_comp_comm hi
  change (∫ d in Ioi L, globalPoissonRadialDefectCircle q s d) θ = _
  apply h.symm.trans
  apply integral_congr_ae
  apply (ae_restrict_iff' measurableSet_Ioi).mpr
  exact Filter.Eventually.of_forall fun d hd => globalPoissonRadialDefectCircle_value q s (hL.trans_lt hd) θ

theorem abs_globalPoissonRadialFarTail_angle_sub_le {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (q : Source GlobalAngularCylinder α) (s : ℝ) {L a b : ℝ} (hL : Real.log 2 ≤ L) (hab : a ≤ b) :
    |globalPoissonRadialFarTail q L s (b : AddCircle (2*Real.pi))-
      globalPoissonRadialFarTail q L s (a : AddCircle (2*Real.pi))| ≤
      1360*Real.exp (-L)*‖q‖*(b-a) := by
  have hL0 : 0 ≤ L := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le.trans hL
  have hi (θ : AddCircle (2*Real.pi)) :
      IntegrableOn (fun d => globalPoissonRadialDefect q s d θ) (Ioi L) volume :=
    (integrableOn_globalPoissonRadialDefect hα0 q s θ).mono_set (fun _ hd => hL0.trans_lt hd)
  rw [globalPoissonRadialFarTail_value hα0 q s hL0,globalPoissonRadialFarTail_value hα0 q s hL0,
    ← integral_sub (hi (b : AddCircle (2*Real.pi))) (hi (a : AddCircle (2*Real.pi)))]
  have hb : ∀ᵐ d ∂volume.restrict (Ioi L),
      ‖globalPoissonRadialDefect q s d (b : AddCircle (2*Real.pi))-
        globalPoissonRadialDefect q s d (a : AddCircle (2*Real.pi))‖ ≤
        (1360*‖q‖*(b-a))*Real.exp (-d) := by
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    apply Filter.Eventually.of_forall
    intro d hd
    have hr : Real.exp (-d) ≤ (1 : ℝ)/2 := by
      calc
        _ ≤ Real.exp (-(Real.log 2)) := Real.exp_le_exp.mpr (neg_le_neg (hL.trans hd.le))
        _ = _ := by rw [Real.exp_neg,Real.exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num
    exact abs_globalPoissonRadialDefect_angle_sub_far_le q s (hL0.trans_lt hd) hr hab
  have h := norm_integral_le_of_norm_le ((integrableOn_exp_neg_Ioi L).const_mul (1360*‖q‖*(b-a))) hb
  rw [Real.norm_eq_abs,integral_const_mul,integral_exp_neg_Ioi] at h
  exact h.trans_eq (by ring)

end Steklov.Realization.Analytic.Neck
