module

public import SteklovLean.Realization.Analytic.NeckGlobalMixedAngularDifferences
public import SteklovLean.Realization.Analytic.NeckGlobalPoissonMixedIntegral

@[expose] public section

/-! Exact singular near/far split of the actual mixed bulk integral, with quantitative bounds. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set MeasureTheory
local instance localInstance_900f50b5_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def globalPoissonMixedNearIntegral {α : ℝ≥0} (q : Source GlobalAngularCylinder α) (ε s : ℝ) (θ : AddCircle (2*Real.pi)) : ℝ :=
  ∫ d in 0..ε, globalPoissonMixedDefect q s d θ

def globalPoissonMixedFarIntegral {α : ℝ≥0} (q : Source GlobalAngularCylinder α) (L s : ℝ) (θ : AddCircle (2*Real.pi)) : ℝ :=
  ∫ d in Ioi L, globalPoissonMixedDefect q s d θ

theorem intervalIntegrable_globalPoissonMixedDefect_near {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (q : Source GlobalAngularCylinder α) (s : ℝ) {ε : ℝ} (hε : 0 ≤ ε) (θ : AddCircle (2*Real.pi)) :
    IntervalIntegrable (fun d => globalPoissonMixedDefect q s d θ) volume 0 ε :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hε).mpr
    ((integrableOn_globalPoissonMixedDefect hα0 q s θ).mono_set (fun _ hd => hd.1))

theorem abs_globalPoissonMixedNearIntegral_le {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (q : Source GlobalAngularCylinder α) (s : ℝ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ Real.log 2) (θ : AddCircle (2*Real.pi)) :
    |globalPoissonMixedNearIntegral q ε s θ| ≤ 2*‖q‖*ε^(α : ℝ)/(α : ℝ) := by
  have hi : IntegrableOn (fun d : ℝ => (2*‖q‖)*d^((α : ℝ)-1)) (Ioc 0 ε) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hε0).mp
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < (α : ℝ)-1)).const_mul (2*‖q‖))
  have hb : ∀ᵐ d ∂volume.restrict (Ioc (0 : ℝ) ε), ‖globalPoissonMixedDefect q s d θ‖ ≤ (2*‖q‖)*d^((α : ℝ)-1) := by
    apply (ae_restrict_iff' measurableSet_Ioc).mpr
    apply Filter.Eventually.of_forall
    intro d hd
    have hr : (1 : ℝ)/2 ≤ Real.exp (-d) := by
      calc
        _ = Real.exp (-(Real.log 2)) := by rw [Real.exp_neg,Real.exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num
        _ ≤ _ := Real.exp_le_exp.mpr (neg_le_neg (hd.2.trans hε))
    exact abs_globalPoissonMixedDefect_near_le q s hd.1 hr θ
  have h := norm_integral_le_of_norm_le hi hb
  have he : (∫ d in Ioc (0 : ℝ) ε, (2*‖q‖)*d^((α : ℝ)-1)) = 2*‖q‖*ε^(α : ℝ)/(α : ℝ) := by
    rw [← intervalIntegral.integral_of_le hε0,intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : -1 < (α : ℝ)-1)),
      show (α : ℝ)-1+1=(α : ℝ) by ring,Real.zero_rpow (ne_of_gt hα0),sub_zero]
    ring
  unfold globalPoissonMixedNearIntegral
  rw [intervalIntegral.integral_of_le hε0]
  exact h.trans_eq he

theorem globalPoissonMixedDefectIntegral_split {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (q : Source GlobalAngularCylinder α) {ε : ℝ} (hε : 0 ≤ ε) (s : ℝ) (θ : AddCircle (2*Real.pi)) :
    globalPoissonMixedDefectIntegral q s θ = globalPoissonMixedNearIntegral q ε s θ+globalPoissonMixedFarIntegral q ε s θ := by
  have hi := integrableOn_globalPoissonMixedDefect hα0 q s θ
  unfold globalPoissonMixedDefectIntegral globalPoissonMixedNearIntegral globalPoissonMixedFarIntegral
  rw [intervalIntegral.integral_of_le hε,← Ioc_union_Ioi_eq_Ioi hε]
  exact setIntegral_union₀ Ioc_disjoint_Ioi_same.aedisjoint measurableSet_Ioi.nullMeasurableSet
    (hi.mono_set (fun _ hd => hd.1)) (hi.mono_set (fun _ hd => hε.trans_lt hd))

theorem globalPoissonMixedNearIntegral_split {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (q : Source GlobalAngularCylinder α) (s : ℝ) {h L : ℝ} (hh : 0 < h) (hL : h ≤ L) (θ : AddCircle (2*Real.pi)) :
    globalPoissonMixedNearIntegral q L s θ = globalPoissonMixedNearIntegral q h s θ+
      (∫ d in h..L, globalPoissonMixedDefect q s d θ) :=
  (intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_globalPoissonMixedDefect_near hα0 q s hh.le θ)
    (intervalIntegrable_globalPoissonMixedDefect_interval q s hh hL θ)).symm

theorem abs_globalPoissonMixedFarIntegral_angle_sub_le {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (q : Source GlobalAngularCylinder α) (s : ℝ) {L a b : ℝ} (hL : Real.log 2 ≤ L) (hab : a ≤ b) :
    |globalPoissonMixedFarIntegral q L s (b : AddCircle (2*Real.pi))-
      globalPoissonMixedFarIntegral q L s (a : AddCircle (2*Real.pi))| ≤ 288*Real.exp (-L)*‖q‖*(b-a) := by
  have hL0 : 0 ≤ L := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le.trans hL
  have hi (θ : AddCircle (2*Real.pi)) : IntegrableOn (fun d => globalPoissonMixedDefect q s d θ) (Ioi L) volume :=
    (integrableOn_globalPoissonMixedDefect hα0 q s θ).mono_set (fun _ hd => hL0.trans_lt hd)
  unfold globalPoissonMixedFarIntegral
  rw [← integral_sub (hi (b : AddCircle (2*Real.pi))) (hi (a : AddCircle (2*Real.pi)))]
  have hb : ∀ᵐ d ∂volume.restrict (Ioi L), ‖globalPoissonMixedDefect q s d (b : AddCircle (2*Real.pi))-
      globalPoissonMixedDefect q s d (a : AddCircle (2*Real.pi))‖ ≤ (288*‖q‖*(b-a))*Real.exp (-d) := by
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    apply Filter.Eventually.of_forall
    intro d hd
    have hr : Real.exp (-d) ≤ (1 : ℝ)/2 := by
      calc
        _ ≤ Real.exp (-(Real.log 2)) := Real.exp_le_exp.mpr (neg_le_neg (hL.trans hd.le))
        _ = _ := by rw [Real.exp_neg,Real.exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num
    exact abs_globalPoissonMixedDefect_angle_sub_far_le q s (hL0.trans_lt hd) hr hab
  have h := norm_integral_le_of_norm_le ((integrableOn_exp_neg_Ioi L).const_mul (288*‖q‖*(b-a))) hb
  rw [Real.norm_eq_abs,integral_const_mul,integral_exp_neg_Ioi] at h
  exact h.trans_eq (by ring)

end Steklov.Realization.Analytic.Neck
