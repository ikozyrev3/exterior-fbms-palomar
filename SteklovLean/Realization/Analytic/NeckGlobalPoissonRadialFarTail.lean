module

public import SteklovLean.Realization.Analytic.NeckGlobalPoissonDefectBochner
public import SteklovLean.Realization.Analytic.NeckGlobalPoissonRadialDifferences

@[expose] public section

/-! The actual far Bochner tail has the original radial Holder exponent, with an explicit bound. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set MeasureTheory
local instance localInstance_71da9c2f_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def globalPoissonRadialFarTail {α : ℝ≥0} (q : Source GlobalAngularCylinder α) (a s : ℝ) :
    C(AddCircle (2*Real.pi),ℝ) := ∫ d in Ioi a, globalPoissonRadialDefectCircle q s d

theorem integrableOn_globalPoissonRadialDefectCircle_tail {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (q : Source GlobalAngularCylinder α) {a : ℝ} (ha : 0 ≤ a) (s : ℝ) :
    IntegrableOn (globalPoissonRadialDefectCircle q s) (Ioi a) volume :=
  (integrableOn_globalPoissonRadialDefectCircle hα0 q s).mono_set (fun _ hd => ha.trans_lt hd)

theorem norm_globalPoissonRadialDefectCircle_sub_far_le {α : ℝ≥0}
    (q : Source GlobalAngularCylinder α) (s t : ℝ) {d : ℝ} (hd : 0 < d)
    (hr : Real.exp (-d) ≤ (1 : ℝ)/2) :
    ‖globalPoissonRadialDefectCircle q s d-globalPoissonRadialDefectCircle q t d‖ ≤
      160*‖q‖*|s-t|^(α : ℝ)*Real.exp (-d) := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro θ
  simpa only [ContinuousMap.sub_apply,globalPoissonRadialDefectCircle_value q s hd,
    globalPoissonRadialDefectCircle_value q t hd,Real.norm_eq_abs] using!
    abs_globalPoissonRadialDefect_sub_far_le q s t hd hr θ

theorem norm_globalPoissonRadialFarTail_sub_le {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (q : Source GlobalAngularCylinder α) {a : ℝ} (ha : Real.log 2 ≤ a) (s t : ℝ) :
    ‖globalPoissonRadialFarTail q a s-globalPoissonRadialFarTail q a t‖ ≤
      160*Real.exp (-a)*‖q‖*|s-t|^(α : ℝ) := by
  have ha0 : 0 ≤ a := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le.trans ha
  have hb : ∀ᵐ d ∂volume.restrict (Ioi a),
      ‖globalPoissonRadialDefectCircle q s d-globalPoissonRadialDefectCircle q t d‖ ≤
        (160*‖q‖*|s-t|^(α : ℝ))*Real.exp (-d) := by
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    apply Filter.Eventually.of_forall
    intro d hd
    change a < d at hd
    have hr : Real.exp (-d) ≤ (1 : ℝ)/2 := by
      calc
        _ ≤ Real.exp (-(Real.log 2)) := Real.exp_le_exp.mpr (by linarith)
        _ = _ := by rw [Real.exp_neg,Real.exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num
    exact norm_globalPoissonRadialDefectCircle_sub_far_le q s t (ha0.trans_lt hd) hr
  unfold globalPoissonRadialFarTail
  rw [← integral_sub (integrableOn_globalPoissonRadialDefectCircle_tail hα0 q ha0 s)
    (integrableOn_globalPoissonRadialDefectCircle_tail hα0 q ha0 t)]
  have h := norm_integral_le_of_norm_le
    ((integrableOn_exp_neg_Ioi a).const_mul (160*‖q‖*|s-t|^(α : ℝ))) hb
  rw [integral_const_mul,integral_exp_neg_Ioi] at h
  exact h.trans_eq (by ring)

end Steklov.Realization.Analytic.Neck
