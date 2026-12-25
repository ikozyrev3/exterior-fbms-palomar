module

public import SteklovLean.Realization.Analytic.NeckGlobalPoissonRadialFarTail

@[expose] public section

/-! Exact near/far decomposition and quantitative smallness of the actual singular near integral. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set MeasureTheory
local instance localInstance_0e63e382_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def globalPoissonRadialNearIntegral {α : ℝ≥0} (q : Source GlobalAngularCylinder α) (ε s : ℝ) :
    C(AddCircle (2*Real.pi),ℝ) := ∫ d in Ioc (0 : ℝ) ε, globalPoissonRadialDefectCircle q s d

theorem globalPoissonRadialDefectBochner_eq_near_add_tail {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (q : Source GlobalAngularCylinder α) {ε : ℝ} (hε : 0 ≤ ε) (s : ℝ) :
    globalPoissonRadialDefectBochner q s =
      globalPoissonRadialNearIntegral q ε s+globalPoissonRadialFarTail q ε s := by
  unfold globalPoissonRadialDefectBochner globalPoissonRadialNearIntegral globalPoissonRadialFarTail
  rw [← Ioc_union_Ioi_eq_Ioi hε]
  exact setIntegral_union₀ Ioc_disjoint_Ioi_same.aedisjoint measurableSet_Ioi.nullMeasurableSet
    ((integrableOn_globalPoissonRadialDefectCircle hα0 q s).mono_set (fun _ h => h.1))
    (integrableOn_globalPoissonRadialDefectCircle_tail hα0 q hε s)

theorem norm_globalPoissonRadialDefectCircle_near_le {α : ℝ≥0}
    (q : Source GlobalAngularCylinder α) (s : ℝ) {d : ℝ} (hd : 0 < d)
    (hr : (1 : ℝ)/2 ≤ Real.exp (-d)) :
    ‖globalPoissonRadialDefectCircle q s d‖ ≤ 4*‖q‖*d^((α : ℝ)-1) := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro θ
  simpa only [globalPoissonRadialDefectCircle_value q s hd,Real.norm_eq_abs] using!
    abs_globalPoissonRadialDefect_near_le q s hd hr θ

theorem norm_globalPoissonRadialNearIntegral_le {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (q : Source GlobalAngularCylinder α) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ Real.log 2) (s : ℝ) :
    ‖globalPoissonRadialNearIntegral q ε s‖ ≤ 4*‖q‖*ε^(α : ℝ)/(α : ℝ) := by
  have hi : IntegrableOn (fun d : ℝ => (4*‖q‖)*d^((α : ℝ)-1)) (Ioc 0 ε) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hε0).mp
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < (α : ℝ)-1)).const_mul (4*‖q‖))
  have hb : ∀ᵐ d ∂volume.restrict (Ioc (0 : ℝ) ε),
      ‖globalPoissonRadialDefectCircle q s d‖ ≤ (4*‖q‖)*d^((α : ℝ)-1) := by
    apply (ae_restrict_iff' measurableSet_Ioc).mpr
    apply Filter.Eventually.of_forall
    intro d hd
    have hr : (1 : ℝ)/2 ≤ Real.exp (-d) := by
      calc
        _ = Real.exp (-(Real.log 2)) := by rw [Real.exp_neg,Real.exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num
        _ ≤ _ := Real.exp_le_exp.mpr (neg_le_neg (hd.2.trans hε))
    exact norm_globalPoissonRadialDefectCircle_near_le q s hd.1 hr
  have h := norm_integral_le_of_norm_le hi hb
  have he : (∫ d in Ioc (0 : ℝ) ε, (4*‖q‖)*d^((α : ℝ)-1)) =
      4*‖q‖*ε^(α : ℝ)/(α : ℝ) := by
    rw [← intervalIntegral.integral_of_le hε0,intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : -1 < (α : ℝ)-1)),
      show (α : ℝ)-1+1 = (α : ℝ) by ring,Real.zero_rpow (ne_of_gt hα0),sub_zero]
    ring
  exact h.trans_eq he


end Steklov.Realization.Analytic.Neck
