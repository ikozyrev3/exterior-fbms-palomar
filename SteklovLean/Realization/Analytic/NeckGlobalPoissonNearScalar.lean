module

public import SteklovLean.Realization.Analytic.NeckGlobalPoissonDifferenceDecomposition
public import SteklovLean.Realization.Analytic.NeckGlobalPoissonRadialNearTruncation

@[expose] public section

/-! Exact scalar evaluation and interval decomposition of the actual singular near integral. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set MeasureTheory
local instance localInstance_6f9692af_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem intervalIntegrable_globalPoissonRadialDefect_near {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (q : Source GlobalAngularCylinder α) (s : ℝ) {ε : ℝ} (hε : 0 ≤ ε) (θ : AddCircle (2*Real.pi)) :
    IntervalIntegrable (fun d => globalPoissonRadialDefect q s d θ) volume 0 ε :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hε).mpr
    ((integrableOn_globalPoissonRadialDefect hα0 q s θ).mono_set (fun _ hd => hd.1))

theorem globalPoissonRadialNearIntegral_value {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (q : Source GlobalAngularCylinder α) (s : ℝ) {ε : ℝ} (hε : 0 ≤ ε) (θ : AddCircle (2*Real.pi)) :
    globalPoissonRadialNearIntegral q ε s θ = ∫ d in 0..ε, globalPoissonRadialDefect q s d θ := by
  have hi : IntegrableOn (globalPoissonRadialDefectCircle q s) (Ioc 0 ε) volume :=
    (integrableOn_globalPoissonRadialDefectCircle hα0 q s).mono_set (fun _ hd => hd.1)
  have h := (ContinuousMap.evalCLM (R := ℝ) θ).integral_comp_comm hi
  change (∫ d in Ioc (0 : ℝ) ε, globalPoissonRadialDefectCircle q s d) θ = _
  apply h.symm.trans
  rw [intervalIntegral.integral_of_le hε]
  apply integral_congr_ae
  apply (ae_restrict_iff' measurableSet_Ioc).mpr
  exact Filter.Eventually.of_forall fun d hd => globalPoissonRadialDefectCircle_value q s hd.1 θ

theorem abs_integral_globalPoissonRadialDefect_near_le {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (q : Source GlobalAngularCylinder α) (s : ℝ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ Real.log 2)
    (θ : AddCircle (2*Real.pi)) :
    |∫ d in 0..ε, globalPoissonRadialDefect q s d θ| ≤ 4*‖q‖*ε^(α : ℝ)/(α : ℝ) := by
  rw [← globalPoissonRadialNearIntegral_value hα0 q s hε0 θ]
  exact (ContinuousMap.norm_coe_le_norm _ θ).trans (norm_globalPoissonRadialNearIntegral_le hα0 q hε0 hε s)

theorem integral_globalPoissonRadialDefect_near_split {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (q : Source GlobalAngularCylinder α) (s : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (θ : AddCircle (2*Real.pi)) :
    (∫ d in 0..b, globalPoissonRadialDefect q s d θ) =
      (∫ d in 0..a, globalPoissonRadialDefect q s d θ)+
        (∫ d in a..b, globalPoissonRadialDefect q s d θ) := by
  exact (intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_globalPoissonRadialDefect_near hα0 q s ha.le θ)
    (intervalIntegrable_globalPoissonRadialDefect_interval q s ha hab θ)).symm

end Steklov.Realization.Analytic.Neck
