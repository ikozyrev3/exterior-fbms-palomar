module

public import Mathlib
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.Topology.MetricSpace.Snowflaking
public import Mathlib.Topology.Order.Filter
public import Mathlib.Topology.Order.IsLocallyClosed
public import SteklovLean.Realization.Analytic.DoublingFamily
public import SteklovLean.Realization.Finite.StackGraphChart

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace Steklov.Realization.Analytic.Collar
end Steklov.Realization.Analytic.Collar
namespace Steklov.Realization.Analytic.Holder
end Steklov.Realization.Analytic.Holder
namespace Steklov.Realization.Analytic.Jets
end Steklov.Realization.Analytic.Jets
namespace Steklov.Realization.Analytic.Neck
end Steklov.Realization.Analytic.Neck
namespace SteklovLean.Realization.Finite.FreeBoundary
end SteklovLean.Realization.Finite.FreeBoundary

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! **lem:nonlinear, the collars and the exterior condition of the sheets of the constructed doubling.** `doubling_exterior_family`: the outer sheets are exterior at all points at chord distance `≥ τ` from the poles
(the argument of `genusZero_sheet_exterior` for every family of doublings and without the restriction to the retained part). `doubling_half_quadratic_family`, `doubling_full_quadratic`: the collar maps
of `doubling_half_piece_family` and `doubling_full_piece`, together with the quadratic estimate. -/
noncomputable section
open Set Metric Filter Topology Function
open scoped ContDiff NNReal
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.BridgeTail SteklovLean.Realization.Finite.FreeBoundary
open SteklovLean.Realization.Finite.BridgeScale hiding patchPoint
open SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.ForceBallField
open SteklovLean.Realization.Finite.StackOuter hiding planeC
open SteklovLean.FraserSargentProperEmbedding (HalfCylinder)
namespace Steklov.Realization.Nonlinear
open Analytic Holder Neck Collar Jets
set_option maxHeartbeats 1600000
set_option autoImplicit false
local instance localInstance_31c3dbfb_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The radius of the catenoid is large near the full centres. -/
theorem centres_radius_large : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ t : ℝ, |t - realizationCriticalHeight d| ≤ 2 → 30 ≤ annulusRadius (realizationCriticalParameter d) t := by
  filter_upwards [criticalHeight_atTop.eventually_ge_atTop 20, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with d h1 hd t ht
  have n1 : 1 / 4 ≤ neckScale (realizationCriticalParameter d) := critical_neck_lower hd.1 hd.2
  have t1 : 18 ≤ t := by linarith [(abs_le.mp ht).1]
  have h2 : (240 : ℝ) ≤ Real.exp t := by
    have e : Real.exp 18 = Real.exp 1 ^ 18 := by rw [← Real.exp_nat_mul]; norm_num
    refine le_trans ?_ (Real.exp_le_exp.mpr t1)
    rw [e]
    exact (by norm_num : (240 : ℝ) ≤ 2 ^ 18).trans (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 18)
  have h3 : 120 ≤ Real.cosh t := by rw [Real.cosh_eq]; linarith [Real.exp_pos (-t)]
  unfold annulusRadius
  nlinarith

/-- **The outer sheets of every family of doublings are exterior** at the points at chord distance at least `τ` from all poles. -/
theorem doubling_exterior_family {U W : Type} [Fintype U] [Fintype W] {G₀ : ℝ} {Fm : DoublingDataFamily U W} (DF : DoublingFamily G₀ Fm) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ A v₀, Fm d A v₀ → ∀ (i : Fin 2) (q : HalfCylinder (Real.artanh (realizationCriticalParameter d))), poleSeparated A (finiteDoublingWaistScale v₀ d) q →
      1 ≤ ‖outerSheet (realizationCriticalParameter d) (doublingSheets (finiteDoublingWaistScale v₀ d) d A i) q‖ := by
  obtain ⟨ε, hε, E⟩ := collar_axis
  obtain ⟨L, hL, weights⟩ := DF.weights
  filter_upwards [weights, DF.waist, DF.window, bounded_sheet_shift (U := U) (V := W) DF.pos hL, waist_eventually_small DF.pos (show 0 < min (1 / 16) (min (ε / 2) (ε ^ 2 / 16)) by positivity),
    self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds] with d weights waist window H small hd hd1 A v₀ hA i q sep
  change 0 < d at hd
  let τ := finiteDoublingWaistScale v₀ d
  let c := realizationCriticalParameter d
  let Z := outerSheet c (doublingSheets τ d A i) q
  by_contra! hZ
  change ‖Z‖ < 1 at hZ
  have hv := waist A v₀ hA
  obtain ⟨w1, w2, w3⟩ := weights A v₀ hA
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd, by linarith⟩)
  have hshift : ‖Z - annulusCylinderPosition c q‖ ≤ Real.sqrt τ / 4 := H _ hv A w1 w2 w3 i q sep (hZ.le.trans (by norm_num))
  have hnorm : ‖annulusCylinderPosition c q‖ ≤ 1 + Real.sqrt τ / 4 := by
    rw [norm_sub_rev] at hshift
    linarith [norm_sub_norm_le (annulusCylinderPosition c q) Z]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hheight := cylinder_height_bound hc.1 hc.2 (critical_neck_lower hd hd1) q
  obtain ⟨h₁, h₂, h₃⟩ : Real.sqrt τ ≤ 1 / 16 ∧ Real.sqrt τ ≤ ε / 2 ∧ Real.sqrt τ ≤ ε ^ 2 / 16 := by simpa only [le_min_iff] using small _ hv
  have hρ := Real.sqrt_nonneg τ
  have ht : (q.1 : ℝ) - Real.artanh c < min ε 1 := by
    have aux : ((q.1 : ℝ) - Real.artanh c) ^ 2 ≤ 9 * Real.sqrt τ := by
      nlinarith [mul_le_mul_of_nonneg_left (show Real.sqrt τ ≤ 1 by linarith) hρ]
    apply lt_min
    · nlinarith
    · nlinarith
  have ht' : (q.1 : ℝ) ≤ realizationCriticalHeight d + 2 := by
    unfold realizationCriticalHeight
    linarith [(lt_min_iff.mp ht).2, Real.log_nonneg ((one_le_div hd).mpr (by linarith : d ≤ 1))]
  have hf : |doublingSheets τ d A i q| < ε := by
    have hu := window A v₀ hA q ht' sep
    unfold doublingSheets
    split <;> (try rw [abs_neg]) <;> linarith
  have hq' : ‖collarLift q.2 q‖ < ε := by
    simp [collarLift, Prod.norm_def, abs_of_nonneg (sub_nonneg.mpr (mem_Ici.mp q.1.property)), hε]
    refine ⟨(lt_min_iff.mp ht).1, ?_⟩
    change |Real.Angle.toReal (0 : Real.Angle)| < ε
    rw [Real.Angle.toReal_zero, abs_zero]
    exact hε
  obtain ⟨hpos, -⟩ := E hd hd1.le q.2 q (doublingSheets τ d A i) hq' hf
  have rn : ‖rimFrame c q.2 Z‖ = ‖Z‖ := rimFrame_norm q.2 Z
  change 0 ≤ (sphereChartInverse (rimFrame c q.2 Z)).ofLp 0 at hpos
  rw [sphereChartInverse_axis_coord, rn] at hpos
  have n0 : 0 < ‖rimFrame c q.2 Z + sphereChartXAxis‖ := by
    have e1 : ‖sphereChartXAxis‖ = 1 := by simp [sphereChartXAxis]
    have h1 := norm_sub_le (rimFrame c q.2 Z + sphereChartXAxis) (rimFrame c q.2 Z)
    rw [add_sub_cancel_left, e1, rn] at h1
    linarith
  have := mul_pos (show 0 < 2 / ‖rimFrame c q.2 Z + sphereChartXAxis‖ ^ 2 by positivity) (show 0 < 1 - ‖Z‖ ^ 2 by nlinarith [norm_nonneg Z])
  linarith


end Steklov.Realization.Nonlinear
