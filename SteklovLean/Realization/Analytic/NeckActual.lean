module

public import Mathlib
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import SteklovLean.Realization.Finite.ArticleFullPlacement
public import SteklovLean.Realization.Finite.BridgeCurvatureLemma

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Realization.Finite.InitialError
end SteklovLean.Realization.Finite.InitialError

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! **prop:operator, the necks of the actual constructions.** `forced_bridge_operator` for the matched data of the doubling, uniformly for forces `|F| ≤ d²`, and
for the half bridges of the stacking: up to the matching radius `√τ` the operator differs from the one of the reference neck by `C 𝔯 ≤ C √τ`. The middle graph of the data is only known to agree with a smooth middle graph on `|x| ≤ 4 √τ`. -/
noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace Steklov.Realization.Analytic.Jets
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.BridgeCurvature
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.BridgeTail SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.ForceBallField
set_option backward.isDefEq.respectTransparency false


theorem cosh_near {s t : ℝ} (h : |s - t| ≤ 1) : Real.cosh s ≤ 4 * Real.cosh t := by
  have e := Real.exp_one_lt_d9
  obtain ⟨h1, h2⟩ := abs_le.mp h
  have b1 : Real.exp s ≤ Real.exp 1 * Real.exp t := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have b2 : Real.exp (-s) ≤ Real.exp 1 * Real.exp (-t) := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have p1 := Real.exp_pos t
  have p2 := Real.exp_pos (-t)
  rw [Real.cosh_eq, Real.cosh_eq]
  nlinarith


/-- **The placement at the full centres.** The frame of a full bridge is `X ↦ x(p) + Q X` with the position `x(p)` of the pole on the critical catenoid, which lies
outside the unit ball. The distance is not bounded above: it tends to infinity as `d → 0`. -/
theorem full_placement {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (p : SteklovLean.FraserSargentProperEmbedding.HalfCylinder (Real.artanh c)) :
    (∀ X, fullPlace hc hc1 p X = annulusCylinderPosition c p + fullFrame hc hc1 p.1 (Real.Angle.toReal p.2) X) ∧
      1 ≤ ‖annulusCylinderPosition c p + fullFrame hc hc1 p.1 (Real.Angle.toReal p.2) (bridgeCentre false)‖ := by
  refine ⟨fun _ => rfl, ?_⟩
  have e : bridgeCentre false = 0 := by simp [bridgeCentre]
  rw [e, map_zero, add_zero]
  obtain ⟨t, θ⟩ := p
  have h := annulusCylinderPosition_coe c t (Real.Angle.toReal θ)
  have h' : ((Real.Angle.toReal θ : ℝ) : Real.Angle) = θ := Real.Angle.coe_toReal θ
  rw [show (t, θ) = (t, ((Real.Angle.toReal θ : ℝ) : Real.Angle)) by rw [h']]
  rw [show annulusCylinderPosition c (t, ((Real.Angle.toReal θ : ℝ) : Real.Angle)) = _ from h]
  exact annulusPosition_norm_ge_one_of_boundary hc hc1 t.2

/-- **The placement at the half centres.** The frames `halfFrame` and `stackFrame` are linear isometries, so the centre lies on the unit sphere. -/
theorem half_placement (Q : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) : 1 ≤ ‖(0 : ExteriorAmbient) + Q (bridgeCentre true)‖ := by
  rw [zero_add, Q.norm_map]
  simp [bridgeCentre, sphereChartXAxis]


end Steklov.Realization.Analytic.Jets
