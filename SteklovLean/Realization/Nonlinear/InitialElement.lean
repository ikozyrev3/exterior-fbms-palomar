module

public import SteklovLean.Realization.Nonlinear.FixedPoint

@[expose] public section

/-! **The initial error as one element of the data space**: the sources of the pieces, with the opposite sign, zero gauges and zero jumps. -/
noncomputable section
open scoped NNReal ContDiff Topology
open Set Filter Metric Function
namespace Steklov.Realization.Nonlinear
open Analytic Holder Neck Interface Jets
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.FreeBoundary
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
local instance localInstance_ba01f8b7_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

variable {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {SF : EF → ℝ} {SH : EH → ℝ} {T : I → ReferenceSheet} {R : ℝ} {hR : 0 < R} {α : ℝ≥0} {δ c0 : ℝ} {𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ}
  {h𝔯 : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF), 0 ≤ 𝔯 i p}

theorem exists_initial (G : SurfaceCharts EF EH I T) {flow : (ExteriorAmbient × ExteriorAmbient) × ℝ → ExteriorAmbient × ExteriorAmbient} {B : ℝ} (hB : 0 ≤ B)
    (sF : ∀ e, ∃ g : AngularSource (SF e) α, (∀ p : Icc (-SF e) (SF e), |p.1| < SF e → ∀ φ : ℝ, values g (p, (φ : AddCircle (2 * Real.pi))) = chartCurvature flow (fun q => G.pF e + G.qF e (G.YF e q)) (G.aF e * Real.cosh p.1) (fun _ => 0) (p.1, φ)) ∧ ‖g‖ ≤ B)
    (sH : ∀ e, ∃ g : HalfAngularSource (SH e) α, (∀ p : HalfAngularCylinder (SH e), |p.1.1| < SH e → |p.2.1| < Real.pi / 2 → values g p = chartCurvature flow (fun q => 0 + G.qH e (G.YH e q)) (G.aH e * Real.cosh p.1.1) (fun _ => 0) (p.1.1, p.2.1)) ∧ ‖g‖ ≤ B)
    (sS : ∀ i, ∃ g : (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).src.Space, ‖g‖ ≤ B ∧ ∀ p, filledDoublingA (T i).d < p.1 → (T i).outside R p →
      (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).src.toFun g (sheetJetPoint (filledDoublingA (T i).d) p) = 𝔯 i (sheetJetPoint (filledDoublingA (T i).d) p) ^ 2 * chartCurvature flow (G.X i) 1 (fun _ => 0) p) :
    ∃ Y : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH, G.ReadsInitial flow Y ∧ ‖Y‖ ≤ B := by
  choose f f1 f2 using sF
  choose h h1 h2 using sH
  choose s s2 s1 using sS
  let Y : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH := ((fun e => -f e, 0, fun e => -h e, 0), fun i => -s i, 0)
  refine ⟨Y, ⟨fun e p hp φ => ?_, fun e p hp hφ => ?_, fun i p o1 o2 => ?_, rfl, rfl, rfl⟩, ?_⟩
  · rw [← f1 e p hp φ]; rfl
  · rw [← h1 e p hp hφ]; rfl
  · rw [← s1 i p o1 o2]
    exact congrFun (map_neg (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).src.toFun (s i)) _
  · refine norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨?_, norm_prod_le_iff.mpr ⟨?_, norm_prod_le_iff.mpr ⟨?_, ?_⟩⟩⟩, norm_prod_le_iff.mpr ⟨?_, ?_⟩⟩
    · exact (pi_norm_le_iff_of_nonneg hB).mpr fun e => (norm_neg (f e)).trans_le (f2 e)
    · exact norm_zero.trans_le hB
    · exact (pi_norm_le_iff_of_nonneg hB).mpr fun e => (norm_neg (h e)).trans_le (h2 e)
    · exact norm_zero.trans_le hB
    · exact (pi_norm_le_iff_of_nonneg hB).mpr fun i => (norm_neg (s i)).trans_le (s2 i)
    · exact norm_zero.trans_le hB


end Steklov.Realization.Nonlinear
