module

public import SteklovLean.Realization.Nonlinear.MatchedEdgeCharts
public import SteklovLean.Realization.Nonlinear.SphereEdges

@[expose] public section

/-! **The pieces of the broken surface are charts of the surface `M`**: every point of a half neck away from its ends, and every point of a sheet outside or on the cuts, has a neighbourhood in its piece that covers a neighbourhood in `M`. -/
noncomputable section
open scoped NNReal ContDiff Topology RealInnerProductSpace
open Set Filter Metric Function
namespace Steklov.Realization.Nonlinear
open Analytic Holder Neck Collar Jets
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.ForceBallField
open SteklovLean.Realization.Finite.StackOuter hiding planeC
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
local instance localInstance_594ed7a5_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ
variable {EF EH I : Type} {T : I → ReferenceSheet}

/-- The edges of the half necks and of the sheets lie on the sphere, the latter up to points a little inside the cuts. -/
structure _root_.Steklov.Realization.Analytic.SurfaceCharts.HasSphereEdges (G : SurfaceCharts EF EH I T) (R : ℝ) : Prop where
  neck : ∀ e (x : Pl), |x.2| = Real.pi / 2 → ‖G.qH e (G.YH e x)‖ = 1
  sheet : ∀ i (q : Pl), q.1 = filledDoublingA (T i).d → (∀ j, 3 / 4 * sheetHole R (T i).tF j < holeDist (sheetTau (T i).tF j) (mixAngle (T i).θF (T i).θH j) q) → ‖G.X i q‖ = 1

/-- Every point of `M` has a chart. -/
def HasCharts (M : Set ExteriorAmbient) : Prop := ∀ X ∈ M, ∃ Ψ D z, InitialError.surfaceChart M Ψ D z ∧ Ψ z = X

variable {G : SurfaceCharts EF EH I T} {SF : EF → ℝ} {SH : EH → ℝ} {R m : ℝ} {M : Set ExteriorAmbient}

theorem _root_.Steklov.Realization.Analytic.SurfaceCharts.AreEdgeCharts.neck_chart (h : G.AreEdgeCharts SF SH R m M) (o : G.HasSphereEdges R) (hm : 0 < m) (ext : ∀ X ∈ M, 1 ≤ ‖X‖) (ch : HasCharts M) {e : EH} (ha : 0 < G.aH e) {x : Pl} (h1 : |x.1| < SH e) (h2 : |x.2| ≤ Real.pi / 2) :
    ∃ E, IsEdgeExtension (halfBox (SH e)) (0, 1) (m * (G.aH e * Real.cosh x.1)) (fun y => G.qH e (G.YH e y)) x E ∧ InitialError.surfaceChart M E (halfBox (SH e)) x := by
  have hS : 0 < SH e := (abs_nonneg _).trans_lt h1
  have k := h.neckH e x ⟨h1.le, h2⟩
  have near : ∀ᶠ y : Pl in 𝓝 x, |y.1| < SH e := (continuous_fst.abs.continuousAt (x := x)).eventually (gt_mem_nhds h1)
  have pi := Real.pi_pos
  refine k.surfaceChart (mul_pos hm (mul_pos ha (Real.cosh_pos _))) ext (halfBox_convex _) (halfBox_fat hS) (ch _ (k.into.self_of_nhdsWithin k.mem)) ?_
  rcases h2.lt_or_eq with lt | eq
  · refine .inl ?_
    filter_upwards [near, (continuous_snd.abs.continuousAt (x := x)).eventually (gt_mem_nhds lt)] with y a b using ⟨a.le, b.le⟩
  · -- the edge `s φ = π/2`
    obtain ⟨s, hs, ss⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ x.2 = s * (Real.pi / 2) := by
      rcases abs_eq (by positivity) |>.mp eq with h | h
      · exact ⟨1, .inl rfl, by rw [h, one_mul]⟩
      · exact ⟨-1, .inr rfl, by rw [h]; ring⟩
    have s2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    refine .inr ⟨(-s) • ContinuousLinearMap.snd ℝ ℝ ℝ, -s, by rcases hs with rfl | rfl <;> norm_num, ⟨?_, ?_⟩, ?_⟩
    · have far : ∀ᶠ y : Pl in 𝓝 x, -(Real.pi / 2) < s * y.2 := by
        refine (by fun_prop : ContinuousAt (fun y : Pl => s * y.2) x).eventually (lt_mem_nhds ?_)
        change -(Real.pi / 2) < s * x.2
        rw [ss, ← mul_assoc, s2, one_mul]; linarith
      filter_upwards [near, far] with y a b
      change (|y.1| ≤ SH e ∧ |y.2| ≤ Real.pi / 2) ↔ -s * x.2 ≤ -s * y.2
      rw [ss, and_iff_right a.le, abs_le]
      have : -s * (s * (Real.pi / 2)) = -(Real.pi / 2) := by linear_combination -(Real.pi / 2) * s2
      rw [this]
      rcases hs with rfl | rfl
      · exact ⟨fun h => by linarith [h.2], fun h => ⟨by linarith, by linarith⟩⟩
      · exact ⟨fun h => by linarith [h.1], fun h => ⟨by linarith, by linarith⟩⟩
    · change 0 < -s * (-s * 1)
      nlinarith
    · refine Eventually.of_forall fun y hy => o.neck e y ?_
      change -s * y.2 = -s * x.2 at hy
      have : y.2 = x.2 := by rcases hs with rfl | rfl <;> linarith
      rw [this, eq]

theorem _root_.Steklov.Realization.Analytic.SurfaceCharts.AreEdgeCharts.sheet_chart (h : G.AreEdgeCharts SF SH R m M) (o : G.HasSphereEdges R) (hm : 0 < m) (ext : ∀ X ∈ M, 1 ≤ ‖X‖) (ch : HasCharts M) {i : I} (hs : ∀ t, 0 < filledDoublingScale (T i).d t) (hR : ∀ j : Fin (T i).γ ⊕ Fin (T i).β, 0 < sheetHole R (T i).tF j) {q : Pl} (h1 : filledDoublingA (T i).d ≤ q.1)
    (h2 : ∀ j, sheetHole R (T i).tF j ≤ holeDist (sheetTau (T i).tF j) (mixAngle (T i).θF (T i).θH j) q) :
    ∃ E, IsEdgeExtension {q | filledDoublingA (T i).d ≤ q.1} (1, 0) (m * filledDoublingScale (T i).d q.1) (G.X i) q E ∧ InitialError.surfaceChart M E {q | filledDoublingA (T i).d ≤ q.1} q := by
  have k := h.sheet i q h1 h2
  have cv : Convex ℝ {q : Pl | filledDoublingA (T i).d ≤ q.1} := (convex_Ici (filledDoublingA (T i).d)).is_linear_preimage (f := fun q : Pl => q.1) ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have fat : (_root_.interior {q : Pl | filledDoublingA (T i).d ≤ q.1}).Nonempty := by
    refine ⟨(filledDoublingA (T i).d + 1, 0), mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [(continuous_fst.continuousAt (x := ((filledDoublingA (T i).d + 1, 0) : Pl))).eventually (lt_mem_nhds (show filledDoublingA (T i).d < filledDoublingA (T i).d + 1 by linarith))] with y hy using le_of_lt hy
  refine k.surfaceChart (mul_pos hm (hs _)) ext cv fat (ch _ (k.into.self_of_nhdsWithin k.mem)) ?_
  rcases h1.lt_or_eq with lt | eq
  · exact .inl ((continuousAt_fst.eventually (lt_mem_nhds lt)).mono fun y hy => le_of_lt hy)
  · refine .inr ⟨ContinuousLinearMap.fst ℝ ℝ ℝ, 1, one_ne_zero, ⟨Eventually.of_forall fun y => ?_, ?_⟩, ?_⟩
    · change filledDoublingA (T i).d ≤ y.1 ↔ q.1 ≤ y.1
      rw [eq]
    · change (0 : ℝ) < 1 * 1
      norm_num
    · have far : ∀ᶠ y in 𝓝 q, ∀ j, 3 / 4 * sheetHole R (T i).tF j < holeDist (sheetTau (T i).tF j) (mixAngle (T i).θF (T i).θH j) y :=
        eventually_all.mpr fun j => (continuous_holeDist _ _).continuousAt.eventually (lt_mem_nhds (by linarith [hR j, h2 j]))
      filter_upwards [far] with y hy e
      exact o.sheet i y ((show y.1 = q.1 from e).trans eq.symm) hy
end Steklov.Realization.Nonlinear
