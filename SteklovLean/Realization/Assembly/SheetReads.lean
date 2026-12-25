module

public import SteklovLean.Realization.Assembly.PieceHeight
public import SteklovLean.Realization.Assembly.SheetEdge
public import SteklovLean.Realization.Nonlinear.SurfaceFreeBoundary

@[expose] public section

/-! **The height of `X_M` on the surface, at the points of the sheets** outside the closed holes. -/
noncomputable section
open Set Metric Filter Function
open scoped ContDiff Topology NNReal
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Collar Analytic.Jets Analytic.Neck Analytic.Interface SteklovLean.Realization.Finite SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Flux
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
local notation "Pl" => ℝ × ℝ

local instance localInstance_98800a60_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩


/-- The radii of the annuli of the height norm on the sheet `T`: larger than the holes, at most one, disjoint; the annuli of the inner centres do not reach the edge. -/
structure SheetRadii (T : ReferenceSheet) (R : ℝ) : Prop where
  above : ∀ j, sheetHole R T.tF j < T.κ j
  one : ∀ j, T.κ j ≤ 1
  sep : ∀ i j, i ≠ j → ∀ p, holeDist (sheetTau T.tF i) (mixAngle T.θF T.θH i) p ≤ T.κ i → T.κ j < holeDist (sheetTau T.tF j) (mixAngle T.θF T.θH j) p
  far : ∀ j, filledDoublingA T.d + T.κ (.inl j) < (T.tF j).val

/-- The size of the derivative of a sheet height of norm less than `B`, relative to the lower bound `l` of the chart, at most `κ₀`. -/
def SlopeBound (T : ReferenceSheet) (B l κ₀ : ℝ) (p : Pl) : Prop :=
  4 * B / l ≤ κ₀ ∧ ∀ j, holeDist (sheetTau T.tF j) (mixAngle T.θF T.θH j) p ≤ T.κ j → 4 * B / holeDist (sheetTau T.tF j) (mixAngle T.θF T.θH j) p / l ≤ κ₀

/-- **The points of a sheet.** `σ` is the sign of the normal of the sheet. -/
theorem sheet_reads {M : Set ExteriorAmbient} {w : ExteriorAmbient → ℝ} {T : ReferenceSheet} {R : ℝ} {hR : 0 < R} {α : ℝ≥0} (hα : 0 < (α : ℝ)) {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (rad : SheetRadii T R) (u : (SheetHeightData.mk T R hR α δ).Space) {B : ℝ} (hB : ‖u‖ < B) {σ : ℝ} (hσ : |σ| = 1)
    {X : Pl → ExteriorAmbient} (ww : ∀ q ∈ closedOutside T R, w (X q) = σ * (SheetHeightData.mk T R hR α δ).toFun u q) {p : Pl} (hp : filledDoublingA T.d ≤ p.1) (out : ∀ j, sheetHole R T.tF j < holeDist (sheetTau T.tF j) (mixAngle T.θF T.θH j) p)
    {r : ℝ} (hr : 0 < r) (ch : EdgeChart M {q | filledDoublingA T.d ≤ q.1} (1, 0) r X p) (ext : ∀ Y ∈ M, 1 ≤ ‖Y‖) (cov : 𝓝[M] (X p) ≤ map X (𝓝[{q | filledDoublingA T.d ≤ q.1}] p)) {κ₀ : ℝ} (sl : SlopeBound T B r κ₀ p) :
    ReadsHeight M w {q | filledDoublingA T.d ≤ q.1} X κ₀ (1, 0) p := by
  let H := SheetHeightData.mk T R hR α δ
  have hu := H.isHeight u
  have hb := H.bound_of_lt hB
  have hAT := doublingA_le_T T.pole T.le_half
  have hA0 : 0 ≤ filledDoublingA T.d := filledDoublingA_nonneg T.le_half
  have ud : UniqueDiffWithinAt ℝ {q : Pl | filledDoublingA T.d ≤ q.1} p :=
    (uniqueDiffOn_convex (convex_halfSpace_ge (LinearMap.isLinear (LinearMap.fst ℝ ℝ ℝ)) _) ⟨(filledDoublingA T.d + 1, 0), mem_interior.mpr ⟨{q | filledDoublingA T.d < q.1}, fun q hq => le_of_lt (show filledDoublingA T.d < q.1 from hq), isOpen_lt continuous_const continuous_fst, by simp⟩⟩) p hp
  have ho : ∀ᶠ q in 𝓝 p, ∀ j, sheetHole R T.tF j < holeDist (sheetTau T.tF j) (mixAngle T.θF T.θH j) q := eventually_all.mpr fun j => (continuous_holeDist _ _).continuousAt.eventually (lt_mem_nhds (out j))
  have du := hasFDerivWithinAt_of_regular (a := filledDoublingA T.d) (u := H.toFun u) hp (ho.mono fun q hq ha => hu.regular q ⟨ha, hq⟩)
  have tj (j : Fin T.γ ⊕ Fin T.β) : filledDoublingA T.d ≤ sheetTau T.tF j := by
    cases j with
    | inl j => exact (T.tF j).2
    | inr j => exact le_rfl
  have gr := sheet_gradient hb hu.periodic tj (by change filledDoublingA T.d < filledDoublingT T.d + 12; linarith) (by linarith) hδ hδ1 H.hole_pos hp out du
  have B0 : 0 < B := (norm_nonneg u).trans_lt hB
  have C2 := sheet_edge_regular H hα u (by change filledDoublingA T.d < filledDoublingT T.d + 12; linarith) rad.one rad.above rad.sep rad.far hp out
  have ds := du.const_mul σ
  refine .of_covers ch hr ud cov (u := fun q => σ * H.toFun u q) ?_ (contDiffWithinAt_const.mul C2) (fun v => ?_) fun n => ?_
  · filter_upwards [nhdsWithin_le_nhds ho, self_mem_nhdsWithin] with q h1 h2 using ww q ⟨h2, fun j => (h1 j).le⟩
  · rw [ds.fderivWithin ud]
    have ab (v : Pl) : |(σ • realCoordinateDifferential (radialD (filledDoublingA T.d) (H.toFun u) p) (angularD (H.toFun u) p)) v| = |realCoordinateDifferential (radialD (filledDoublingA T.d) (H.toFun u) p) (angularD (H.toFun u) p) v| := by
      rw [ContinuousLinearMap.smul_apply, smul_eq_mul, abs_mul, hσ, one_mul]
    rcases gr with ⟨j, j1, j2⟩ | g
    · have h0 : 0 < holeDist (sheetTau T.tF j) (mixAngle T.θF T.θH j) p := (H.hole_pos j).trans (out j)
      exact (grad_of_lower ch hr ud (fun v => by rw [ab]; exact j2 v) (by positivity) v).trans (mul_le_mul_of_nonneg_right (sl.2 j j1) (norm_nonneg _))
    · exact (grad_of_lower ch hr ud (fun v => by rw [ab]; exact g v) (by positivity) v).trans (mul_le_mul_of_nonneg_right sl.1 (norm_nonneg _))
  · -- the Neumann condition
    rcases hp.lt_or_eq with q | q
    · refine absurd n (ch.no_contact ext ?_)
      have : ContinuousAt (fun t : ℝ => p.1 + t) 0 := by fun_prop
      filter_upwards [this.eventually_const_lt (u := filledDoublingA T.d) (by simpa using q)] with t ht
      change _ ≤ (p + t • ((1 : ℝ), (0 : ℝ))).1
      simpa using ht.le
    · have ep : p = (filledDoublingA T.d, p.2) := Prod.ext q.symm rfl
      have k := hu.neumann p.2 (by rw [show ((SheetHeightData.mk T R hR α δ).a, p.2) = p from ep.symm]; exact ⟨hp, out⟩)
      have k : radialD (filledDoublingA T.d) (H.toFun u) p = 0 := by rw [ep]; exact k
      rw [ds.fderivWithin ud, ContinuousLinearMap.smul_apply, realCoordinateDifferential_apply, k]
      simp

/-- The value of the height on a sheet. -/
theorem sheet_value {T : ReferenceSheet} {R : ℝ} {hR : 0 < R} {α : ℝ≥0} {δ : ℝ} (hδ : 0 ≤ δ) (u : (SheetHeightData.mk T R hR α δ).Space) {B : ℝ} (hB : ‖u‖ < B) {q : Pl} (hq : q ∈ closedOutside T R) : |(SheetHeightData.mk T R hR α δ).toFun u q| ≤ 2 * B := by
  let H := SheetHeightData.mk T R hR α δ
  have hA0 : 0 ≤ filledDoublingA T.d := filledDoublingA_nonneg T.le_half
  have B0 : 0 < B := (norm_nonneg u).trans_lt hB
  refine (SheetHeightBound.value_le (H.bound_of_lt hB) (H.isHeight u).periodic H.hole_pos hq).trans ?_
  have : Real.exp (-δ * q.1) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hA0.trans hq.1])
  exact mul_le_mul_of_nonneg_right (by linarith) B0.le


end Steklov.Realization.Nonlinear
