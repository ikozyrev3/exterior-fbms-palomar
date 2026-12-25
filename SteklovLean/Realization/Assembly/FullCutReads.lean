module

public import SteklovLean.Realization.Assembly.CutPointReads
public import SteklovLean.Realization.Assembly.GlobalRegular

@[expose] public section

/-! **The height of `X_M` at the full cuts**: `PiecesOn.full_reads`. -/
noncomputable section
open scoped NNReal ContDiff Topology
open Set Filter Metric Function
namespace Steklov.Realization.Nonlinear
open Analytic Holder Neck Interface Jets Analytic.Collar
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeTail SteklovLean.Realization.Finite.BridgeCurvature SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.BridgeScale
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
local instance localInstance_325fcf98_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ

variable {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {SF : EF → ℝ} {SH : EH → ℝ} {hF : ∀ e, neckDNThreshold ≤ SF e} {hH : ∀ e, neckDNThreshold ≤ SH e}
  {T : I → ReferenceSheet} {R : ℝ} {hR : 0 < R} {α : ℝ≥0} {δ : ℝ} {eF : EF × Bool ≃ Σ i, Fin (T i).γ} {eH : EH × Bool ≃ Σ i, Fin (T i).β}


omit [Fintype EF] [Fintype EH] [Fintype I] in
/-- The link at a full cut with the coordinates of `RegularCut`. -/
theorem PiecesOn.full_link {G : SurfaceCharts EF EH I T} {M : Set ExteriorAmbient} (h : PiecesOn G SF SH R eF eH M) (p : EF × Bool) (sm : R ≤ filledDoublingScale (T (eF p).1).d ((T (eF p).1).tF (eF p).2).val) {Zc : Pl → ExteriorAmbient} {g : Pl → Pl} {φ : ℝ}
    (reg : RegularCut (fun q => G.pF p.1 + G.qF p.1 (G.YF p.1 q)) (G.X (eF p).1) Zc g (fullCutPoint ((T (eF p).1).tF (eF p).2).val ((T (eF p).1).θF (eF p).2) (filledDoublingScale (T (eF p).1).d ((T (eF p).1).tF (eF p).2).val) R)
      (endSign p.2) (SF p.1) φ {q | filledDoublingA (T (eF p).1).d < q.1 ∧ (T (eF p).1).outside R q}) :
    CutLink M (fun q => G.pF p.1 + G.qF p.1 (G.YF p.1 q)) (G.X (eF p).1) Zc g (fullCutPoint ((T (eF p).1).tF (eF p).2).val ((T (eF p).1).θF (eF p).2) (filledDoublingScale (T (eF p).1).d ((T (eF p).1).tF (eF p).2).val) R) {q | |q.1| ≤ SF p.1} (closedOutside (T (eF p).1) R) univ (0, φ) := by
  have hR := h.radius
  have hl := sheetScale_pos (T (eF p).1) ((T (eF p).1).tF (eF p).2).val
  have cm : ContDiff ℝ 1 (fullCutPoint ((T (eF p).1).tF (eF p).2).val ((T (eF p).1).θF (eF p).2) (filledDoublingScale (T (eF p).1).d ((T (eF p).1).tF (eF p).2).val) R) := fullCutPoint_contDiff _ _ _ _
  have se : |endSign p.2| = 1 := by cases p.2 <;> simp [endSign]
  have memN {a : Pl} (ha : |a.1| ≤ SF p.1) : G.pF p.1 + G.qF p.1 (G.YF p.1 a) ∈ M := h.chart_into (.inl p.1) (q := a) ha
  refine reg.link se (h.posF p.1) cm.continuous (closedOutside_closed _ _) (fun q hq => ⟨le_of_lt hq.1, fun j => le_of_lt (hq.2.2 j)⟩) ?_ (cm.differentiable (by norm_num) _) (eventually_nhdsWithin_of_forall fun a ha => memN ha)
    (eventually_nhdsWithin_of_forall fun a ha => h.chart_into (.inr (.inr (eF p).1)) (q := a) ha) ?_
  · have ex : ∀ᶠ x in 𝓝 ((0, φ) : Pl), Real.exp x.1 < 37 / 20 := (by fun_prop : ContinuousAt (fun x : Pl => Real.exp x.1) (0, φ)).eventually (gt_mem_nhds (by simp; norm_num))
    filter_upwards [ex] with x hx x0 k
    have a := k.2 (.inl (eF p).2)
    have b := fullCutPoint_hole (t := ((T (eF p).1).tF (eF p).2).val) (θ := (T (eF p).1).θF (eF p).2) hl hR sm hx
    have a : R / filledDoublingScale (T (eF p).1).d ((T (eF p).1).tF (eF p).2).val ≤ holeDist ((T (eF p).1).tF (eF p).2).val ((T (eF p).1).θF (eF p).2) _ := a
    rw [b] at a
    have := mul_lt_mul_of_pos_left (show Real.exp x.1 < 1 by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr x0) (div_pos hR hl)
    linarith
  · rw [← reg.neck.self_of_nhds, reg.coord.cut.self_of_nhds rfl]
    refine h.charts _ (memN ?_)
    change |endSign p.2 * SF p.1| ≤ SF p.1
    rw [abs_mul, se, one_mul, abs_of_pos (h.posF p.1)]

/-- The two sides of `fullCutHeight`, with the signs. -/
theorem fullCutHeight_left (x : BrokenHeights hF hH T hR α δ) (p : EF × Bool) (g : Pl → Pl) {σ ε : ℝ} (o : σ * endSign p.2 = ε) {z : Pl} (hz : z.1 ≤ 0) : σ * fullCutHeight hF eF x p g z = ε * Jets.heightJet (neckDN_pos (hF p.1)).le (x.1.1 p.1) 0 (g z) := by
  unfold fullCutHeight
  rw [ite_eq_left hz, ← mul_assoc, o]

theorem fullCutHeight_right (x : BrokenHeights hF hH T hR α δ) (p : EF × Bool) (g : Pl → Pl) (σ : ℝ) {z : Pl} (hz : ¬ z.1 ≤ 0) : σ * fullCutHeight hF eF x p g z = σ * (SheetHeightData.mk (T (eF p).1) R hR α δ).toFun (x.2 (eF p).1) (fullCutPoint ((T (eF p).1).tF (eF p).2).val ((T (eF p).1).θF (eF p).2) (filledDoublingScale (T (eF p).1).d ((T (eF p).1).tF (eF p).2).val) R z) := by
  unfold fullCutHeight
  rw [ite_eq_right hz]

/-- **The points of the full cuts.** -/
theorem PiecesOn.full_reads {G : SurfaceCharts EF EH I T} {M : Set ExteriorAmbient} (h : PiecesOn G SF SH R eF eH M) {m : ℝ} (hm : 0 < m) (edge : G.AreEdgeCharts SF SH R m M) {x : BrokenHeights hF hH T hR α δ} {w : ExteriorAmbient → ℝ} {εF : EF → ℝ} {σ : I → ℝ}
    (p : EF × Bool) (oF : σ (eF p).1 * endSign p.2 = εF p.1) (hε : |εF p.1| = 1)
    (wF : ∀ q : Pl, |q.1| ≤ SF p.1 → w (G.pF p.1 + G.qF p.1 (G.YF p.1 q)) = εF p.1 * Jets.heightJet (neckDN_pos (hF p.1)).le (x.1.1 p.1) 0 q)
    (wX : ∀ q ∈ closedOutside (T (eF p).1) R, w (G.X (eF p).1 q) = σ (eF p).1 * (SheetHeightData.mk (T (eF p).1) R hR α δ).toFun (x.2 (eF p).1) q)
    (a0 : 0 < G.aF p.1) (far : filledDoublingA (T (eF p).1).d < ((T (eF p).1).tF (eF p).2).val) (small : 2 * R / filledDoublingScale (T (eF p).1).d ((T (eF p).1).tF (eF p).2).val ≤ ((T (eF p).1).tF (eF p).2).val - filledDoublingA (T (eF p).1).d)
    (sm : R ≤ filledDoublingScale (T (eF p).1).d ((T (eF p).1).tF (eF p).2).val) {Zc : Pl → ExteriorAmbient} {g : Pl → Pl} {φ : ℝ} (hφ : |φ| < 4)
    (reg : RegularCut (fun q => G.pF p.1 + G.qF p.1 (G.YF p.1 q)) (G.X (eF p).1) Zc g (fullCutPoint ((T (eF p).1).tF (eF p).2).val ((T (eF p).1).θF (eF p).2) (filledDoublingScale (T (eF p).1).d ((T (eF p).1).tF (eF p).2).val) R)
      (endSign p.2) (SF p.1) φ {q | filledDoublingA (T (eF p).1).d < q.1 ∧ (T (eF p).1).outside R q})
    (C2 : ContDiffAt ℝ 2 (fullCutHeight hF eF x p g) (0, φ)) :
    Zc (0, φ) = G.pF p.1 + G.qF p.1 (G.YF p.1 (endSign p.2 * SF p.1, φ)) ∧ ReadsHeight M w univ Zc (2 * ‖x.1.1 p.1‖ / (m * (G.aF p.1 * Real.cosh (SF p.1)))) (0, 1) (0, φ) := by
  have L := h.full_link p sm reg
  have se : |endSign p.2| = 1 := by cases p.2 <;> simp [endSign]
  have g0 : g (0, φ) = (endSign p.2 * SF p.1, φ) := reg.coord.cut.self_of_nhds rfl
  have ab : |endSign p.2 * SF p.1| = SF p.1 := by rw [abs_mul, se, one_mul, abs_of_pos (h.posF p.1)]
  have box : ((endSign p.2 * SF p.1, φ) : Pl) ∈ fullBox (SF p.1) := ⟨ab.le, hφ.le⟩
  have near : ∀ᶠ y : Pl in 𝓝 (endSign p.2 * SF p.1, φ), |y.2| < 4 := (by fun_prop : ContinuousAt (fun y : Pl => |y.2|) (endSign p.2 * SF p.1, φ)).eventually (gt_mem_nhds hφ)
  have chN : EdgeChart M {q : Pl | |q.1| ≤ SF p.1} (0, 1) (m * (G.aF p.1 * Real.cosh (SF p.1))) (fun q => G.pF p.1 + G.qF p.1 (G.YF p.1 q)) (g (0, φ)) := by
    rw [g0]
    have k := edge.neckF p.1 _ box
    rw [show Real.cosh ((endSign p.2 * SF p.1, φ) : Pl).1 = Real.cosh (SF p.1) by change Real.cosh (endSign p.2 * SF p.1) = _; rw [← Real.cosh_abs, ab]] at k
    exact edgeChart_domain k ab.le (nhdsWithin_eq_iff_eventuallyEq.mpr (near.mono fun y hy => propext ⟨fun a => ⟨a, hy.le⟩, fun a => a.1⟩))
  have mD : fullCutPoint ((T (eF p).1).tF (eF p).2).val ((T (eF p).1).θF (eF p).2) (filledDoublingScale (T (eF p).1).d ((T (eF p).1).tF (eF p).2).val) R (0, φ) ∈ closedOutside (T (eF p).1) R := (L.right.self_of_nhdsWithin L.mem).mpr (le_refl (0 : ℝ))
  have chX := edge.sheet (eF p).1 _ mD.1 mD.2
  have hl := sheetScale_pos (T (eF p).1) ((T (eF p).1).tF (eF p).2).val
  have mS : ContDiff ℝ 2 (fullCutPoint ((T (eF p).1).tF (eF p).2).val ((T (eF p).1).θF (eF p).2) (filledDoublingScale (T (eF p).1).d ((T (eF p).1).tF (eF p).2).val) R) := fullCutPoint_contDiff _ _ _ _
  have low : filledDoublingA (T (eF p).1).d < (fullCutPoint ((T (eF p).1).tF (eF p).2).val ((T (eF p).1).θF (eF p).2) (filledDoublingScale (T (eF p).1).d ((T (eF p).1).tF (eF p).2).val) R (0, φ)).1 := by
    have e : (fullCutPoint ((T (eF p).1).tF (eF p).2).val ((T (eF p).1).θF (eF p).2) (filledDoublingScale (T (eF p).1).d ((T (eF p).1).tF (eF p).2).val) R (0, φ)).1 = _ := cutCircle_first h.radius (eF p).1 (.inl (eF p).2) φ
    rw [e]
    change _ < ((T (eF p).1).tF (eF p).2).val + R / filledDoublingScale (T (eF p).1).d ((T (eF p).1).tF (eF p).2).val * Real.cos φ
    have q0 := div_pos h.radius hl
    rw [mul_div_assoc] at small
    nlinarith [Real.neg_one_le_cos φ]
  have mEX : ∀ᶠ y in 𝓝[univ] ((0, φ) : Pl), fullCutPoint ((T (eF p).1).tF (eF p).2).val ((T (eF p).1).θF (eF p).2) (filledDoublingScale (T (eF p).1).d ((T (eF p).1).tF (eF p).2).val) R y ∈ {q : Pl | filledDoublingA (T (eF p).1).d ≤ q.1} :=
    nhdsWithin_le_nhds (((continuous_fst.comp mS.continuous).continuousAt.eventually (lt_mem_nhds low)).mono fun y hy => le_of_lt hy)
  refine ⟨by rw [← reg.neck.self_of_nhds, g0], ?_⟩
  refine cut_reads_sheet (u := fun z => σ (eF p).1 * fullCutHeight hF eF x p g z) L convex_univ ⟨(-1, 0), ?_⟩ ⟨(1, 0), ?_⟩ (mul_pos hm (sheetScale_pos _ _)) (fun q hq => hq.1) chX mS.contDiffAt (fullCutPoint_jacobian_pos hl.ne' h.radius _ _ _).ne' mEX (neckDN_pos (hF p.1)) (x.1.1 p.1) hε (fun q hq => hq)
    (mul_pos hm (mul_pos a0 (Real.cosh_pos _))) chN (reg.coord.smooth.differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt (reg.coord.along.self_of_nhds rfl) (fun n => ?_) (contDiffWithinAt_const.mul C2.contDiffWithinAt) ?_ fun z hz => ?_
  · rw [univ_inter]; exact mem_interior.mpr ⟨{y | y.1 < 0}, fun y hy => le_of_lt (show y.1 < 0 from hy), isOpen_lt continuous_fst continuous_const, by simp⟩
  · rw [univ_inter]; exact mem_interior.mpr ⟨{y | 0 < y.1}, fun y hy => le_of_lt (show 0 < y.1 from hy), isOpen_lt continuous_const continuous_fst, by simp⟩
  · refine absurd n (chN.no_contact h.exterior (Eventually.of_forall fun t => ?_))
    rw [g0]
    change |endSign p.2 * SF p.1 + t * 0| ≤ SF p.1
    rw [mul_zero, add_zero, ab]
  · filter_upwards [L.neck, L.sheet, L.left, L.right] with y h1 h2 h3 h4
    by_cases y0 : y.1 ≤ 0
    · rw [← h1]; exact (wF _ (h3.mpr y0)).trans (fullCutHeight_left x p g oF y0).symm
    · rw [← h2]; exact (wX _ (h4.mpr (not_le.mp y0).le)).trans (fullCutHeight_right x p g _ y0).symm
  · exact fullCutHeight_left x p g oF hz


end Steklov.Realization.Nonlinear
