module

public import SteklovLean.Realization.Assembly.CutPointReads
public import SteklovLean.Realization.Assembly.HalfCutLink
public import SteklovLean.Realization.Assembly.PiecesOn

@[expose] public section

/-! **The height of `X_M` at the half cuts**, up to the end points on the sphere: `PiecesOn.half_reads`. -/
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
local instance localInstance_d803db90_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ

variable {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {SF : EF → ℝ} {SH : EH → ℝ} {hF : ∀ e, neckDNThreshold ≤ SF e} {hH : ∀ e, neckDNThreshold ≤ SH e}
  {T : I → ReferenceSheet} {R : ℝ} {hR : 0 < R} {α : ℝ≥0} {δ : ℝ} {eF : EF × Bool ≃ Σ i, Fin (T i).γ} {eH : EH × Bool ≃ Σ i, Fin (T i).β}


/-- The two sides of `cutHeight`, with the signs. -/
theorem cutHeight_left (x : BrokenHeights hF hH T hR α δ) (p : EH × Bool) (g : Pl → Pl) {σ ε : ℝ} (o : σ * endSign p.2 = ε) {z : Pl} (hz : z.1 ≤ 0) : σ * cutHeight hH eH x p g z = ε * Jets.heightJet (neckDN_pos (hH p.1)).le (x.1.2.2.1 p.1).val 0 (g z) := by
  unfold cutHeight
  rw [ite_eq_left hz]
  exact (mul_assoc _ _ _).symm.trans (congrArg (· * _) o)

omit [Fintype EF] [Fintype EH] [Fintype I] in
theorem cutHeight_right (x : BrokenHeights hF hH T hR α δ) (p : EH × Bool) (g : Pl → Pl) (σ : ℝ) {z : Pl} (hz : ¬ z.1 ≤ 0) : σ * cutHeight hH eH x p g z = σ * (SheetHeightData.mk (T (eH p).1) R hR α δ).toFun (x.2 (eH p).1) (cutPoint (filledDoublingC (T (eH p).1).d) ((T (eH p).1).θH (eH p).2) R z) := by
  unfold cutHeight
  rw [ite_eq_right hz]
  rfl

/-- **The points of the half cuts.** -/
theorem PiecesOn.half_reads {G : SurfaceCharts EF EH I T} {M : Set ExteriorAmbient} (h : PiecesOn G SF SH R eF eH M) {m : ℝ} (hm : 0 < m) (edge : G.AreEdgeCharts SF SH R m M) {x : BrokenHeights hF hH T hR α δ} {w : ExteriorAmbient → ℝ} {εH : EH → ℝ} {σ : I → ℝ}
    (p : EH × Bool) (oH : σ (eH p).1 * endSign p.2 = εH p.1) (hε : |εH p.1| = 1)
    (wH : ∀ q ∈ halfBox (SH p.1), w (0 + G.qH p.1 (G.YH p.1 q)) = εH p.1 * Jets.heightJet (neckDN_pos (hH p.1)).le (x.1.2.2.1 p.1).val 0 q)
    (wX : ∀ q ∈ closedOutside (T (eH p).1) R, w (G.X (eH p).1 q) = σ (eH p).1 * (SheetHeightData.mk (T (eH p).1) R hR α δ).toFun (x.2 (eH p).1) q)
    (a0 : 0 < G.aH p.1) (c0 : 0 < filledDoublingC (T (eH p).1).d) {Zc : Pl → ExteriorAmbient} {g : Pl → Pl} {φ : ℝ} (hφ : |φ| ≤ Real.pi / 2)
    (L : CutLink M (fun q => 0 + G.qH p.1 (G.YH p.1 q)) (G.X (eH p).1) Zc g (cutPoint (filledDoublingC (T (eH p).1).d) ((T (eH p).1).θH (eH p).2) R) (halfBox (SH p.1)) (closedOutside (T (eH p).1) R) {x | |x.2| ≤ Real.pi / 2} (0, φ))
    (cut : ∀ ψ, |ψ| ≤ Real.pi / 2 → g (0, ψ) = (endSign p.2 * SH p.1, ψ)) (sg : ContDiffWithinAt ℝ 2 g {x | |x.2| ≤ Real.pi / 2} (0, φ))
    (C2 : ContDiffWithinAt ℝ 2 (cutHeight hH eH x p g) {z | |z.2| ≤ Real.pi / 2} (0, φ)) :
    Zc (0, φ) = 0 + G.qH p.1 (G.YH p.1 (endSign p.2 * SH p.1, φ)) ∧ ReadsHeight M w {x | |x.2| ≤ Real.pi / 2} Zc (2 * ‖(x.1.2.2.1 p.1).val‖ / (m * (G.aH p.1 * Real.cosh (SH p.1)))) (0, 1) (0, φ) := by
  have hp := Real.pi_pos
  have se : |endSign p.2| = 1 := by cases p.2 <;> simp [endSign]
  have ab : |endSign p.2 * SH p.1| = SH p.1 := by rw [abs_mul, se, one_mul, abs_of_pos (h.posH p.1)]
  have g0 := cut φ hφ
  have chN : EdgeChart M (halfBox (SH p.1)) (0, 1) (m * (G.aH p.1 * Real.cosh (SH p.1))) (fun q => 0 + G.qH p.1 (G.YH p.1 q)) (g (0, φ)) := by
    rw [g0]
    have k := edge.neckH p.1 (endSign p.2 * SH p.1, φ) ⟨ab.le, hφ⟩
    rw [show Real.cosh ((endSign p.2 * SH p.1, φ) : Pl).1 = Real.cosh (SH p.1) by change Real.cosh (endSign p.2 * SH p.1) = _; rw [← Real.cosh_abs, ab]] at k
    simpa only [zero_add] using k
  have mD := (L.right.self_of_nhdsWithin L.mem).mpr (le_refl (0 : ℝ))
  have chX := edge.sheet (eH p).1 _ mD.1 mD.2
  have mS : ContDiff ℝ 2 (cutPoint (filledDoublingC (T (eH p).1).d) ((T (eH p).1).θH (eH p).2) R) := cutPoint_contDiff _ _ _
  have mEX : ∀ᶠ y in 𝓝[{x : Pl | |x.2| ≤ Real.pi / 2}] ((0, φ) : Pl), cutPoint (filledDoublingC (T (eH p).1).d) ((T (eH p).1).θH (eH p).2) R y ∈ {q : Pl | filledDoublingA (T (eH p).1).d ≤ q.1} := by
    filter_upwards [self_mem_nhdsWithin] with y (hy : |y.2| ≤ Real.pi / 2)
    exact (cutPoint_side c0 h.radius (by linarith)).mpr hy
  have cK : Convex ℝ {x : Pl | |x.2| ≤ Real.pi / 2} := by
    have e : {x : Pl | |x.2| ≤ Real.pi / 2} = univ ×ˢ Icc (-(Real.pi / 2)) (Real.pi / 2) := by ext y; simp [abs_le]
    rw [e]; exact convex_univ.prod (convex_Icc _ _)
  have op : IsOpen {y : Pl | |y.2| < Real.pi / 2} := isOpen_lt (by fun_prop) continuous_const
  have dg := (sg.differentiableWithinAt (by norm_num)).hasFDerivWithinAt
  refine ⟨by have k := L.neck.self_of_nhdsWithin L.mem; rw [g0] at k; exact k.symm, ?_⟩
  refine cut_reads_sheet (u := fun z => σ (eH p).1 * cutHeight hH eH x p g z) L cK ⟨(-1, 0), ?_⟩ ⟨(1, 0), ?_⟩ (mul_pos hm (sheetScale_pos _ _)) (fun q hq => hq.1) chX mS.contDiffAt (cutPoint_jacobian c0.ne' h.radius _ _) mEX (neckDN_pos (hH p.1)) (x.1.2.2.1 p.1).val hε (fun q hq => hq.1)
    (mul_pos hm (mul_pos a0 (Real.cosh_pos _))) chN dg (along_of_cut hφ dg cut) (fun n => ?_) (contDiffWithinAt_const.mul C2) ?_ fun z hz => cutHeight_left x p g oH hz
  · exact mem_interior.mpr ⟨{y | |y.2| < Real.pi / 2} ∩ {y | y.1 < 0}, fun y hy => ⟨le_of_lt (show |y.2| < Real.pi / 2 from hy.1), le_of_lt (show y.1 < 0 from hy.2)⟩, op.inter (isOpen_lt continuous_fst continuous_const), by simp [hp]⟩
  · exact mem_interior.mpr ⟨{y | |y.2| < Real.pi / 2} ∩ {y | 0 < y.1}, fun y hy => ⟨le_of_lt (show |y.2| < Real.pi / 2 from hy.1), le_of_lt (show 0 < y.1 from hy.2)⟩, op.inter (isOpen_lt continuous_const continuous_fst), by simp [hp]⟩
  · rcases hφ.lt_or_eq with q | q
    · refine absurd n (chN.no_contact h.exterior ?_)
      have c : ContinuousAt (fun t : ℝ => |φ + t|) 0 := by fun_prop
      filter_upwards [c.eventually (gt_mem_nhds (show |φ + 0| < Real.pi / 2 by rwa [add_zero]))] with t ht
      rw [g0]
      refine ⟨?_, ?_⟩
      · change |endSign p.2 * SH p.1 + t * 0| ≤ SH p.1
        rw [mul_zero, add_zero, ab]
      · change |φ + t * 1| ≤ Real.pi / 2
        rw [mul_one]; exact le_of_lt ht
    · rw [g0]; exact heightJet_angular_edge _ (x.1.2.2.1 p.1) q
  · filter_upwards [L.neck, L.sheet, L.left, L.right] with y h1 h2 h3 h4
    by_cases y0 : y.1 ≤ 0
    · rw [← h1]; exact (wH _ (h3.mpr y0)).trans (cutHeight_left x p g oH y0).symm
    · rw [← h2]; exact (wX _ (h4.mpr (not_le.mp y0).le)).trans (cutHeight_right x p g _ y0).symm


end Steklov.Realization.Nonlinear
