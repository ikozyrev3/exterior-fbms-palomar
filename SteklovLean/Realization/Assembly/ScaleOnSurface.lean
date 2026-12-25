module

public import SteklovLean.Realization.Assembly.ScaleNearCentre
public import SteklovLean.Realization.Assembly.ScaleOnPieces

@[expose] public section

/-! **Upper bounds of the scale on all pieces of a surface**, from the bounds on the necks, the Lipschitz bound on the sheets and the bound on the sheets away from the centres. The bound on a neck passes to the cut circle, and from there along the rays to the points near the centre. -/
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
local instance localInstance_c3a1778d_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ

variable {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {SF : EF → ℝ} {SH : EH → ℝ} {hF : ∀ e, neckDNThreshold ≤ SF e} {hH : ∀ e, neckDNThreshold ≤ SH e}
  {T : I → ReferenceSheet} {R : ℝ} {hR : 0 < R} {α : ℝ≥0} {δ : ℝ} {eF : EF × Bool ≃ Σ i, Fin (T i).γ} {eH : EH × Bool ≃ Σ i, Fin (T i).β}


omit [Fintype EF] [Fintype EH] [Fintype I] in
/-- The points of the cut circle are the points of the edge of the neck. -/
theorem PiecesOn.cut_point {G : SurfaceCharts EF EH I T} {M : Set ExteriorAmbient} (h : PiecesOn G SF SH R eF eH M) :
    (∀ (p : EF × Bool) (φ : ℝ), G.X (eF p).1 (cutCircle (T (eF p).1) R (.inl (eF p).2) φ) = G.pF p.1 + G.qF p.1 (G.YF p.1 (endSign p.2 * SF p.1, φ))) ∧
    ∀ (p : EH × Bool) (φ : ℝ), |φ| ≤ Real.pi / 2 → G.X (eH p).1 (cutCircle (T (eH p).1) R (.inr (eH p).2) φ) = 0 + G.qH p.1 (G.YH p.1 (endSign p.2 * SH p.1, φ)) := by
  constructor
  · intro p φ
    obtain ⟨Zc, g, L, k⟩ := h.linkF p φ
    have a := L.sheet.self_of_nhdsWithin (mem_univ _)
    have b := L.neck.self_of_nhdsWithin (mem_univ _)
    have c := k.self_of_nhdsWithin (mem_univ _) rfl
    rw [cutCircle_full, a, ← b, c]
  · intro p φ hφ
    obtain ⟨Zc, g, L, k⟩ := h.linkH p φ hφ
    have a := L.sheet.self_of_nhdsWithin hφ
    have b := L.neck.self_of_nhdsWithin hφ
    have c := k.self_of_nhdsWithin hφ rfl
    rw [cutCircle_half, a, ← b, c]

/-- The bounds of the scale `s` from which `ScaleUpper` follows. -/
structure ScaleInput (G : SurfaceCharts EF EH I T) (SF : EF → ℝ) (SH : EH → ℝ) (R C K Λ : ℝ) (M : Set ExteriorAmbient) (s : ExteriorAmbient → ℝ) : Prop where
  pos : ∀ Y ∈ M, 0 < s Y
  cont : ContinuousOn s M
  cutF : ∀ e, G.aF e * Real.cosh (SF e) ≤ C * R
  cutH : ∀ e, G.aH e * Real.cosh (SH e) ≤ C * R
  neckF : ∀ e, ∀ q : Pl, |q.1| ≤ SF e → s (G.pF e + G.qF e (G.YF e q)) ≤ K * (G.aF e * Real.cosh q.1)
  neckH : ∀ e, ∀ q ∈ halfBox (SH e), s (0 + G.qH e (G.YH e q)) ≤ K * (G.aH e * Real.cosh q.1)
  lip : ∀ i, SheetLipschitz (T i) R Λ fun q => s (G.X i q)
  away : ∀ i, ∀ q ∈ closedOutside (T i) R, (∀ j, (T i).κ j < holeDist (sheetTau (T i).tF j) (mixAngle (T i).θF (T i).θH j) q) → s (G.X i q) ≤ K * filledDoublingScale (T i).d q.1

omit [Fintype EF] [Fintype EH] [Fintype I] in
/-- **The scale is bounded by the conformal factors of all pieces.** -/
theorem ScaleInput.upper {G : SurfaceCharts EF EH I T} {M : Set ExteriorAmbient} {C K Λ : ℝ} {s : ExteriorAmbient → ℝ} (b : ScaleInput G SF SH R C K Λ M s) (h : PiecesOn G SF SH R eF eH M) (rad : ∀ i, SheetRadii (T i) R) (hC : 1 ≤ C) (hK : 0 ≤ K) (hΛ : 0 ≤ Λ) :
    ScaleUpper G SF SH R (Real.exp 1 * (K * C + Λ)) s := by
  have hR := h.radius
  have memF (e) (q : Pl) (hq : |q.1| ≤ SF e) : G.pF e + G.qF e (G.YF e q) ∈ M := h.chart_into (.inl e) (q := q) hq
  have memX (i) (q : Pl) (hq : q ∈ closedOutside (T i) R) : G.X i q ∈ M := h.chart_into (.inr (.inr i)) (q := q) hq
  have memH (e) (q : Pl) (hq : q ∈ halfBox (SH e)) : 0 + G.qH e (G.YH e q) ∈ M := by
    have w0 : wrap q.2 = q.2 := wrap_of_abs_lt (lt_of_le_of_lt hq.2 (by linarith [Real.pi_pos]))
    have k := h.chart_into (.inr (.inl e)) (q := q) (show |q.1| ≤ SH e ∧ |wrap q.2| ≤ Real.pi / 2 by rw [w0]; exact hq)
    change 0 + G.qH e (G.YH e (q.1, wrap q.2)) ∈ M at k
    rwa [w0] at k
  have e1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have KC : 0 ≤ K * C := mul_nonneg hK (by linarith)
  have K1 : K ≤ Real.exp 1 * (K * C + Λ) := by
    have a : K ≤ K * C := le_mul_of_one_le_right hK hC
    have c : K * C + Λ ≤ Real.exp 1 * (K * C + Λ) := le_mul_of_one_le_left (by linarith) e1
    linarith
  have se (b : Bool) : |endSign b| = 1 := by cases b <;> simp [endSign]
  have centre : ∀ i, ∀ q ∈ closedOutside (T i) R, ∀ j, holeDist (sheetTau (T i).tF j) (mixAngle (T i).θF (T i).θH j) q ≤ (T i).κ j → s (G.X i q) ≤ Real.exp 1 * (K * C + Λ) * (holeDist (sheetTau (T i).tF j) (mixAngle (T i).θF (T i).θH j) q * filledDoublingScale (T i).d q.1) := by
    intro i q hq j hj
    have cX : ContinuousOn (fun q => s (G.X i q)) (closedOutside (T i) R) := by
      refine b.cont.comp (fun q hq => ?_) (memX i)
      obtain ⟨r, -, ch⟩ := h.edgeX i q hq
      exact ch.continuousWithinAt_edge.mono fun q hq => hq.1
    refine (b.lip i).centre hR hΛ KC (rad i) cX (fun q n => ?_) j (fun p hp hh => ?_) hq hj
    · have := h.chartX_period i q n
      change s (G.X i (q.1 + 0, q.2 + n * (2 * Real.pi))) = _
      rw [add_zero, this]
    · obtain ⟨φ, -, f2, f3⟩ := exists_cutCircle hR hh
      have eX : G.X i (cutCircle (T i) R j φ) = G.X i p := by
        obtain ⟨g1, n, g2⟩ := f2
        have k := h.chartX_period i (cutCircle (T i) R j φ) n
        rw [← g2, g1] at k; exact k.symm
      change s (G.X i p) ≤ _
      rw [← eX]
      rcases j with j | j
      · obtain ⟨p', hp'⟩ := eF.surjective ⟨i, j⟩
        have k := h.cut_point.1 p' φ
        rw [hp'] at k
        have ab : |endSign p'.2 * SF p'.1| = SF p'.1 := by rw [abs_mul, se, one_mul, abs_of_pos (h.posF p'.1)]
        have n := b.neckF p'.1 (endSign p'.2 * SF p'.1, φ) ab.le
        rw [show Real.cosh ((endSign p'.2 * SF p'.1, φ) : Pl).1 = Real.cosh (SF p'.1) by change Real.cosh (endSign p'.2 * SF p'.1) = _; rw [← Real.cosh_abs, ab]] at n
        have k : G.X i (cutCircle (T i) R (.inl j) φ) = _ := k
        rw [k, mul_assoc]
        exact n.trans (mul_le_mul_of_nonneg_left (b.cutF _) hK)
      · obtain ⟨p', hp'⟩ := eH.surjective ⟨i, j⟩
        have ph : |φ| ≤ Real.pi / 2 := f3 hp.1
        have k := h.cut_point.2 p' φ ph
        rw [hp'] at k
        have ab : |endSign p'.2 * SH p'.1| = SH p'.1 := by rw [abs_mul, se, one_mul, abs_of_pos (h.posH p'.1)]
        have n := b.neckH p'.1 (endSign p'.2 * SH p'.1, φ) ⟨ab.le, ph⟩
        rw [show Real.cosh ((endSign p'.2 * SH p'.1, φ) : Pl).1 = Real.cosh (SH p'.1) by change Real.cosh (endSign p'.2 * SH p'.1) = _; rw [← Real.cosh_abs, ab]] at n
        have k : G.X i (cutCircle (T i) R (.inr j) φ) = _ := k
        rw [k, mul_assoc]
        exact n.trans (mul_le_mul_of_nonneg_left (b.cutH _) hK)
  refine ⟨fun e q hq => b.pos _ (memF e q hq), fun e q hq => b.pos _ (memH e q hq), fun i q hq => b.pos _ (memX i q hq), fun e q hq => ?_, fun e q hq => ?_, fun i q hq => ?_, centre⟩
  · have p := b.pos _ (memF e q hq)
    have n := b.neckF e q hq
    have n0 : 0 ≤ G.aF e * Real.cosh q.1 := by
      by_contra k
      nlinarith [not_le.mp k]
    exact n.trans (mul_le_mul_of_nonneg_right K1 n0)
  · have p := b.pos _ (memH e q hq)
    have n := b.neckH e q hq
    have n0 : 0 ≤ G.aH e * Real.cosh q.1 := by
      by_contra k
      nlinarith [not_le.mp k]
    exact n.trans (mul_le_mul_of_nonneg_right K1 n0)
  · have l0 := (sheetScale_pos (T i) q.1).le
    by_cases near : ∃ j, holeDist (sheetTau (T i).tF j) (mixAngle (T i).θF (T i).θH j) q ≤ (T i).κ j
    · obtain ⟨j, hj⟩ := near
      refine (centre i q hq j hj).trans (mul_le_mul_of_nonneg_left ?_ (hK.trans K1))
      exact mul_le_of_le_one_left l0 (hj.trans ((rad i).one j))
    · push Not at near
      exact (b.away i q hq near).trans (mul_le_mul_of_nonneg_right K1 l0)


end Steklov.Realization.Nonlinear
