module

public import SteklovLean.Realization.Assembly.CutCircles
public import SteklovLean.Realization.Assembly.FullCutLink
public import SteklovLean.Realization.Assembly.ShiftedChart
public import SteklovLean.Realization.Nonlinear.FullNeckCharts

@[expose] public section

/-! **The necks and the sheets of `SurfaceCharts` as glued pieces.** `pieceDomain`, `pieceChart`: the closed full necks, the closed half necks and the sheets outside the open holes; `pieceEnd`, `pieceSheet`, `pieceCut`: the ends of the necks and the points of the cuts to which they are glued.
`PiecesOn G … M`: the data which are known for the families (periodic charts, charts with edge, the links at the cuts, the behaviour at infinity). `PiecesOn.gluing` (`PiecesGlued.lean`): then the hypotheses of `PieceGluing` hold. -/
noncomputable section
open Set Metric Filter Function
open scoped ContDiff Topology
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Collar Analytic.Jets Analytic.Neck Analytic.Interface SteklovLean.Realization.Finite SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Flux
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
local notation "Pl" => ℝ × ℝ

local instance localInstance_98b24ad4_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩


variable {EF EH I : Type} {T : I → ReferenceSheet}

/-- The side of a neck on which a point with `|σ| = S` lies. -/
def endSide (q : Pl) : Bool := decide (0 < q.1)

theorem endSide_spec {S : ℝ} (hS : 0 < S) {q : Pl} (h : |q.1| = S) : endSign (endSide q) * S = q.1 := by
  unfold endSide endSign
  rcases (abs_eq hS.le).mp h with e | e
  · simp [e, hS]
  · have : ¬(0 < q.1) := by rw [e]; linarith
    simp [this]; linarith

theorem endSide_eq {S : ℝ} (hS : 0 < S) {b : Bool} {q : Pl} (h : q.1 = endSign b * S) : endSide q = b := by
  unfold endSide
  cases b <;> simp [endSign] at h <;> simp [h, hS, hS.le]

/-- The domains of the pieces. -/
def pieceDomain (T : I → ReferenceSheet) (SF : EF → ℝ) (SH : EH → ℝ) (R : ℝ) : EF ⊕ EH ⊕ I → Set Pl
  | .inl e => {q | |q.1| ≤ SF e}
  | .inr (.inl e) => {q | |q.1| ≤ SH e ∧ |wrap q.2| ≤ Real.pi / 2}
  | .inr (.inr i) => closedOutside (T i) R

/-- The charts of the pieces. -/
def pieceChart (G : SurfaceCharts EF EH I T) : EF ⊕ EH ⊕ I → Pl → ExteriorAmbient
  | .inl e => fun q => G.pF e + G.qF e (G.YF e q)
  | .inr (.inl e) => fun q => 0 + G.qH e (G.YH e (q.1, wrap q.2))
  | .inr (.inr i) => G.X i

/-- The ends of the necks. -/
def pieceEnd (I : Type) (SF : EF → ℝ) (SH : EH → ℝ) : EF ⊕ EH ⊕ I → Set Pl
  | .inl e => {q | |q.1| = SF e}
  | .inr (.inl e) => {q | |q.1| = SH e ∧ |wrap q.2| ≤ Real.pi / 2}
  | .inr (.inr _) => ∅

/-- The sheet to which the end is glued. -/
def pieceSheet (eF : EF × Bool ≃ Σ i, Fin (T i).γ) (eH : EH × Bool ≃ Σ i, Fin (T i).β) : EF ⊕ EH ⊕ I → Pl → EF ⊕ EH ⊕ I
  | .inl e => fun q => .inr (.inr (eF (e, endSide q)).1)
  | .inr (.inl e) => fun q => .inr (.inr (eH (e, endSide q)).1)
  | .inr (.inr i) => fun _ => .inr (.inr i)

/-- The point of the cut to which the end point is glued. -/
def pieceCut (R : ℝ) (eF : EF × Bool ≃ Σ i, Fin (T i).γ) (eH : EH × Bool ≃ Σ i, Fin (T i).β) : EF ⊕ EH ⊕ I → Pl → Pl
  | .inl e => fun q => cutCircle (T (eF (e, endSide q)).1) R (.inl (eF (e, endSide q)).2) q.2
  | .inr (.inl e) => fun q => cutCircle (T (eH (e, endSide q)).1) R (.inr (eH (e, endSide q)).2) (wrap q.2)
  | .inr (.inr _) => id

/-- The known data of the charts on the surface `M`. -/
structure PiecesOn (G : SurfaceCharts EF EH I T) (SF : EF → ℝ) (SH : EH → ℝ) (R : ℝ) (eF : EF × Bool ≃ Σ i, Fin (T i).γ) (eH : EH × Bool ≃ Σ i, Fin (T i).β) (M : Set ExteriorAmbient) : Prop where
  posF : ∀ e, 0 < SF e
  posH : ∀ e, 0 < SH e
  radius : 0 < R
  small : ∀ i, ∀ j : Fin (T i).γ ⊕ Fin (T i).β, R < 3 * filledDoublingScale (T i).d (sheetTau (T i).tF j)
  apart : ∀ i, CentresApart R (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) fun j => filledDoublingScale (T i).d (sheetTau (T i).tF j)
  periodF : ∀ e x, G.YF e (x + (0, 2 * Real.pi)) = G.YF e x
  periodX : ∀ i a b, G.X i (a, b + 2 * Real.pi) = G.X i (a, b)
  exterior : ∀ Y ∈ M, 1 ≤ ‖Y‖
  charts : ∀ Y ∈ M, ∃ Φ D y, surfaceChart M Φ D y ∧ Φ y = Y
  edgeF : ∀ e, ∀ x ∈ fullBox (SF e), ∃ r, 0 < r ∧ EdgeChart M (fullBox (SF e)) (0, 1) r (fun y => G.pF e + G.qF e (G.YF e y)) x
  edgeH : ∀ e, ∀ x ∈ halfBox (SH e), ∃ r, 0 < r ∧ EdgeChart M (halfBox (SH e)) (0, 1) r (fun y => 0 + G.qH e (G.YH e y)) x
  edgeX : ∀ i, ∀ x ∈ closedOutside (T i) R, ∃ r, 0 < r ∧ EdgeChart M {q | filledDoublingA (T i).d ≤ q.1} (1, 0) r (G.X i) x
  rimH : ∀ e, ∀ x ∈ halfBox (SH e), |x.2| = Real.pi / 2 → ‖0 + G.qH e (G.YH e x)‖ = 1
  rimX : ∀ i, ∀ x ∈ closedOutside (T i) R, x.1 = filledDoublingA (T i).d → ‖G.X i x‖ = 1
  linkF : ∀ (p : EF × Bool) (φ : ℝ), ∃ Zc g, CutLink M (fun y => G.pF p.1 + G.qF p.1 (G.YF p.1 y)) (G.X (eF p).1) Zc g
    (fullCutPoint ((T (eF p).1).tF (eF p).2).val ((T (eF p).1).θF (eF p).2) (filledDoublingScale (T (eF p).1).d ((T (eF p).1).tF (eF p).2).val) R) {q | |q.1| ≤ SF p.1} (closedOutside (T (eF p).1) R) univ (0, φ) ∧
    ∀ᶠ x in 𝓝[univ] ((0, φ) : Pl), x.1 = 0 → g x = (endSign p.2 * SF p.1, x.2)
  linkH : ∀ (p : EH × Bool) (φ : ℝ), |φ| ≤ Real.pi / 2 → ∃ Zc g, CutLink M (fun y => 0 + G.qH p.1 (G.YH p.1 y)) (G.X (eH p).1) Zc g
    (cutPoint (filledDoublingC (T (eH p).1).d) ((T (eH p).1).θH (eH p).2) R) (halfBox (SH p.1)) (closedOutside (T (eH p).1) R) {x | |x.2| ≤ Real.pi / 2} (0, φ) ∧
    ∀ᶠ x in 𝓝[{x | |x.2| ≤ Real.pi / 2}] ((0, φ) : Pl), x.1 = 0 → g x = (endSign p.2 * SH p.1, x.2)
  far : ∀ Y ∈ M, ∃ U ∈ 𝓝 Y, ∃ B : ℝ, ∀ i, ∀ q ∈ closedOutside (T i) R, G.X i q ∈ U → q.1 ≤ B
  one : ∃ i, ∃ q₀ ∈ closedOutside (T i) R, ∀ k, ∀ q ∈ pieceDomain T SF SH R k, pieceChart G k q = G.X i q₀ → k = .inr (.inr i) ∧ SamePoint q q₀

theorem EdgeChart.continuousWithinAt_edge {M D : Set _} {Y : Pl → ExteriorAmbient} {r : ℝ} {ξ z : Pl} (ch : EdgeChart M D ξ r Y z) : ContinuousWithinAt Y D z := by
  obtain ⟨E, sE, eq, -, -⟩ := ch.extends_
  exact sE.continuousAt.continuousWithinAt.congr_of_eventuallyEq eq (eq.self_of_nhdsWithin ch.mem)

variable {G : SurfaceCharts EF EH I T} {SF : EF → ℝ} {SH : EH → ℝ} {R : ℝ} {eF : EF × Bool ≃ Σ i, Fin (T i).γ} {eH : EH × Bool ≃ Σ i, Fin (T i).β} {M : Set ExteriorAmbient}
namespace PiecesOn

theorem domain_periodic : PeriodicDomains (pieceDomain T SF SH R) := by
  rintro (e | e | i) q hq n
  · exact hq
  · exact ⟨hq.1, by rw [wrap_shift]; exact hq.2⟩
  · exact ⟨hq.1, fun j => (hq.2 j).trans (le_of_eq (holeDist_same (q := q) (q' := (q.1, q.2 + n * (2 * Real.pi))) ⟨rfl, n, rfl⟩).symm)⟩

theorem chartF_period (h : PiecesOn G SF SH R eF eH M) (e : EF) (q : Pl) (n : ℤ) : G.YF e (q.1, q.2 + n * (2 * Real.pi)) = G.YF e q := by
  have p : Function.Periodic (fun t => G.YF e (q.1, t)) (2 * Real.pi) := fun t => by simpa using h.periodF e (q.1, t)
  exact p.int_mul n q.2

theorem chartX_period (h : PiecesOn G SF SH R eF eH M) (i : I) (q : Pl) (n : ℤ) : G.X i (q.1, q.2 + n * (2 * Real.pi)) = G.X i q := by
  have p : Function.Periodic (fun t => G.X i (q.1, t)) (2 * Real.pi) := fun t => h.periodX i q.1 t
  exact p.int_mul n q.2

theorem chart_periodic (h : PiecesOn G SF SH R eF eH M) (k : EF ⊕ EH ⊕ I) (q : Pl) (n : ℤ) : pieceChart G k (q.1, q.2 + n * (2 * Real.pi)) = pieceChart G k q := by
  rcases k with e | e | i
  · change G.pF e + G.qF e _ = _
    rw [h.chartF_period]; rfl
  · change 0 + G.qH e (G.YH e (q.1, wrap (q.2 + n * (2 * Real.pi)))) = _
    rw [wrap_shift]; rfl
  · exact h.chartX_period i q n

/-- A full neck near `q` is the chart on the box over one period. -/
theorem shiftedF (h : PiecesOn G SF SH R eF eH M) (e : EF) (q : Pl) : ∃ c : ℝ, angleShift c q = (q.1, wrap q.2) ∧ ShiftedChart (pieceChart G (.inl e)) (pieceDomain T SF SH R (.inl e)) (pieceChart G (.inl e)) (fullBox (SF e)) c q := by
  obtain ⟨n, hn⟩ := wrap_same q.2
  have e1 : angleShift (n * (2 * Real.pi)) q = (q.1, wrap q.2) := by rw [angleShift_apply]; exact Prod.ext rfl (by change q.2 - _ = _; linarith)
  refine ⟨n * (2 * Real.pi), e1, ?_⟩
  have near : ∀ᶠ y in 𝓝 q, |(angleShift (n * (2 * Real.pi)) y).2| < 4 := by
    refine ((continuous_abs.comp continuous_snd).comp (angleShift (n * (2 * Real.pi))).continuous).continuousAt.eventually (gt_mem_nhds ?_)
    change |(angleShift _ q).2| < 4
    rw [e1]
    exact (abs_wrap_le_pi _).trans_lt Real.pi_lt_four
  filter_upwards [shiftedChart_periodic (domain_periodic (T := T) (SF := SF) (SH := SH) (R := R) (.inl e)) (h.chart_periodic (.inl e)) q n, near] with y h1 h2
  exact ⟨⟨fun a => ⟨a, h2.le⟩, fun a => a.1⟩, h1.2⟩

/-- A half neck near `q` is the chart on the half box. -/
theorem shiftedH (e : EH) {q : Pl} (hq : |wrap q.2| ≤ Real.pi / 2) : ∃ c : ℝ, angleShift c q = (q.1, wrap q.2) ∧ ShiftedChart (pieceChart G (.inr (.inl e))) (pieceDomain T SF SH R (.inr (.inl e))) (fun y => 0 + G.qH e (G.YH e y)) (halfBox (SH e)) c q :=
  shiftedChart_wrap (N := fun y => 0 + G.qH e (G.YH e y)) hq

theorem shifted_continuous {Y N : Pl → ExteriorAmbient} {D D₀ : Set Pl} {c : ℝ} {q : Pl} (h : ShiftedChart Y D N D₀ c q) (k : ContinuousWithinAt N D₀ (angleShift c q)) : ContinuousWithinAt Y D q := by
  have t : Tendsto (angleShift c) (𝓝[D] q) (𝓝[D₀] (angleShift c q)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(angleShift c).continuous.continuousAt.mono_left nhdsWithin_le_nhds, by filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with y h1 h2 using h1.1.mp h2⟩
  have := k.tendsto.comp t
  rw [← h.self_of_nhds.2] at this
  exact this.congr' (by filter_upwards [nhdsWithin_le_nhds h] with y h1 using h1.2.symm)

theorem mem_boxF {e : EF} {q : Pl} (hq : |q.1| ≤ SF e) : ((q.1, wrap q.2) : Pl) ∈ fullBox (SF e) := ⟨hq, (abs_wrap_le_pi _).trans Real.pi_lt_four.le⟩

theorem chart_continuous (h : PiecesOn G SF SH R eF eH M) (k : EF ⊕ EH ⊕ I) : ContinuousOn (pieceChart G k) (pieceDomain T SF SH R k) := by
  rcases k with e | e | i <;> intro q hq
  · obtain ⟨c, hc, sh⟩ := h.shiftedF e q
    obtain ⟨r, -, ch⟩ := h.edgeF e _ (mem_boxF hq)
    exact shifted_continuous sh (by rw [hc]; exact ch.continuousWithinAt_edge)
  · obtain ⟨c, hc, sh⟩ := shiftedH (G := G) (SF := SF) (SH := SH) (R := R) e hq.2
    obtain ⟨r, -, ch⟩ := h.edgeH e _ (show ((q.1, wrap q.2) : Pl) ∈ halfBox (SH e) from hq)
    exact shifted_continuous sh (by rw [hc]; exact ch.continuousWithinAt_edge)
  · obtain ⟨r, -, ch⟩ := h.edgeX i q hq
    exact ch.continuousWithinAt_edge.mono fun q hq => hq.1

theorem chart_into (h : PiecesOn G SF SH R eF eH M) (k : EF ⊕ EH ⊕ I) {q : Pl} (hq : q ∈ pieceDomain T SF SH R k) : pieceChart G k q ∈ M := by
  rcases k with e | e | i
  · obtain ⟨c, hc, sh⟩ := h.shiftedF e q
    obtain ⟨r, -, ch⟩ := h.edgeF e _ (mem_boxF hq)
    rw [sh.self_of_nhds.2, hc]; exact ch.into.self_of_nhdsWithin ch.mem
  · obtain ⟨r, -, ch⟩ := h.edgeH e _ (show ((q.1, wrap q.2) : Pl) ∈ halfBox (SH e) from hq)
    exact ch.into.self_of_nhdsWithin ch.mem
  · obtain ⟨r, -, ch⟩ := h.edgeX i q hq
    exact ch.into.self_of_nhdsWithin ch.mem

/-- **The points of a neck which are not end points.** -/
theorem neck_free (h : PiecesOn G SF SH R eF eH M) (k : EF ⊕ EH) {q : Pl} (hq : q ∈ pieceDomain T SF SH R (k.elim .inl fun e => .inr (.inl e))) (n : q ∉ pieceEnd I SF SH (k.elim .inl fun e => .inr (.inl e))) :
    let k' : EF ⊕ EH ⊕ I := k.elim .inl fun e => .inr (.inl e)
    𝓝[M] (pieceChart G k' q) ≤ map (pieceChart G k') (𝓝[pieceDomain T SF SH R k'] q) ∧ ∃ A ∈ 𝓝 q, InjOn (pieceChart G k') (A ∩ pieceDomain T SF SH R k') := by
  rcases k with e | e
  · obtain ⟨c, hc, sh⟩ := h.shiftedF e q
    obtain ⟨r, r0, ch⟩ := h.edgeF e _ (mem_boxF hq)
    have lt : |q.1| < SF e := lt_of_le_of_ne hq n
    obtain ⟨Φ, D', y, hΦ, eΦ⟩ := h.charts _ (ch.into.self_of_nhdsWithin ch.mem)
    have box : fullBox (SF e) ∈ 𝓝 ((q.1, wrap q.2) : Pl) :=
      mem_of_superset (((isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)).mem_nhds (show _ ∈ {y : Pl | |y.1| < SF e} ∩ {y : Pl | |y.2| < 4} from ⟨lt, (abs_wrap_le_pi _).trans_lt Real.pi_lt_four⟩))
        fun y hy => ⟨le_of_lt hy.1, le_of_lt hy.2⟩
    exact ⟨sh.covers (by rw [hc]; exact covers_interior hΦ r0 ch eΦ box), sh.injOn (by rw [hc]; exact ch.injOn_near r0)⟩
  · obtain ⟨c, hc, sh⟩ := shiftedH (G := G) (SF := SF) (SH := SH) (R := R) e hq.2
    have hb : ((q.1, wrap q.2) : Pl) ∈ halfBox (SH e) := hq
    obtain ⟨r, r0, ch⟩ := h.edgeH e _ hb
    have lt : |q.1| < SH e := lt_of_le_of_ne hq.1 fun e => n ⟨e, hq.2⟩
    obtain ⟨Φ, D', y, hΦ, eΦ⟩ := h.charts _ (ch.into.self_of_nhdsWithin ch.mem)
    refine ⟨sh.covers ?_, sh.injOn (by rw [hc]; exact ch.injOn_near r0)⟩
    rw [hc]
    have near1 : ∀ᶠ y in 𝓝 ((q.1, wrap q.2) : Pl), |y.1| < SH e := (continuous_abs.comp continuous_fst).continuousAt.eventually (gt_mem_nhds (show |((q.1, wrap q.2) : Pl).1| < SH e from lt))
    rcases hq.2.lt_or_eq with a | a
    · exact covers_interior hΦ r0 ch eΦ (by filter_upwards [near1, (continuous_abs.comp continuous_snd).continuousAt.eventually (gt_mem_nhds (show |((q.1, wrap q.2) : Pl).2| < Real.pi / 2 from a))] with y b1 b2 using ⟨b1.le, le_of_lt b2⟩)
    · -- the side `s φ = π/2`
      have hp := Real.pi_pos
      obtain ⟨s, hs, es⟩ : ∃ s : ℝ, |s| = 1 ∧ wrap q.2 = s * (Real.pi / 2) := by
        rcases (abs_eq (by positivity)).mp a with b | b
        · exact ⟨1, abs_one, by rw [b, one_mul]⟩
        · exact ⟨-1, by simp, by rw [b]; ring⟩
      have ss : s * s = 1 := by rw [← sq, ← sq_abs, hs, one_pow]
      have near2 : ∀ᶠ y in 𝓝 ((q.1, wrap q.2) : Pl), 0 < s * y.2 := by
        refine (by fun_prop : ContinuousAt (fun y : Pl => s * y.2) _).eventually (lt_mem_nhds ?_)
        change 0 < s * wrap q.2
        rw [es, ← mul_assoc, ss, one_mul]; positivity
      have val {y : Pl} (hy : 0 < s * y.2) : |y.2| = s * y.2 := by rw [← abs_of_pos hy, abs_mul, hs, one_mul]
      have lin (y : Pl) : ((-s) • ContinuousLinearMap.snd ℝ ℝ ℝ) (y - (q.1, wrap q.2)) = Real.pi / 2 - s * y.2 := by
        change -s * (y.2 - wrap q.2) = _
        rw [es]; linear_combination (Real.pi / 2) * ss
      refine covers_edge h.exterior hΦ r0 ch eΦ ((uniqueDiffOn_convex (halfBox_convex _) ⟨0, mem_interior.mpr ⟨{y | |y.1| < SH e ∧ |y.2| < Real.pi / 2}, fun y hy => ⟨hy.1.le, hy.2.le⟩, (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const), by simp [h.posH e, hp]⟩⟩) _ hb)
        (l := (-s) • ContinuousLinearMap.snd ℝ ℝ ℝ) ?_ ?_ ?_
      · change -s * 1 ≠ 0
        rw [mul_one]; exact neg_ne_zero.mpr fun z => by simp [z] at hs
      · filter_upwards [near1, near2] with y b1 b2
        rw [lin, sub_nonneg, ← val b2]
        exact ⟨fun k => k.2, fun k => ⟨b1.le, k⟩⟩
      · filter_upwards [near1, near2] with y b1 b2 b3
        rw [lin, sub_eq_zero, ← val b2] at b3
        exact h.rimH e y ⟨b1.le, b3.ge⟩ b3.symm

/-- **The points of a sheet strictly outside the holes.** -/
theorem sheet_free (h : PiecesOn G SF SH R eF eH M) (i : I) {q : Pl} (hq : q ∈ closedOutside (T i) R) (n : ∀ j, sheetHole R (T i).tF j ≠ holeDist (sheetTau (T i).tF j) (mixAngle (T i).θF (T i).θH j) q) :
    𝓝[M] (G.X i q) ≤ map (G.X i) (𝓝[closedOutside (T i) R] q) := by
  obtain ⟨r, r0, ch⟩ := h.edgeX i q hq
  obtain ⟨Φ, D', y, hΦ, eΦ⟩ := h.charts _ (ch.into.self_of_nhdsWithin ch.mem)
  have near : ∀ᶠ y in 𝓝 q, ∀ j, sheetHole R (T i).tF j ≤ holeDist (sheetTau (T i).tF j) (mixAngle (T i).θF (T i).θH j) y :=
    eventually_all.mpr fun j => ((continuous_holeDist _ _).continuousAt.eventually (lt_mem_nhds (lt_of_le_of_ne (hq.2 j) (n j)))).mono fun _ k => k.le
  have en : 𝓝[closedOutside (T i) R] q = 𝓝[{q | filledDoublingA (T i).d ≤ q.1}] q := nhdsWithin_eq_iff_eventuallyEq.mpr (near.mono fun y hy => propext ⟨fun k => k.1, fun k => ⟨k, hy⟩⟩)
  rw [en]
  rcases (show filledDoublingA (T i).d ≤ q.1 from hq.1).lt_or_eq with lt | side
  · exact covers_interior hΦ r0 ch eΦ (mem_of_superset ((isOpen_lt continuous_const continuous_fst).mem_nhds lt) fun q hq => le_of_lt (show filledDoublingA (T i).d < q.1 from hq))
  · refine covers_edge h.exterior hΦ r0 ch eΦ ((uniqueDiffOn_convex (convex_halfSpace_ge (LinearMap.isLinear (LinearMap.fst ℝ ℝ ℝ)) _) ⟨(filledDoublingA (T i).d + 1, 0), mem_interior.mpr ⟨{q | filledDoublingA (T i).d < q.1}, fun q hq => le_of_lt (show filledDoublingA (T i).d < q.1 from hq), isOpen_lt continuous_const continuous_fst, by simp⟩⟩) _ ch.mem)
      (l := ContinuousLinearMap.fst ℝ ℝ ℝ) (by simp) (Eventually.of_forall fun y => ?_) ?_
    · change filledDoublingA (T i).d ≤ y.1 ↔ 0 ≤ y.1 - q.1
      rw [← side, sub_nonneg]
    · filter_upwards [near] with y hy y0
      have y0 : y.1 - q.1 = 0 := y0
      have e : y.1 = filledDoublingA (T i).d := by rw [side]; linarith
      exact h.rimX i y ⟨e.ge, hy⟩ e
end PiecesOn


end Steklov.Realization.Nonlinear
