module

public import SteklovLean.Realization.Assembly.HalfCutLink
public import SteklovLean.Realization.Assembly.PiecesOn

@[expose] public section

/-! **The necks and the sheets of `SurfaceCharts` are glued pieces.** `PiecesOn.gluing`: the data `PiecesOn` give `PieceGluing`. Hence the necks and the sheets cover the connected surface `M` and overlap only in the cuts, and functions on the pieces which agree at the cuts are one function on `M`. -/
noncomputable section
open Set Metric Filter Function
open scoped ContDiff Topology
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Collar Analytic.Jets Analytic.Neck Analytic.Interface SteklovLean.Realization.Finite SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Flux
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
local notation "Pl" => ℝ × ℝ

local instance localInstance_94377c39_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩


variable {EF EH I : Type} {T : I → ReferenceSheet} {G : SurfaceCharts EF EH I T} {SF : EF → ℝ} {SH : EH → ℝ} {R : ℝ} {eF : EF × Bool ≃ Σ i, Fin (T i).γ} {eH : EH × Bool ≃ Σ i, Fin (T i).β} {M : Set ExteriorAmbient}
namespace PiecesOn

theorem endSide_same {q q' : Pl} (h : SamePoint q q') : endSide q' = endSide q := by unfold endSide; rw [h.1]


/-- The side is constant near an end point. -/
theorem endSide_near {S : ℝ} (hS : 0 < S) {q : Pl} (h : |q.1| = S) : ∀ᶠ y in 𝓝 q, endSide y = endSide q := by
  unfold endSide
  rcases (abs_eq hS.le).mp h with e | e
  · filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds (show 0 < q.1 by rw [e]; exact hS))] with y hy
    simp only [hy, show 0 < q.1 by rw [e]; exact hS]
  · have n : q.1 < 0 := by rw [e]; linarith
    filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds n)] with y hy
    simp only [not_lt.mpr (le_of_lt hy), not_lt.mpr n.le]

/-- **The statements at an end of a full neck.** -/
theorem endF (h : PiecesOn G SF SH R eF eH M) (e : EF) {q : Pl} (hq : |q.1| = SF e) :
    let p := (e, endSide q); let Y := pieceChart G (.inl e); let D := pieceDomain T SF SH R (.inl e : EF ⊕ EH ⊕ I); let m := cutCircle (T (eF p).1) R (.inl (eF p).2)
    G.X (eF p).1 (m q.2) = Y q ∧ m q.2 ∈ closedOutside (T (eF p).1) R ∧ (∀ A ∈ 𝓝 q, ∀ B ∈ 𝓝 (m q.2), Y '' (A ∩ D) ∪ G.X (eF p).1 '' (B ∩ closedOutside (T (eF p).1) R) ∈ 𝓝[M] (Y q)) ∧
    ∃ A ∈ 𝓝 q, ∃ B ∈ 𝓝 (m q.2), InjOn Y (A ∩ D) ∧ InjOn (G.X (eF p).1) (B ∩ closedOutside (T (eF p).1) R) ∧ ∀ a ∈ A ∩ D, ∀ b ∈ B ∩ closedOutside (T (eF p).1) R, Y a = G.X (eF p).1 b → a.1 = q.1 ∧ b = m a.2 := by
  intro p Y D m
  obtain ⟨Zc, g, L, cut⟩ := h.linkF p q.2
  have es : endSign p.2 * SF p.1 = q.1 := endSide_spec (h.posF e) hq
  rw [es] at cut
  have sh : ShiftedChart Y D (fun y => G.pF p.1 + G.qF p.1 (G.YF p.1 y)) {q | |q.1| ≤ SF p.1} 0 q := Eventually.of_forall fun y => by
    have : angleShift 0 y = y := by rw [angleShift_apply, sub_zero]
    rw [this]; exact ⟨Iff.rfl, rfl⟩
  obtain ⟨a1, a2, a3, A, hA, B, hB, i1, i2, i3⟩ := L.shifted cut sh (by rw [angleShift_apply, sub_zero])
  refine ⟨a1, a2, a3, A, hA, B, hB, i1, i2, fun a ha b hb s => ?_⟩
  obtain ⟨ψ, -, k1, k2⟩ := i3 a ha b hb s
  rw [angleShift_apply, sub_zero] at k1
  have k3 : a.2 = ψ := congrArg Prod.snd k1
  exact ⟨(Prod.mk.inj k1).1, by rw [k3]; exact k2⟩

/-- **The statements at an end of a half neck.** -/
theorem endH (h : PiecesOn G SF SH R eF eH M) (e : EH) {q : Pl} (hq : |q.1| = SH e) (hφ : |wrap q.2| ≤ Real.pi / 2) :
    let p := (e, endSide q); let Y := pieceChart G (.inr (.inl e)); let D := pieceDomain T SF SH R (.inr (.inl e) : EF ⊕ EH ⊕ I); let m := cutCircle (T (eH p).1) R (.inr (eH p).2)
    G.X (eH p).1 (m (wrap q.2)) = Y q ∧ m (wrap q.2) ∈ closedOutside (T (eH p).1) R ∧ (∀ A ∈ 𝓝 q, ∀ B ∈ 𝓝 (m (wrap q.2)), Y '' (A ∩ D) ∪ G.X (eH p).1 '' (B ∩ closedOutside (T (eH p).1) R) ∈ 𝓝[M] (Y q)) ∧
    ∃ A ∈ 𝓝 q, ∃ B ∈ 𝓝 (m (wrap q.2)), InjOn Y (A ∩ D) ∧ InjOn (G.X (eH p).1) (B ∩ closedOutside (T (eH p).1) R) ∧ ∀ a ∈ A ∩ D, ∀ b ∈ B ∩ closedOutside (T (eH p).1) R, Y a = G.X (eH p).1 b → a.1 = q.1 ∧ b = m (wrap a.2) := by
  intro p Y D m
  have hp := Real.pi_pos
  obtain ⟨Zc, g, L, cut⟩ := h.linkH p _ hφ
  have es : endSign p.2 * SH p.1 = q.1 := endSide_spec (h.posH e) hq
  rw [es] at cut
  obtain ⟨c, hc, sh⟩ := shiftedH (G := G) (SF := SF) (SH := SH) (R := R) e hφ
  have em (φ : ℝ) : m φ = cutPoint (filledDoublingC (T (eH p).1).d) ((T (eH p).1).θH (eH p).2) R (0, φ) := cutCircle_half _ _ _ _
  obtain ⟨a1, a2, a3, A, hA, B, hB, i1, i2, i3⟩ := L.shifted cut sh hc
  simp only [em]
  refine ⟨a1, a2, a3, _, inter_mem hA sh, B, hB, i1.mono (inter_subset_inter_left _ inter_subset_left), i2, fun a ha b hb s => ?_⟩
  obtain ⟨ψ, k0, k1, k2⟩ := i3 a ⟨ha.1.1, ha.2⟩ b hb s
  have k0 : |ψ| ≤ Real.pi / 2 := k0
  refine ⟨(Prod.mk.inj (show ((a.1, a.2 - c) : Pl) = (q.1, ψ) from k1)).1, ?_⟩
  -- the angle of `a` is `ψ` up to the period, since both are the angle of `a` after the same shift
  obtain ⟨n, hn⟩ := wrap_same q.2
  have c1 : q.2 - c = wrap q.2 := congrArg Prod.snd hc
  have c2 : a.2 - c = ψ := congrArg Prod.snd k1
  have : a.2 = ψ + n * (2 * Real.pi) := by linarith
  rw [this, wrap_shift, wrap_of_abs_lt (by linarith)]
  exact k2

/-- **The gluing hypotheses hold.** -/
theorem gluing [Finite EF] [Finite EH] [Finite I] (h : PiecesOn G SF SH R eF eH M) : PieceGluing M (pieceDomain T SF SH R) (pieceChart G) (pieceEnd I SF SH) (pieceSheet eF eH) (pieceCut R eF eH) := by
  have endSub : ∀ k, pieceEnd I SF SH k ⊆ pieceDomain T SF SH R k := by
    rintro (e | e | i) q hq
    · exact le_of_eq hq
    · exact ⟨hq.1.le, hq.2⟩
    · exact absurd hq (notMem_empty q)
  have wrapClosed : IsClosed {q : Pl | |wrap q.2| ≤ Real.pi / 2} := by
    have e : {q : Pl | |wrap q.2| ≤ Real.pi / 2} = {q : Pl | ‖((q.2 : ℝ) : AddCircle (2 * Real.pi))‖ ≤ Real.pi / 2} := by ext q; rw [mem_ofPred_eq, mem_ofPred_eq, abs_wrap_eq_norm]
    rw [e]
    exact isClosed_le (continuous_norm.comp ((AddCircle.continuous_mk' _).comp continuous_snd)) continuous_const
  have strict {i : I} {q : Pl} (hq : q ∈ closedOutside (T i) R) (free : ∀ k', ∀ q' ∈ pieceEnd I SF SH k', pieceSheet eF eH k' q' = .inr (.inr i) → ¬SamePoint (pieceCut R eF eH k' q') q) :
      ∀ j, sheetHole R (T i).tF j ≠ holeDist (sheetTau (T i).tF j) (mixAngle (T i).θF (T i).θH j) q := by
    intro j hj
    obtain ⟨φ, f1, f2, f3⟩ := exists_cutCircle h.radius hj.symm
    rcases j with j | j
    · obtain ⟨⟨e, b⟩, hp⟩ := eF.surjective ⟨i, j⟩
      have sd : endSide ((endSign b * SF e, φ) : Pl) = b := endSide_eq (h.posF e) rfl
      have hs : |endSign b * SF e| = SF e := by rw [abs_mul, abs_of_pos (h.posF e)]; cases b <;> simp [endSign]
      refine free (.inl e) (endSign b * SF e, φ) hs ?_ ?_
      · change (Sum.inr (Sum.inr (eF (e, endSide _)).1) : EF ⊕ EH ⊕ I) = _
        rw [sd, hp]
      · change SamePoint (cutCircle (T (eF (e, endSide _)).1) R (.inl (eF (e, endSide _)).2) φ) q
        rw [sd, hp]; exact f2
    · obtain ⟨⟨e, b⟩, hp⟩ := eH.surjective ⟨i, j⟩
      have hp2 := Real.pi_pos
      have f4 : |φ| ≤ Real.pi / 2 := f3 hq.1
      have w : wrap φ = φ := wrap_of_abs_lt (by linarith)
      have sd : endSide ((endSign b * SH e, φ) : Pl) = b := endSide_eq (h.posH e) rfl
      have hs : |endSign b * SH e| = SH e := by rw [abs_mul, abs_of_pos (h.posH e)]; cases b <;> simp [endSign]
      refine free (.inr (.inl e)) (endSign b * SH e, φ) ⟨hs, by change |wrap φ| ≤ _; rw [w]; exact f4⟩ ?_ ?_
      · change (Sum.inr (Sum.inr (eH (e, endSide _)).1) : EF ⊕ EH ⊕ I) = _
        rw [sd, hp]
      · change SamePoint (cutCircle (T (eH (e, endSide _)).1) R (.inr (eH (e, endSide _)).2) (wrap φ)) q
        rw [sd, hp, w]; exact f2
  refine { periodic := domain_periodic, closed := ?_, periodicMap := fun k q _ n => h.chart_periodic k q n, continuous := h.chart_continuous, into := fun k q hq => h.chart_into k hq, endSub := endSub, endClosed := ?_, endPeriodic := ?_, target := ?_, targetOut := ?_
           targetPeriodic := ?_, targetPiece := ?_, targetContinuous := ?_, targetInjective := ?_, freeCovers := ?_, freeInjective := ?_, same := ?_, endCovers := ?_, endInjective := ?_, proper := ?_, one := ?_ }
  · rintro (e | e | i)
    · exact isClosed_le (continuous_abs.comp continuous_fst) continuous_const
    · exact (isClosed_le (continuous_abs.comp continuous_fst) continuous_const).inter wrapClosed
    · exact closedOutside_closed _ _
  · rintro (e | e | i)
    · exact isClosed_eq (continuous_abs.comp continuous_fst) continuous_const
    · exact (isClosed_eq (continuous_abs.comp continuous_fst) continuous_const).inter wrapClosed
    · exact isClosed_empty
  · rintro (e | e | i) q hq n
    · exact hq
    · exact ⟨hq.1, by rw [wrap_shift]; exact hq.2⟩
    · exact absurd hq (notMem_empty q)
  · rintro (e | e | i) q hq
    · exact (h.endF e hq).2.1
    · exact (h.endH e hq.1 hq.2).2.1
    · exact absurd hq (notMem_empty q)
  · rintro (e | e | i) q hq
    · exact notMem_empty _
    · exact notMem_empty _
    · exact absurd hq (notMem_empty q)
  · rintro (e | e | i) q hq q' s
    · have sd := endSide_same s
      refine ⟨by change (Sum.inr (Sum.inr (eF (e, endSide q')).1) : EF ⊕ EH ⊕ I) = _; rw [sd]; rfl, ?_⟩
      change SamePoint (cutCircle (T (eF (e, endSide q)).1) R (.inl (eF (e, endSide q)).2) q.2) (cutCircle (T (eF (e, endSide q')).1) R (.inl (eF (e, endSide q')).2) q'.2)
      rw [sd]
      obtain ⟨-, n, hn⟩ := s
      rw [hn, cutCircle_period]; exact SamePoint.refl _
    · have sd := endSide_same s
      refine ⟨by change (Sum.inr (Sum.inr (eH (e, endSide q')).1) : EF ⊕ EH ⊕ I) = _; rw [sd]; rfl, ?_⟩
      change SamePoint (cutCircle (T (eH (e, endSide q)).1) R (.inr (eH (e, endSide q)).2) (wrap q.2)) (cutCircle (T (eH (e, endSide q')).1) R (.inr (eH (e, endSide q')).2) (wrap q'.2))
      rw [sd, s.wrap_eq]; exact SamePoint.refl _
    · exact absurd hq (notMem_empty q)
  · rintro (e | e | i) q hq
    · filter_upwards [nhdsWithin_le_nhds (endSide_near (h.posF e) hq)] with y hy
      change (Sum.inr (Sum.inr (eF (e, endSide y)).1) : EF ⊕ EH ⊕ I) = _
      rw [hy]; rfl
    · filter_upwards [nhdsWithin_le_nhds (endSide_near (h.posH e) hq.1)] with y hy
      change (Sum.inr (Sum.inr (eH (e, endSide y)).1) : EF ⊕ EH ⊕ I) = _
      rw [hy]; rfl
    · exact absurd hq (notMem_empty q)
  · rintro (e | e | i) q hq
    · have c : ContinuousAt (fun y : Pl => cutCircle (T (eF (e, endSide q)).1) R (.inl (eF (e, endSide q)).2) y.2) q := ((cutCircle_continuous _ _ _).comp continuous_snd).continuousAt
      refine (c.congr ?_).continuousWithinAt
      filter_upwards [endSide_near (h.posF e) hq] with y hy
      change _ = cutCircle (T (eF (e, endSide y)).1) R (.inl (eF (e, endSide y)).2) y.2
      rw [hy]
    · have hp := Real.pi_pos
      have cw : ContinuousAt (fun y : Pl => wrap y.2) q := by
        have ev : ∀ᶠ y : Pl in 𝓝 q, wrap y.2 = y.2 - 2 * Real.pi * round (q.2 / (2 * Real.pi)) := (continuous_snd.tendsto q).eventually (wrap_eventually (by have := hq.2; linarith))
        exact (by fun_prop : ContinuousAt (fun y : Pl => y.2 - 2 * Real.pi * round (q.2 / (2 * Real.pi))) q).congr (ev.mono fun y hy => hy.symm)
      have c : ContinuousAt (fun y : Pl => cutCircle (T (eH (e, endSide q)).1) R (.inr (eH (e, endSide q)).2) (wrap y.2)) q := ContinuousAt.comp (g := cutCircle (T (eH (e, endSide q)).1) R (.inr (eH (e, endSide q)).2)) (cutCircle_continuous _ _ _).continuousAt cw
      refine (c.congr ?_).continuousWithinAt
      filter_upwards [endSide_near (h.posH e) hq.1] with y hy
      change _ = cutCircle (T (eH (e, endSide y)).1) R (.inr (eH (e, endSide y)).2) (wrap y.2)
      rw [hy]
    · exact absurd hq (notMem_empty q)
  · -- the cuts of different ends are different
    have first {e e' : EF} {q q' : Pl} (hq : |q.1| = SF e) (hq' : |q'.1| = SF e') (s : (e, endSide q) = (e', endSide q')) : e = e' ∧ q.1 = q'.1 := by
      obtain ⟨rfl, s'⟩ := Prod.mk.inj s
      exact ⟨rfl, by rw [← endSide_spec (h.posF e) hq, ← endSide_spec (h.posF e) hq', s']⟩
    have firstH {e e' : EH} {q q' : Pl} (hq : |q.1| = SH e) (hq' : |q'.1| = SH e') (s : (e, endSide q) = (e', endSide q')) : e = e' ∧ q.1 = q'.1 := by
      obtain ⟨rfl, s'⟩ := Prod.mk.inj s
      exact ⟨rfl, by rw [← endSide_spec (h.posH e) hq, ← endSide_spec (h.posH e) hq', s']⟩
    have key {x y : Σ i, Fin (T i).γ ⊕ Fin (T i).β} {φ φ' : ℝ} (e : x.1 = y.1) (s : SamePoint (cutCircle (T x.1) R x.2 φ) (cutCircle (T y.1) R y.2 φ')) : x = y ∧ ∃ n : ℤ, φ' = φ + n * (2 * Real.pi) := by
      obtain ⟨i, j⟩ := x
      obtain ⟨i', j'⟩ := y
      obtain rfl : i = i' := e
      obtain rfl := cutCircle_disjoint h.radius (h.apart i) (h.small i j) (h.small i j') s
      exact ⟨rfl, cutCircle_injective h.radius (h.small i j) s⟩
    let cF (p : EF × Bool) : Σ i, Fin (T i).γ ⊕ Fin (T i).β := ⟨(eF p).1, .inl (eF p).2⟩
    let cH (p : EH × Bool) : Σ i, Fin (T i).γ ⊕ Fin (T i).β := ⟨(eH p).1, .inr (eH p).2⟩
    let ret : (Σ i, Fin (T i).γ ⊕ Fin (T i).β) → (Σ i, Fin (T i).γ) ⊕ (Σ i, Fin (T i).β) := fun x => match x with
      | ⟨i, .inl j⟩ => .inl ⟨i, j⟩
      | ⟨i, .inr j⟩ => .inr ⟨i, j⟩
    have rF (p : EF × Bool) : ret (cF p) = .inl (eF p) := rfl
    have rH (p : EH × Bool) : ret (cH p) = .inr (eH p) := rfl
    have sheetInj {a b : I} (e : (Sum.inr (Sum.inr a) : EF ⊕ EH ⊕ I) = .inr (.inr b)) : a = b := Sum.inr.inj (Sum.inr.inj e)
    rintro (e | e | i) q hq (e' | e' | i') q' hq' a s
    · obtain ⟨c, n⟩ := key (x := cF (e, endSide q)) (y := cF (e', endSide q')) (sheetInj a) s
      have c' := congrArg ret c
      rw [rF, rF] at c'
      obtain ⟨rfl, c2⟩ := first hq hq' (eF.injective (Sum.inl.inj c'))
      exact ⟨rfl, c2, n⟩
    · obtain ⟨c, n⟩ := key (x := cF (e, endSide q)) (y := cH (e', endSide q')) (sheetInj a) s
      have c' := congrArg ret c
      rw [rF, rH] at c'
      exact absurd c' (by simp)
    · exact absurd hq' (notMem_empty q')
    · obtain ⟨c, n⟩ := key (x := cH (e, endSide q)) (y := cF (e', endSide q')) (sheetInj a) s
      have c' := congrArg ret c
      rw [rF, rH] at c'
      exact absurd c' (by simp)
    · obtain ⟨c, n, hn⟩ := key (x := cH (e, endSide q)) (y := cH (e', endSide q')) (sheetInj a) s
      have c' := congrArg ret c
      rw [rH, rH] at c'
      obtain ⟨rfl, c2⟩ := firstH hq.1 hq'.1 (eH.injective (Sum.inr.inj c'))
      obtain ⟨m, hm⟩ := wrap_same q.2
      obtain ⟨m', hm'⟩ := wrap_same q'.2
      exact ⟨rfl, c2, m' + n - m, by push_cast; linarith⟩
    · exact absurd hq' (notMem_empty q')
    all_goals exact absurd hq (notMem_empty q)
  · rintro (e | e | i) q hq n free
    · exact (h.neck_free (.inl e) hq n).1
    · exact (h.neck_free (.inr e) hq n).1
    · exact h.sheet_free i hq (strict hq free)
  · rintro (e | e | i) q hq n free
    · exact (h.neck_free (.inl e) hq n).2
    · exact (h.neck_free (.inr e) hq n).2
    · obtain ⟨r, r0, ch⟩ := h.edgeX i q hq
      obtain ⟨A, hA, inj⟩ := ch.injOn_near r0
      exact ⟨A, hA, inj.mono (inter_subset_inter_right _ fun y hy => hy.1)⟩
  · rintro (e | e | i) q hq
    · exact (h.endF e hq).1
    · exact (h.endH e hq.1 hq.2).1
    · exact absurd hq (notMem_empty q)
  · rintro (e | e | i) q hq
    · exact (h.endF e hq).2.2.1
    · exact (h.endH e hq.1 hq.2).2.2.1
    · exact absurd hq (notMem_empty q)
  · rintro (e | e | i) q hq
    · obtain ⟨A, hA, B, hB, i1, i2, i3⟩ := (h.endF e hq).2.2.2
      refine ⟨A, hA, B, hB, i1, i2, fun a ha b hb s => ?_⟩
      obtain ⟨k1, k2⟩ := i3 a ha b hb s
      have sd : endSide a = endSide q := by unfold endSide; rw [k1]
      refine ⟨by change |a.1| = _; rw [k1]; exact hq, by change (Sum.inr (Sum.inr (eF (e, endSide a)).1) : EF ⊕ EH ⊕ I) = _; rw [sd]; rfl, ?_⟩
      change b = cutCircle (T (eF (e, endSide a)).1) R (.inl (eF (e, endSide a)).2) a.2
      rw [sd]; exact k2
    · obtain ⟨A, hA, B, hB, i1, i2, i3⟩ := (h.endH e hq.1 hq.2).2.2.2
      refine ⟨A, hA, B, hB, i1, i2, fun a ha b hb s => ?_⟩
      obtain ⟨k1, k2⟩ := i3 a ha b hb s
      have sd : endSide a = endSide q := by unfold endSide; rw [k1]
      refine ⟨⟨by rw [k1]; exact hq.1, ha.2.2⟩, by change (Sum.inr (Sum.inr (eH (e, endSide a)).1) : EF ⊕ EH ⊕ I) = _; rw [sd]; rfl, ?_⟩
      change b = cutCircle (T (eH (e, endSide a)).1) R (.inr (eH (e, endSide a)).2) (wrap a.2)
      rw [sd]; exact k2
    · exact absurd hq (notMem_empty q)
  · intro x hx
    obtain ⟨U, hU, B, hB⟩ := h.far x hx
    obtain ⟨b1, k1⟩ := (finite_range SF).bddAbove
    obtain ⟨b2, k2⟩ := (finite_range SH).bddAbove
    obtain ⟨b3, k3⟩ := (finite_range fun i => |filledDoublingA (T i).d|).bddAbove
    refine ⟨U, hU, max (max b1 b2) (max b3 |B|), ?_⟩
    rintro (e | e | i) q hq m
    · exact ((show |q.1| ≤ SF e from hq).trans (k1 ⟨e, rfl⟩)).trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact (hq.1.trans (k2 ⟨e, rfl⟩)).trans ((le_max_right _ _).trans (le_max_left _ _))
    · have a1 : filledDoublingA (T i).d ≤ q.1 := hq.1
      have a2 := hB i q hq m
      have a3 : |filledDoublingA (T i).d| ≤ b3 := k3 ⟨i, rfl⟩
      refine (abs_le_max_abs_abs a1 a2).trans (le_trans ?_ (le_max_right _ _))
      exact max_le_max a3 le_rfl
  · obtain ⟨i, q₀, hq, one⟩ := h.one
    exact ⟨.inr (.inr i), q₀, hq, notMem_empty _, one⟩
end PiecesOn


end Steklov.Realization.Nonlinear
