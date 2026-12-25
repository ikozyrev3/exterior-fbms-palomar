module

public import SteklovLean.Realization.Nonlinear.BrokenAtlas

@[expose] public section

/-! **The pieces cover the surface, and the map is injective up to the identification at the cuts**, if this holds over one point (`IsBrokenAtlas.single`). -/
noncomputable section
open scoped NNReal ContDiff Topology
open Set Filter Function
namespace Steklov.Realization.Nonlinear
open Analytic Holder Neck Collar Jets
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.InitialError
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
local instance localInstance_3f828105_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ
variable {EF EH I : Type} {T : I → ReferenceSheet} {SH : EH → ℝ} {R : ℝ} {eH : EH × Bool ≃ Σ i, Fin (T i).β} {G : SurfaceCharts EF EH I T} {SF : EF → ℝ} {m : ℝ} {M : Set ExteriorAmbient}

theorem open_within {D : Set Pl} {O : Set ↥D} (hO : IsOpen O) {x : ↥D} (hx : x ∈ O) : ∀ᶠ y in 𝓝[D] x.1, ∀ h : y ∈ D, (⟨y, h⟩ : ↥D) ∈ O := by
  rw [nhdsWithin_eq_map_subtype_coe x.2, eventually_map]
  filter_upwards [hO.mem_nhds hx] with y hy _ using hy

/-- An edge chart is injective near its point. -/
theorem EdgeChart.injOn {D : Set Pl} {w : Pl} {r : ℝ} {Y : Pl → ExteriorAmbient} {x : Pl} (h : EdgeChart M D w r Y x) (hr : 0 < r) : ∃ U ∈ 𝓝[D] x, InjOn Y U := by
  obtain ⟨E, hE⟩ := h.extends_
  have inj : Injective (fderiv ℝ E x) := (injective_iff_map_eq_zero _).mpr fun v hv => by
    have k := hE.lower v
    rw [hv, norm_zero] at k
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right k hr)
  obtain ⟨L, -, hL⟩ := SteklovLean.Realization.Finite.BridgeScale.immersion_local_parameters (n := 2) (by norm_num) hE.smooth inj
  refine ⟨{y | Y y = E y ∧ L (E y) = y}, hE.eq.and (hL.filter_mono nhdsWithin_le_nhds), fun a ha b hb e => ?_⟩
  rw [← ha.2, ← hb.2, ← ha.1, ← hb.1, e]

theorem EdgeChart.continuousWithinAt {D : Set Pl} {w : Pl} {r : ℝ} {Y : Pl → ExteriorAmbient} {x : Pl} (h : EdgeChart M D w r Y x) : ContinuousWithinAt Y D x := by
  obtain ⟨E, hE⟩ := h.extends_
  exact hE.smooth.continuousAt.continuousWithinAt.congr_of_eventuallyEq hE.eq (hE.eq.self_of_nhdsWithin h.mem)

/-- **The polar coordinates at a half cut** map the strip onto neighbourhoods in the closed sheet. -/
theorem cutPoint_image {c R : ℝ} (hc : 0 < c) (hR : 0 < R) (θ : ℝ) {φ : ℝ} (hφ : |φ| ≤ Real.pi / 2) {V : Set Pl} (hV : V ∈ 𝓝[cutBand] ((0, φ) : Pl)) : cutPoint c θ R '' (V ∩ cutBand) ∈ 𝓝[{q | Real.artanh c ≤ q.1}] (cutPoint c θ R (0, φ)) := by
  have pi := Real.pi_pos
  have k := map_nhds_of_jacobian ((cutPoint_contDiff c θ R (n := 3)).contDiffAt (x := (0, φ))) (cutPoint_jacobian hc.ne' hR θ _)
  have near : ∀ᶠ x : Pl in 𝓝 (0, φ), |x.2| < Real.pi := (continuous_snd.abs.continuousAt (x := ((0, φ) : Pl))).eventually (gt_mem_nhds (show |φ| < Real.pi by linarith))
  have im := image_mem_map (m := cutPoint c θ R) ((eventually_nhdsWithin_iff.mp hV).and near)
  rw [k] at im
  rw [mem_nhdsWithin_iff_eventually]
  filter_upwards [im] with q ⟨x, ⟨h1, h2⟩, e⟩ hq
  have band : x ∈ cutBand := by
    by_contra no
    have lt : Real.pi / 2 < |x.2| := not_le.mp no
    have neg : Real.cos x.2 < 0 := by
      rw [← Real.cos_abs]
      exact Real.cos_neg_of_pi_div_two_lt_of_lt lt (by linarith)
    rw [← e] at hq
    change Real.artanh c ≤ Real.artanh c + (polarPoint R x).re / c at hq
    rw [polarPoint_re] at hq
    have : R * (Real.exp x.1 * Real.cos x.2) / c < 0 := div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hR (mul_neg_of_pos_of_neg (Real.exp_pos _) neg)) hc
    linarith
  exact ⟨x, ⟨h1 band, band⟩, e⟩

namespace Atlas
variable (h : G.IsBrokenAtlas SF SH R m M eH)
include h

theorem hole_pos (i : I) (j : Fin (T i).γ ⊕ Fin (T i).β) : 0 < sheetHole R (T i).tF j := div_pos h.radius (filledDoublingScale_pos_all (T i).pole.le (T i).le_half _)

/-- The distance of a point of the collar to its centre. -/
theorem holeDist_cutOf (p : EH × Bool) {x : Pl} (hx : Real.exp x.1 < 37 / 20) :
    holeDist (sheetTau (T (eH p).1).tF (.inr (eH p).2)) (mixAngle (T (eH p).1).θF (T (eH p).1).θH (.inr (eH p).2)) (cutOf T R eH p x) = sheetHole R (T (eH p).1).tF (.inr (eH p).2) * Real.exp x.1 := by
  have lp := filledDoublingScale_pos_all (T (eH p).1).pole.le (T (eH p).1).le_half (sheetTau (T (eH p).1).tF (.inr (eH p).2))
  have k := congrArg norm (centreCoord_cutOf (eH := eH) h.radius h.narrow p hx)
  rw [norm_centreCoord lp, norm_polarPoint h.radius] at k
  change _ = R / filledDoublingScale (T (eH p).1).d (sheetTau (T (eH p).1).tF (.inr (eH p).2)) * Real.exp x.1
  field_simp
  linarith

/-- The points of the collar with `ρ ≥ 0` are in the closed sheet. -/
theorem cutOf_mem (p : EH × Bool) {x : Pl} (h0 : 0 ≤ x.1) (hx : Real.exp x.1 < 37 / 20) (h2 : |x.2| ≤ Real.pi / 2) : cutOf T R eH p x ∈ sheetDom (T (eH p).1) R := by
  refine ⟨?_, fun j => ?_⟩
  · change Real.artanh _ ≤ Real.artanh _ + (polarPoint R x).re / _
    refine le_add_of_nonneg_right (div_nonneg ?_ (doublingC_pos _).le)
    rw [polarPoint_re]
    exact mul_nonneg h.radius.le (mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (abs_le.mp h2).1 (abs_le.mp h2).2))
  · by_cases e : j = .inr (eH p).2
    · subst e
      rw [holeDist_cutOf h p hx]
      exact le_mul_of_one_le_right (hole_pos h _ _).le (Real.one_le_exp h0)
    · have lp := filledDoublingScale_pos_all (T (eH p).1).pole.le (T (eH p).1).le_half (sheetTau (T (eH p).1).tF j)
      have k := (h.apart (eH p).1 (cutOf T R eH p x) (.inr (eH p).2) j (Ne.symm e) (by rw [centreCoord_cutOf h.radius h.narrow p hx, norm_polarPoint h.radius]; nlinarith [h.radius])).1
      rw [norm_centreCoord lp] at k
      change R / filledDoublingScale (T (eH p).1).d (sheetTau (T (eH p).1).tF j) ≤ _
      rw [div_le_iff₀ lp]
      linarith [h.radius]

theorem neck_edge (e : EH) {x : Pl} (hx : x ∈ halfBox (SH e)) : EdgeChart M (halfBox (SH e)) (0, 1) (m * (G.aH e * Real.cosh x.1)) (fun y => G.qH e (G.YH e y)) x := h.charts.neckH e x hx
theorem neck_rate (e : EH) (t : ℝ) : 0 < m * (G.aH e * Real.cosh t) := mul_pos h.pos (mul_pos (h.waist e) (Real.cosh_pos _))
theorem sheet_edge (i : I) {q : Pl} (hq : q ∈ sheetDom (T i) R) : EdgeChart M {q | filledDoublingA (T i).d ≤ q.1} (1, 0) (m * filledDoublingScale (T i).d q.1) (G.X i) q := h.charts.sheet i q hq.1 hq.2
theorem sheet_rate (i : I) (t : ℝ) : 0 < m * filledDoublingScale (T i).d t := mul_pos h.pos (filledDoublingScale_pos_all (T i).pole.le (T i).le_half _)

theorem into (p : Piece T SH R) : pieceMap G SH R p ∈ M := by
  rcases p with ⟨e, x, hx⟩ | ⟨i, q, hq⟩
  · exact (neck_edge h e hx).into.self_of_nhdsWithin hx
  · exact (sheet_edge h i hq).into.self_of_nhdsWithin hq.1

theorem cont : Continuous (pieceMap G SH R) := by
  refine continuous_sum_dom.mpr ⟨continuous_sigma fun e => ?_, continuous_sigma fun i => ?_⟩
  · have k : ContinuousOn (fun y => G.qH e (G.YH e y)) (halfBox (SH e)) := fun x hx => (neck_edge h e hx).continuousWithinAt
    exact continuousOn_iff_continuous_restrict.mp k
  · have k : ContinuousOn (G.X i) (sheetDom (T i) R) := fun x hx => (sheet_edge h i hx).continuousWithinAt.mono fun _ h => h.1
    exact continuousOn_iff_continuous_restrict.mp k

theorem period (i : I) (a b : ℝ) (n : ℤ) : G.X i (a, b + 2 * Real.pi * n) = G.X i (a, b) := by
  have k : Function.Periodic (fun b => G.X i (a, b)) (2 * Real.pi) := h.periodic i a
  have := k.int_mul n b
  rwa [mul_comm (n : ℝ)] at this

theorem period' (i : I) (q : Pl) (n : ℤ) : G.X i (q.1, q.2 + 2 * Real.pi * n) = G.X i q := period h i q.1 q.2 n

theorem resp {p q : Piece T SH R} (r : pieceRel eH p q) : pieceMap G SH R p = pieceMap G SH R q := by
  have ns (a : Σ e : EH, ↥(halfBox (SH e))) (b : Σ i : I, ↥(sheetDom (T i) R)) (r : pieceRel eH (.inl a) (.inr b)) : pieceMap G SH R (.inl a) = pieceMap G SH R (.inr b) := by
    obtain ⟨e, x⟩ := a
    obtain ⟨i, q⟩ := b
    obtain ⟨s, h1, h2, n, h3⟩ := rel_neck_sheet h.length r
    dsimp only at h2 h3
    subst h2
    change G.qH e (G.YH e x.1) = G.X _ q.1
    rw [h3, period h]
    have k := (h.cut (e, s)).same x.1.2 x.2.2
    rw [h1]
    exact k
  rcases p with a | a <;> rcases q with b | b
  · rw [rel_neck h r]
  · exact ns a b r
  · exact (ns b a ((pieceRel_equivalence eH).symm r)).symm
  · obtain ⟨i, q⟩ := a
    obtain ⟨i', q'⟩ := b
    obtain ⟨rfl, n, hn⟩ := rel_sheet.mp r
    change G.X i q.1 = G.X i q'.1
    rw [hn, period' h]

/-- The end point of a neck at the cut `p`. -/
theorem end_mem (p : EH × Bool) {φ : ℝ} (hφ : |φ| ≤ Real.pi / 2) : ((endSign p.2 * SH p.1, φ) : Pl) ∈ halfBox (SH p.1) := by
  refine ⟨?_, hφ⟩
  change |endSign p.2 * SH p.1| ≤ _
  rw [abs_mul, abs_of_pos (h.length _)]
  cases p.2 <;> simp [endSign]

/-- **Every point of a piece** is inside a neck, strictly outside the cuts of a sheet, or identified with an end point of a neck. -/
theorem cases (p : Piece T SH R) : (∃ e x, p = .inl ⟨e, x⟩ ∧ |x.1.1| < SH e) ∨ (∃ i q, p = .inr ⟨i, q⟩ ∧ ∀ j, sheetHole R (T i).tF j < holeDist (sheetTau (T i).tF j) (mixAngle (T i).θF (T i).θH j) q.1) ∨
    ∃ (c : EH × Bool) (φ : ℝ) (hφ : |φ| ≤ Real.pi / 2), pieceRel eH (.inl ⟨c.1, ⟨_, end_mem h c hφ⟩⟩) p := by
  rcases p with ⟨e, x⟩ | ⟨i, q⟩
  · rcases x.2.1.lt_or_eq with lt | eq
    · exact .inl ⟨e, x, rfl, lt⟩
    · refine .inr (.inr ⟨(e, decide (0 < x.1.1)), x.1.2, x.2.2, .inl ?_⟩)
      have : x = ⟨_, end_mem h (e, decide (0 < x.1.1)) x.2.2⟩ := Subtype.ext (Prod.ext (sign_of_abs eq (h.length e)) rfl)
      exact congrArg (fun y => Sum.inl (Sigma.mk e y)) this.symm
  · by_cases st : ∀ j, sheetHole R (T i).tF j < holeDist (sheetTau (T i).tF j) (mixAngle (T i).θF (T i).θH j) q.1
    · exact .inr (.inl ⟨i, q, rfl, st⟩)
    · push Not at st
      obtain ⟨j, hj⟩ := st
      have hj := le_antisymm hj (q.2.2 j)
      rcases j with j | j
      · exact ((h.noFull i).false j).elim
      obtain ⟨c, hc⟩ := eH.surjective ⟨i, j⟩
      have key : ∀ a : Σ i, Fin (T i).β, eH c = a → ∀ q : ↥(sheetDom (T a.1) R), holeDist (sheetTau (T a.1).tF (.inr a.2)) (mixAngle (T a.1).θF (T a.1).θH (.inr a.2)) q.1 = sheetHole R (T a.1).tF (.inr a.2) →
          ∃ (φ : ℝ) (hφ : |φ| ≤ Real.pi / 2), pieceRel eH (.inl ⟨c.1, ⟨_, end_mem h c hφ⟩⟩) (.inr ⟨a.1, q⟩) := by
        rintro _ rfl ⟨q, hq⟩ e
        obtain ⟨φ, n, h1, h2⟩ := sheet_on_cut h.radius hq e
        subst h2
        exact ⟨φ, h1, rel_cut h.length c (end_mem h c h1) n hq⟩
      obtain ⟨φ, hφ, r⟩ := key ⟨i, j⟩ hc q hj
      exact .inr (.inr ⟨c, φ, hφ, r⟩)

/-- The cut point of the sheet that belongs to an end point of a neck. -/
theorem end_rel (c : EH × Bool) {φ : ℝ} (hφ : |φ| ≤ Real.pi / 2) :
    pieceRel eH (.inl ⟨c.1, ⟨_, end_mem h c hφ⟩⟩) (.inr ⟨(eH c).1, ⟨cutOf T R eH c (0, φ), cutOf_mem h c le_rfl (by norm_num) hφ⟩⟩) := by
  have k := rel_cut (R := R) h.length c (end_mem h c hφ) 0 (by simpa using cutOf_mem h c (x := (0, φ)) le_rfl (by norm_num) hφ)
  convert k using 4
  simp

/-- **The map is open at every class.** -/
theorem isOpen (p : Piece T SH R) (O : Set (Piece T SH R)) (hO : IsOpen O) (cl : ∀ a, pieceRel eH p a → a ∈ O) : pieceMap G SH R '' O ∈ 𝓝[M] (pieceMap G SH R p) := by
  have oH (e : EH) : IsOpen ((fun x : ↥(halfBox (SH e)) => (Sum.inl ⟨e, x⟩ : Piece T SH R)) ⁻¹' O) := hO.preimage (continuous_inl.comp continuous_sigmaMk)
  have oS (i : I) : IsOpen ((fun x : ↥(sheetDom (T i) R) => (Sum.inr ⟨i, x⟩ : Piece T SH R)) ⁻¹' O) := hO.preimage (continuous_inr.comp continuous_sigmaMk)
  have pO : p ∈ O := cl p (.inl rfl)
  rcases cases h p with ⟨e, x, rfl, lt⟩ | ⟨i, q, rfl, st⟩ | ⟨c, φ, hφ, r⟩
  · obtain ⟨E, hE, ch⟩ := h.charts.neck_chart h.edges h.pos h.exterior h.hasCharts (h.waist e) lt x.2.2
    have e0 : pieceMap G SH R (.inl ⟨e, x⟩) = E x.1 := hE.eq.self_of_nhdsWithin x.2
    rw [e0, ← ch.nhds]
    refine mem_map.mpr ?_
    filter_upwards [hE.eq, open_within (oH e) (x := x) pO, self_mem_nhdsWithin] with y h1 h2 h3
    exact ⟨_, h2 h3, h1⟩
  · obtain ⟨E, hE, ch⟩ := h.charts.sheet_chart h.edges h.pos h.exterior h.hasCharts (fun t => filledDoublingScale_pos_all (T i).pole.le (T i).le_half t) (hole_pos h i) q.2.1 q.2.2
    have e0 : pieceMap G SH R (.inr ⟨i, q⟩) = E q.1 := hE.eq.self_of_nhdsWithin q.2.1
    have far : ∀ᶠ y in 𝓝 q.1, ∀ j, sheetHole R (T i).tF j < holeDist (sheetTau (T i).tF j) (mixAngle (T i).θF (T i).θH j) y := eventually_all.mpr fun j => (continuous_holeDist _ _).continuousAt.eventually (lt_mem_nhds (st j))
    rw [e0, ← ch.nhds]
    refine mem_map.mpr ?_
    filter_upwards [hE.eq, (eventually_nhdsWithin_iff.mp (open_within (oS i) (x := q) pO)).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin, far.filter_mono nhdsWithin_le_nhds] with y h1 h2 h3 h4
    have m : y ∈ sheetDom (T i) R := ⟨h3, fun j => (h4 j).le⟩
    exact ⟨_, h2 m m, h1⟩
  · -- a point of a cut
    rw [← resp h r, resp h (end_rel h c hφ)]
    have a1 := cl _ ((pieceRel_equivalence eH).symm r)
    have a2 := cl _ ((pieceRel_equivalence eH).trans ((pieceRel_equivalence eH).symm r) (end_rel h c hφ))
    have mem := cutOf_mem h c (x := (0, φ)) le_rfl (by norm_num) hφ
    obtain ⟨E, hE, ch⟩ := h.charts.sheet_chart h.edges h.pos h.exterior h.hasCharts (fun t => filledDoublingScale_pos_all (T (eH c).1).pole.le (T (eH c).1).le_half t) (hole_pos h (eH c).1) mem.1 mem.2
    have e0 : pieceMap G SH R (.inr ⟨(eH c).1, ⟨cutOf T R eH c (0, φ), mem⟩⟩) = E (cutOf T R eH c (0, φ)) := hE.eq.self_of_nhdsWithin mem.1
    rw [e0, ← ch.nhds]
    have cm : Tendsto (cutOf T R eH c) (𝓝[cutBand] (0, φ)) (𝓝 (cutOf T R eH c (0, φ))) := ((cutPoint_contDiff _ _ _ (n := 0)).continuous.tendsto _).mono_left nhdsWithin_le_nhds
    have small : ∀ᶠ x : Pl in 𝓝[cutBand] (0, φ), Real.exp x.1 < 37 / 20 := by
      refine ((by fun_prop : ContinuousAt (fun x : Pl => Real.exp x.1) (0, φ)).eventually (gt_mem_nhds ?_)).filter_mono nhdsWithin_le_nhds
      norm_num
    have V := ((h.cut c).cover φ hφ _ (open_within (oH c.1) (x := ⟨_, end_mem h c hφ⟩) a1)).and (small.and (cm.eventually (eventually_nhdsWithin_iff.mp (open_within (oS (eH c).1) (x := ⟨_, mem⟩) a2))))
    have im : _ ∈ 𝓝[{q : Pl | filledDoublingA (T (eH c).1).d ≤ q.1}] (cutOf T R eH c (0, φ)) := cutPoint_image (doublingC_pos (T (eH c).1)) h.radius ((T (eH c).1).θH (eH c).2) hφ V
    refine mem_map.mpr ?_
    filter_upwards [hE.eq, im] with y h1 h2
    obtain ⟨x, ⟨⟨k1, k2, k3⟩, xb⟩, rfl⟩ := h2
    rw [mem_preimage, ← h1]
    rcases le_total x.1 0 with x0 | x0
    · obtain ⟨v, v1, v2, v3⟩ := k1 x0
      exact ⟨_, v2 v1, v3⟩
    · have m := cutOf_mem h c x0 k2 xb
      exact ⟨_, k3 m m, rfl⟩
end Atlas
end Steklov.Realization.Nonlinear
