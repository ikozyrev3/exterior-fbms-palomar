module

public import SteklovLean.Realization.Nonlinear.PieceCover
public import SteklovLean.Realization.Nonlinear.SingleFibre

@[expose] public section

/-! **The covering theorem for the pieces**: local injectivity up to the identification, separation of the classes, properness; so the pieces cover the connected surface and the map is injective up to the identification as soon as one point is simple. -/
noncomputable section
open scoped NNReal ContDiff Topology
open Set Filter Function Topology
namespace Steklov.Realization.Nonlinear
open Analytic Holder Neck Collar Jets
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.InitialError
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
local instance localInstance_46c104f2_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ
variable {EF EH I : Type} {T : I → ReferenceSheet} {SH : EH → ℝ} {R : ℝ} {eH : EH × Bool ≃ Σ i, Fin (T i).β} {G : SurfaceCharts EF EH I T} {SF : EF → ℝ} {m : ℝ} {M : Set ExteriorAmbient}

/-- The points of one neck with coordinates in `U`. -/
def neckSet (T : I → ReferenceSheet) (SH : EH → ℝ) (R : ℝ) (e : EH) (U : Set Pl) : Set (Piece T SH R) := (fun x : ↥(halfBox (SH e)) => Sum.inl ⟨e, x⟩) '' {x | x.1 ∈ U}
/-- The points of one sheet with a translate in `U`. -/
def sheetSet (T : I → ReferenceSheet) (SH : EH → ℝ) (R : ℝ) (i : I) (U : Set Pl) : Set (Piece T SH R) := (fun q : ↥(sheetDom (T i) R) => Sum.inr ⟨i, q⟩) '' {q | ∃ n : ℤ, (q.1.1, q.1.2 + 2 * Real.pi * n) ∈ U}

theorem neckSet_open (e : EH) {U : Set Pl} (hU : IsOpen U) : IsOpen (neckSet T SH R e U) :=
  (isOpenMap_inl.comp isOpenMap_sigmaMk) _ (hU.preimage continuous_subtype_val)

theorem sheetSet_open (i : I) {U : Set Pl} (hU : IsOpen U) : IsOpen (sheetSet T SH R i U) := by
  refine (isOpenMap_inr.comp isOpenMap_sigmaMk) _ ?_
  rw [setOf_exists]
  exact isOpen_iUnion fun n => hU.preimage (by fun_prop)

/-- The relative distance to the waist: `|σ|/S` on the necks, `1` on the sheets. -/
def pieceHeight : Piece T SH R → ℝ := Sum.elim (fun p => |p.2.1.1| / SH p.1) fun _ => 1

theorem pieceHeight_continuous : Continuous (pieceHeight (T := T) (SH := SH) (R := R)) := by
  refine continuous_sum_dom.mpr ⟨continuous_sigma fun e => ?_, continuous_const⟩
  have c : Continuous fun y : ↥(halfBox (SH e)) => |y.1.1| / SH e := ((by fun_prop : Continuous fun y : ↥(halfBox (SH e)) => y.1.1).abs).div_const _
  exact c

theorem sheetDom_closed (T : ReferenceSheet) (R : ℝ) : IsClosed (sheetDom T R) := by
  have c : IsClosed {q : Pl | ∀ j, sheetHole R T.tF j ≤ holeDist (sheetTau T.tF j) (mixAngle T.θF T.θH j) q} := by
    rw [setOf_forall]
    exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_holeDist _ _)
  exact (isClosed_le continuous_const continuous_fst).inter c

theorem halfBox_compact (S : ℝ) : IsCompact (halfBox S) := by
  have e : halfBox S = Icc (-S) S ×ˢ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    ext x
    change |x.1| ≤ S ∧ |x.2| ≤ Real.pi / 2 ↔ _
    rw [abs_le, abs_le]; rfl
  rw [e]
  exact isCompact_Icc.prod isCompact_Icc

theorem endSign_abs (b : Bool) {S : ℝ} (hS : 0 < S) : |endSign b * S| = S := by
  rw [abs_mul, abs_of_pos hS]; cases b <;> simp [endSign]

theorem endSign_inj {b b' : Bool} {S : ℝ} (hS : 0 < S) (h : endSign b * S = endSign b' * S) : b = b' := by
  rw [← decide_endSign hS b, h, decide_endSign hS b']

namespace Atlas
variable (h : G.IsBrokenAtlas SF SH R m M eH)
include h

theorem height_resp {a b : Piece T SH R} (r : pieceRel eH a b) : pieceHeight a = pieceHeight b := by
  have ns (e : EH) (x : ↥(halfBox (SH e))) (b : Σ i : I, ↥(sheetDom (T i) R)) (r : pieceRel eH (.inl ⟨e, x⟩) (.inr b)) : pieceHeight (T := T) (SH := SH) (R := R) (.inl ⟨e, x⟩) = 1 := by
    obtain ⟨s, h1, -⟩ := rel_neck_sheet h.length r
    change |x.1.1| / SH e = 1
    rw [congrArg Prod.fst h1, endSign_abs s (h.length e), div_self (h.length e).ne']
  rcases a with ⟨e, x⟩ | a <;> rcases b with ⟨e', x'⟩ | b
  · rw [rel_neck h r]
  · exact ns e x b r
  · exact (ns e' x' a ((pieceRel_equivalence eH).symm r)).symm
  · rfl

theorem height_waist {a : Piece T SH R} : a ∈ offWaist ↔ 0 < pieceHeight a := by
  rcases a with ⟨e, x⟩ | a
  · change x.1.1 ≠ 0 ↔ 0 < |x.1.1| / SH e
    rw [div_pos_iff_of_pos_right (h.length e), abs_pos]
  · exact ⟨fun _ => one_pos, fun _ => trivial⟩

theorem height_nonneg (a : Piece T SH R) : 0 ≤ pieceHeight a := by
  rcases a with ⟨e, x⟩ | a
  · exact div_nonneg (abs_nonneg _) (h.length e).le
  · exact zero_le_one

/-- **Different classes are separated.** -/
theorem sep (p q : Piece T SH R) (no : ¬pieceRel eH p q) : ∃ O O' : Set (Piece T SH R), IsOpen O ∧ IsOpen O' ∧ (∀ a, pieceRel eH p a → a ∈ O) ∧ (∀ a, pieceRel eH q a → a ∈ O') ∧ ∀ a ∈ O, ∀ b ∈ O', ¬pieceRel eH a b := by
  by_cases ne : pieceHeight p = pieceHeight q
  · by_cases w : p ∈ offWaist
    · have w' : q ∈ offWaist := (height_waist h).mpr (ne ▸ (height_waist h).mp w)
      letI : TopologicalSpace I := ⊥
      haveI : DiscreteTopology I := ⟨rfl⟩
      have oW : IsOpen (offWaist : Set (Piece T SH R)) := by
        have : (offWaist : Set (Piece T SH R)) = pieceHeight ⁻¹' Ioi 0 := Set.ext fun a => height_waist h
        rw [this]; exact isOpen_Ioi.preimage pieceHeight_continuous
      have cK : ContinuousOn (pieceKey eH) (offWaist : Set (Piece T SH R)) := by
        rintro a ha
        refine ContinuousAt.continuousWithinAt ?_
        rcases a with ⟨e, x⟩ | ⟨i, q⟩
        · have op : IsOpenEmbedding (fun x : ↥(halfBox (SH e)) => (Sum.inl ⟨e, x⟩ : Piece T SH R)) := IsOpenEmbedding.inl.comp IsOpenEmbedding.sigmaMk
          refine op.continuousAt_iff.mp ?_
          have loc : ∀ᶠ y : ↥(halfBox (SH e)) in 𝓝 x, decide (0 < y.1.1) = decide (0 < x.1.1) := by
            have cc : ContinuousAt (fun y : ↥(halfBox (SH e)) => y.1.1) x := by fun_prop
            rcases (show x.1.1 ≠ 0 from ha).lt_or_gt with s | s
            · filter_upwards [cc.eventually (gt_mem_nhds s)] with y hy
              rw [decide_eq_false (not_lt.mpr s.le), decide_eq_false (not_lt.mpr hy.le)]
            · filter_upwards [cc.eventually (lt_mem_nhds s)] with y hy
              rw [decide_eq_true s, decide_eq_true hy]
          have cont : Continuous fun y : ↥(halfBox (SH e)) => (((eH (e, decide (0 < x.1.1))).1, (cutOf T R eH (e, decide (0 < x.1.1)) (0, y.1.2)).1, ((cutOf T R eH (e, decide (0 < x.1.1)) (0, y.1.2)).2 : AddCircle (2 * Real.pi)), |y.1.1| - SH e) : I × ℝ × AddCircle (2 * Real.pi) × ℝ) := by
            have c1 : Continuous fun y : ↥(halfBox (SH e)) => cutOf T R eH (e, decide (0 < x.1.1)) (0, y.1.2) := (cutPoint_contDiff _ _ _ (n := 0)).continuous.comp (by fun_prop)
            exact continuous_const.prodMk ((continuous_fst.comp c1).prodMk (((AddCircle.continuous_mk' _).comp (continuous_snd.comp c1)).prodMk (by fun_prop)))
          refine cont.continuousAt.congr ?_
          filter_upwards [loc] with y hy
          simp only [pieceKey, Function.comp_apply, Sum.elim_inl, hy]
        · have op : IsOpenEmbedding (fun x : ↥(sheetDom (T i) R) => (Sum.inr ⟨i, x⟩ : Piece T SH R)) := IsOpenEmbedding.inr.comp IsOpenEmbedding.sigmaMk
          refine op.continuousAt_iff.mp ?_
          have cont : Continuous fun y : ↥(sheetDom (T i) R) => ((i, y.1.1, (y.1.2 : AddCircle (2 * Real.pi)), 0) : I × ℝ × AddCircle (2 * Real.pi) × ℝ) :=
            continuous_const.prodMk ((by fun_prop : Continuous fun y : ↥(sheetDom (T i) R) => y.1.1).prodMk (((AddCircle.continuous_mk' _).comp (by fun_prop : Continuous fun y : ↥(sheetDom (T i) R) => y.1.2)).prodMk continuous_const))
          exact cont.continuousAt
      have kne : pieceKey eH p ≠ pieceKey eH q := fun e => no (.inr ⟨w, w', e⟩)
      obtain ⟨U, V, oU, oV, hU, hV, dis⟩ := t2_separation kne
      refine ⟨offWaist ∩ pieceKey eH ⁻¹' U, offWaist ∩ pieceKey eH ⁻¹' V, cK.isOpen_inter_preimage oW oU, cK.isOpen_inter_preimage oW oV, ?_, ?_, ?_⟩
      · rintro a (rfl | ⟨-, h2, h3⟩)
        · exact ⟨w, hU⟩
        · exact ⟨h2, by rw [mem_preimage, ← h3]; exact hU⟩
      · rintro a (rfl | ⟨-, h2, h3⟩)
        · exact ⟨w', hV⟩
        · exact ⟨h2, by rw [mem_preimage, ← h3]; exact hV⟩
      · rintro a ⟨-, ha⟩ b ⟨-, hb⟩ (rfl | ⟨-, -, e⟩)
        · exact disjoint_left.mp dis ha hb
        · rw [mem_preimage, e] at ha
          exact disjoint_left.mp dis ha hb
    · -- two points of waists
      have w' : q ∉ offWaist := fun k => w ((height_waist h).mpr (ne ▸ (height_waist h).mp k))
      have pq : p ≠ q := fun e => no (.inl e)
      obtain ⟨U, V, oU, oV, hU, hV, dis⟩ := t2_separation pq
      have low (a : Piece T SH R) (ha : a ∉ offWaist) : pieceHeight a < 1 := by
        have : pieceHeight a = 0 := le_antisymm (not_lt.mp fun k => ha ((height_waist h).mpr k)) (height_nonneg h a)
        rw [this]; exact one_pos
      have oL : IsOpen (pieceHeight ⁻¹' Iio 1 : Set (Piece T SH R)) := isOpen_Iio.preimage pieceHeight_continuous
      refine ⟨U ∩ pieceHeight ⁻¹' Iio 1, V ∩ pieceHeight ⁻¹' Iio 1, oU.inter oL, oV.inter oL, ?_, ?_, ?_⟩
      · rintro a (rfl | ⟨h1, -⟩)
        · exact ⟨hU, low _ w⟩
        · exact absurd h1 w
      · rintro a (rfl | ⟨h1, -⟩)
        · exact ⟨hV, low _ w'⟩
        · exact absurd h1 w'
      · rintro a ⟨ha, la⟩ b ⟨hb, lb⟩ r
        rcases a with a | a
        · rcases b with b | b
          · rw [rel_neck h r] at ha
            exact disjoint_left.mp dis ha hb
          · exact lt_irrefl (1 : ℝ) lb
        · exact lt_irrefl (1 : ℝ) la
  · obtain ⟨U, V, oU, oV, hU, hV, dis⟩ := t2_separation ne
    refine ⟨pieceHeight ⁻¹' U, pieceHeight ⁻¹' V, oU.preimage pieceHeight_continuous, oV.preimage pieceHeight_continuous, fun a r => ?_, fun a r => ?_, fun a ha b hb r => ?_⟩
    · rw [mem_preimage, ← height_resp h r]; exact hU
    · rw [mem_preimage, ← height_resp h r]; exact hV
    · rw [mem_preimage, height_resp h r] at ha
      exact disjoint_left.mp dis ha hb

/-- Two points of one sheet with translates in a set on which the chart is injective. -/
theorem sheetSet_inj {i : I} {U : Set Pl} (hU : InjOn (G.X i) (U ∩ sheetDom (T i) R)) {a b : Piece T SH R} (ha : a ∈ sheetSet T SH R i U) (hb : b ∈ sheetSet T SH R i U) (e : pieceMap G SH R a = pieceMap G SH R b) : pieceRel eH a b := by
  obtain ⟨q, ⟨n, hn⟩, rfl⟩ := ha
  obtain ⟨q', ⟨n', hn'⟩, rfl⟩ := hb
  change G.X i q.1 = G.X i q'.1 at e
  rw [← period' h i q.1 n, ← period' h i q'.1 n'] at e
  have k := hU ⟨hn, sheetDom_period q.2 n⟩ ⟨hn', sheetDom_period q'.2 n'⟩ e
  refine rel_sheet.mpr ⟨rfl, n - n', Prod.ext (congrArg Prod.fst k).symm ?_⟩
  have k2 : q.1.2 + 2 * Real.pi * n = q'.1.2 + 2 * Real.pi * n' := congrArg Prod.snd k
  push_cast
  change q'.1.2 = q.1.2 + 2 * Real.pi * (n - n')
  linarith

/-- **The map is injective up to the identification near every class.** -/
theorem inj (p : Piece T SH R) : ∃ O : Set (Piece T SH R), IsOpen O ∧ (∀ a, pieceRel eH p a → a ∈ O) ∧ ∀ a ∈ O, ∀ b ∈ O, pieceMap G SH R a = pieceMap G SH R b → pieceRel eH a b := by
  rcases cases h p with ⟨e, x, rfl, lt⟩ | ⟨i, q, rfl, st⟩ | ⟨c, φ, hφ, r⟩
  · obtain ⟨U, hU, iU⟩ := (neck_edge h e x.2).injOn (neck_rate h e _)
    obtain ⟨O, oO, xO, sub⟩ := mem_nhdsWithin.mp hU
    refine ⟨neckSet T SH R e O, neckSet_open e oO, ?_, ?_⟩
    · rintro (a | a) r
      · rw [← rel_neck h r]; exact ⟨x, xO, rfl⟩
      · have k := height_resp h r
        change |x.1.1| / SH e = 1 at k
        rw [div_eq_one_iff_eq (h.length e).ne'] at k
        exact absurd k lt.ne
    · rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ k
      have : y = y' := Subtype.ext (iU (sub ⟨hy, y.2⟩) (sub ⟨hy', y'.2⟩) k)
      subst this
      exact .inl rfl
  · obtain ⟨U, hU, iU⟩ := (sheet_edge h i q.2).injOn (sheet_rate h i _)
    obtain ⟨O, oO, xO, sub⟩ := mem_nhdsWithin.mp hU
    refine ⟨sheetSet T SH R i O, sheetSet_open i oO, ?_, fun a ha b hb => sheetSet_inj h (iU.mono fun y hy => sub ⟨hy.1, hy.2.1⟩) ha hb⟩
    rintro (⟨e, x⟩ | ⟨i', q'⟩) r
    · exfalso
      obtain ⟨s, h1, h2, n, h3⟩ := rel_neck_sheet h.length ((pieceRel_equivalence eH).symm r)
      dsimp only at h2 h3
      subst h2
      have k := st (.inr (eH (e, s)).2)
      rw [h3, holeDist_period] at k
      have k' := holeDist_cutOf h (e, s) (x := (0, x.1.2)) (by norm_num)
      rw [Real.exp_zero, mul_one] at k'
      exact absurd k'.symm k.ne
    · obtain ⟨rfl, n, hn⟩ := rel_sheet.mp r
      refine ⟨q', ⟨-n, ?_⟩, rfl⟩
      rw [hn]
      push_cast
      convert xO using 1
      exact Prod.ext rfl (by ring)
  · have mem := cutOf_mem h c (x := (0, φ)) le_rfl (by norm_num) hφ
    obtain ⟨U₁, hU₁, iU₁⟩ := (neck_edge h c.1 (end_mem h c hφ)).injOn (neck_rate h c.1 _)
    obtain ⟨U₂, hU₂, iU₂⟩ := (sheet_edge h (eH c).1 mem).injOn (sheet_rate h (eH c).1 _)
    obtain ⟨A, hA, V, hV, ap⟩ := (h.cut c).apart φ hφ
    have small : ∀ᶠ x : Pl in 𝓝[cutBand] (0, φ), Real.exp x.1 < 37 / 20 := by
      refine ((by fun_prop : ContinuousAt (fun x : Pl => Real.exp x.1) (0, φ)).eventually (gt_mem_nhds ?_)).filter_mono nhdsWithin_le_nhds
      norm_num
    have im : _ ∈ 𝓝[{q : Pl | filledDoublingA (T (eH c).1).d ≤ q.1}] (cutOf T R eH c (0, φ)) := cutPoint_image (doublingC_pos (T (eH c).1)) h.radius ((T (eH c).1).θH (eH c).2) hφ (inter_mem hV small)
    obtain ⟨O₁, oO₁, xO₁, sub₁⟩ := mem_nhdsWithin.mp (inter_mem hU₁ hA)
    obtain ⟨O₂, oO₂, xO₂, sub₂⟩ := mem_nhdsWithin.mp (inter_mem hU₂ im)
    have mix : ∀ a ∈ neckSet T SH R c.1 O₁, ∀ b ∈ sheetSet T SH R (eH c).1 O₂, pieceMap G SH R a = pieceMap G SH R b → pieceRel eH a b := by
      rintro _ ⟨y, hy, rfl⟩ _ ⟨q, ⟨n, hn⟩, rfl⟩ k
      change G.qH c.1 (G.YH c.1 y.1) = G.X (eH c).1 q.1 at k
      rw [← period' h _ q.1 n] at k
      have dq := sheetDom_period q.2 n
      obtain ⟨x, ⟨⟨x1, x2⟩, x3⟩, e⟩ := (sub₂ ⟨hn, dq.1⟩).2
      change cutOf T R eH c x = _ at e
      have x0 : 0 ≤ x.1 := by
        have k1 := dq.2 (.inr (eH c).2)
        rw [← e, holeDist_cutOf h c x2] at k1
        exact Real.one_le_exp_iff.mp (by have := hole_pos h (eH c).1 (.inr (eH c).2); exact (le_mul_iff_one_le_right this).mp k1)
      obtain ⟨z1, z2⟩ := ap y.1 (sub₁ ⟨hy, y.2⟩).2 x x1 x0 (by rw [← e] at k; exact k)
      have ex : x = (0, x.2) := Prod.ext z1 rfl
      rw [ex] at e
      have eq : q.1 = ((cutOf T R eH c (0, x.2)).1, (cutOf T R eH c (0, x.2)).2 + 2 * Real.pi * ((-n : ℤ) : ℝ)) := by
        rw [e]; push_cast
        exact Prod.ext rfl (by ring)
      have r := rel_cut (R := R) (T := T) (eH := eH) h.length c (φ := x.2) (z2 ▸ y.2) (-n) (eq ▸ q.2)
      have e1 : y = ⟨(endSign c.2 * SH c.1, x.2), z2 ▸ y.2⟩ := Subtype.ext z2
      have e2 : q = ⟨_, eq ▸ q.2⟩ := Subtype.ext eq
      change pieceRel eH (.inl ⟨c.1, y⟩) (.inr ⟨(eH c).1, q⟩)
      rw [e1, e2]
      exact r
    refine ⟨neckSet T SH R c.1 O₁ ∪ sheetSet T SH R (eH c).1 O₂, (neckSet_open _ oO₁).union (sheetSet_open _ oO₂), ?_, ?_⟩
    · intro a r'
      have r := (pieceRel_equivalence eH).trans r r'
      rcases a with a | ⟨i, q⟩
      · rw [← rel_neck h r]; exact .inl ⟨_, xO₁, rfl⟩
      · obtain ⟨s, h1, h2, n, h3⟩ := rel_neck_sheet h.length r
        dsimp only at h1 h2 h3
        have es : s = c.2 := endSign_inj (h.length c.1) (congrArg Prod.fst h1).symm
        subst es
        subst h2
        refine .inr ⟨q, ⟨-n, ?_⟩, rfl⟩
        rw [h3]
        push_cast
        convert xO₂ using 1
        exact Prod.ext rfl (by ring)
    · rintro a (ha | ha) b (hb | hb) k
      · obtain ⟨y, hy, rfl⟩ := ha
        obtain ⟨y', hy', rfl⟩ := hb
        have : y = y' := Subtype.ext (iU₁ (sub₁ ⟨hy, y.2⟩).1 (sub₁ ⟨hy', y'.2⟩).1 k)
        subst this
        exact .inl rfl
      · exact mix a ha b hb k
      · exact (pieceRel_equivalence eH).symm (mix b hb a ha k.symm)
      · exact sheetSet_inj h (iU₂.mono fun y hy => (sub₂ ⟨hy.1, hy.2.1⟩).1) ha hb k

omit h in
/-- **The part of the pieces below the height `t`** is covered by a compact set of representatives. -/
theorem compact_low [Finite EH] [Finite I] (t : ℝ) : ∃ C : Set (Piece T SH R), IsCompact C ∧ ∀ p : Piece T SH R, Sum.elim (fun _ => True) (fun a => a.2.1.1 ≤ t) p → ∃ p' ∈ C, pieceRel eH p p' := by
  let K (i : I) : Set ↥(sheetDom (T i) R) := {q | q.1.1 ≤ t ∧ q.1.2 ∈ Icc 0 (2 * Real.pi)}
  have cK (i : I) : IsCompact (K i) := by
    have c1 : IsCompact ((Subtype.val : ↥(sheetDom (T i) R) → Pl) ⁻¹' (Icc (filledDoublingA (T i).d) t ×ˢ Icc 0 (2 * Real.pi))) :=
      (sheetDom_closed (T i) R).isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_Icc.prod isCompact_Icc)
    refine c1.of_isClosed_subset ?_ ?_
    · exact (isClosed_le (by fun_prop : Continuous fun q : ↥(sheetDom (T i) R) => q.1.1) continuous_const).inter (isClosed_Icc.preimage (by fun_prop : Continuous fun q : ↥(sheetDom (T i) R) => q.1.2))
    · rintro q ⟨h1, h2⟩
      exact ⟨⟨q.2.1, h1⟩, h2⟩
  refine ⟨(⋃ e, (fun x : ↥(halfBox (SH e)) => Sum.inl ⟨e, x⟩) '' univ) ∪ ⋃ i, (fun q : ↥(sheetDom (T i) R) => Sum.inr ⟨i, q⟩) '' K i, ?_, ?_⟩
  · refine (isCompact_iUnion fun e => ?_).union (isCompact_iUnion fun i => (cK i).image (continuous_inr.comp continuous_sigmaMk))
    haveI : CompactSpace ↥(halfBox (SH e)) := isCompact_iff_compactSpace.mp (halfBox_compact _)
    exact isCompact_univ.image (continuous_inl.comp continuous_sigmaMk)
  · intro p hp
    rcases p with ⟨e, z⟩ | ⟨i, q⟩
    · exact ⟨_, .inl (mem_iUnion.mpr ⟨e, z, trivial, rfl⟩), .inl rfl⟩
    · have qt : q.1.1 ≤ t := hp
      have p2 : 0 < 2 * Real.pi := by positivity
      let n : ℤ := -⌊q.1.2 / (2 * Real.pi)⌋
      have f1 := Int.floor_le (q.1.2 / (2 * Real.pi))
      have f2 := Int.lt_floor_add_one (q.1.2 / (2 * Real.pi))
      rw [le_div_iff₀ p2] at f1
      rw [div_lt_iff₀ p2] at f2
      have b : q.1.2 + 2 * Real.pi * n ∈ Icc 0 (2 * Real.pi) := by
        change q.1.2 + 2 * Real.pi * ((-⌊q.1.2 / (2 * Real.pi)⌋ : ℤ) : ℝ) ∈ _
        push_cast
        constructor <;> linarith
      let q' : ↥(sheetDom (T i) R) := ⟨(q.1.1, q.1.2 + 2 * Real.pi * n), sheetDom_period q.2 n⟩
      have m : q' ∈ K i := ⟨qt, b⟩
      exact ⟨.inr ⟨i, q'⟩, .inr (mem_iUnion.mpr ⟨i, q', m, rfl⟩), rel_sheet.mpr ⟨rfl, n, rfl⟩⟩

/-- **The map is proper.** -/
theorem proper [Finite EH] [Finite I] (x : ExteriorAmbient) : ∃ C : Set (Piece T SH R), IsCompact C ∧ ∀ᶠ y in 𝓝[M] x, ∀ p, pieceMap G SH R p = y → ∃ p' ∈ C, pieceRel eH p p' := by
  obtain ⟨t, ht⟩ := h.proper (‖x‖ + 1)
  obtain ⟨C, cC, hC⟩ := compact_low (T := T) (SH := SH) (R := R) (eH := eH) t
  refine ⟨C, cC, ?_⟩
  filter_upwards [(continuous_norm.continuousAt.eventually (gt_mem_nhds (lt_add_one ‖x‖))).filter_mono nhdsWithin_le_nhds] with y hy p hp
  refine hC p ?_
  rcases p with a | ⟨i, q⟩
  · trivial
  · exact ht i q.1 q.2 (by change ‖pieceMap G SH R (.inr ⟨i, q⟩)‖ ≤ _; rw [hp]; exact hy.le)

/-- **There is a simple point**, if the sheets are injective up to the period near infinity. -/
theorem exists_simple [Finite EH] [Finite I] [Nonempty I] {t : ℝ} (tail : ∀ i i' (q q' : Pl), t < q.1 → t < q'.1 → q ∈ sheetDom (T i) R → q' ∈ sheetDom (T i') R → G.X i q = G.X i' q' → i = i' ∧ ∃ n : ℤ, q' = (q.1, q.2 + 2 * Real.pi * n)) :
    ∃ p₀ : Piece T SH R, ∀ p, pieceMap G SH R p = pieceMap G SH R p₀ → pieceRel eH p₀ p := by
  obtain ⟨C, cC, hC⟩ := compact_low (T := T) (SH := SH) (R := R) (eH := eH) t
  obtain ⟨B, hB⟩ := (cC.image (cont h)).isBounded.exists_norm_le
  obtain ⟨t', ht'⟩ := h.proper B
  let i : I := Classical.arbitrary I
  have ev : ∀ᶠ s : ℝ in atTop, ((s, 0) : Pl) ∈ sheetDom (T i) R := by
    have e2 : ∀ᶠ s : ℝ in atTop, ∀ j, sheetHole R (T i).tF j ≤ holeDist (sheetTau (T i).tF j) (mixAngle (T i).θF (T i).θH j) (s, 0) := by
      refine eventually_all.mpr fun j => ?_
      filter_upwards [eventually_ge_atTop (sheetTau (T i).tF j + sheetHole R (T i).tF j)] with s hs
      have k : s - sheetTau (T i).tF j ≤ holeDist (sheetTau (T i).tF j) (mixAngle (T i).θF (T i).θH j) (s, 0) := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
      linarith
    filter_upwards [eventually_ge_atTop (filledDoublingA (T i).d), e2] with s h1 h2 using ⟨h1, h2⟩
  obtain ⟨s, hs, s1, s2⟩ := (ev.and ((eventually_gt_atTop t).and (eventually_gt_atTop t'))).exists
  have big : B < ‖G.X i (s, 0)‖ := by
    by_contra no
    exact absurd (ht' i _ hs (not_lt.mp no)) (not_le.mpr s2)
  refine ⟨.inr ⟨i, ⟨_, hs⟩⟩, fun p hp => ?_⟩
  by_cases low : Sum.elim (fun _ => True) (fun a => a.2.1.1 ≤ t) p
  · exfalso
    obtain ⟨p', c, r⟩ := hC p low
    have k := hB _ ⟨p', c, rfl⟩
    rw [← resp h r, hp] at k
    exact absurd k (not_le.mpr big)
  · rcases p with a | ⟨i', q⟩
    · exact absurd trivial low
    · obtain ⟨e, n, hn⟩ := tail i i' (s, 0) q.1 s1 (not_le.mp low) hs q.2 hp.symm
      exact rel_sheet.mpr ⟨e, n, hn⟩

/-- **The pieces have all local properties of the covering argument.** -/
theorem isPieceCover [Finite EH] [Finite I] : IsPieceCover M (pieceMap G SH R) (pieceRel eH) where
  equiv := pieceRel_equivalence eH
  resp _ _ r := resp h r
  into := into h
  cont := cont h
  isOpen := isOpen h
  inj := inj h
  sep := sep h
  proper x _ := proper h x

/-- **The pieces cover the connected surface once**, if one point is simple. -/
theorem single [Finite EH] [Finite I] (hM : IsPreconnected M) {p₀ : Piece T SH R} (one : ∀ p, pieceMap G SH R p = pieceMap G SH R p₀ → pieceRel eH p₀ p) :
    (∀ X ∈ M, ∃ p, pieceMap G SH R p = X) ∧ ∀ a b, pieceMap G SH R a = pieceMap G SH R b → pieceRel eH a b := (isPieceCover h).single hM one
end Atlas


end Steklov.Realization.Nonlinear
