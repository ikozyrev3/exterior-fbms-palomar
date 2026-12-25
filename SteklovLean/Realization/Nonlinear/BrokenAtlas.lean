module

public import SteklovLean.Realization.Nonlinear.CutMatch
public import SteklovLean.Realization.Nonlinear.SurfaceAtlas

@[expose] public section

/-! **The pieces of a surface without full bridges and their identification at the cuts.** `Piece` is the disjoint union of the closed half necks and of the closed sheets outside the cuts. A point of a piece away from the waist `σ = 0` has a key:
the sheet, the point of the sheet (for a neck the point of its cut with the same `φ`) and the distance to the cut. Two points are identified if they are equal or have the same key. -/
noncomputable section
open scoped NNReal ContDiff Topology
open Set Filter Function
namespace Steklov.Realization.Nonlinear
open Analytic Holder Neck Collar Jets
open SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
local instance localInstance_b992f1f9_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ
variable {EF EH I : Type} {T : I → ReferenceSheet}

/-- The closed sheet outside the cuts. -/
def sheetDom (T : ReferenceSheet) (R : ℝ) : Set Pl := {q | filledDoublingA T.d ≤ q.1 ∧ ∀ j, sheetHole R T.tF j ≤ holeDist (sheetTau T.tF j) (mixAngle T.θF T.θH j) q}

/-- The disjoint union of the pieces. -/
abbrev Piece (T : I → ReferenceSheet) (SH : EH → ℝ) (R : ℝ) : Type := (Σ e : EH, ↥(halfBox (SH e))) ⊕ (Σ i : I, ↥(sheetDom (T i) R))

variable {SH : EH → ℝ} {R : ℝ}

/-- The map of the pieces to the surface. -/
def pieceMap (G : SurfaceCharts EF EH I T) (SH : EH → ℝ) (R : ℝ) : Piece T SH R → ExteriorAmbient := Sum.elim (fun p => G.qH p.1 (G.YH p.1 p.2.1)) fun p => G.X p.1 p.2.1

/-- The cut of the sheet at the end `b` of the neck `e`. -/
def cutOf (T : I → ReferenceSheet) (R : ℝ) (eH : EH × Bool ≃ Σ i, Fin (T i).β) (p : EH × Bool) (x : Pl) : Pl := cutPoint (filledDoublingC (T (eH p).1).d) ((T (eH p).1).θH (eH p).2) R x

/-- The key of a point: sheet, point of the sheet, distance to the cut. -/
def pieceKey (eH : EH × Bool ≃ Σ i, Fin (T i).β) : Piece T SH R → I × ℝ × AddCircle (2 * Real.pi) × ℝ :=
  Sum.elim (fun p => ((eH (p.1, decide (0 < p.2.1.1))).1, (cutOf T R eH (p.1, decide (0 < p.2.1.1)) (0, p.2.1.2)).1, ((cutOf T R eH (p.1, decide (0 < p.2.1.1)) (0, p.2.1.2)).2 : AddCircle (2 * Real.pi)), |p.2.1.1| - SH p.1))
    fun p => (p.1, p.2.1.1, (p.2.1.2 : AddCircle (2 * Real.pi)), 0)

/-- Away from the waists. -/
def offWaist : Set (Piece T SH R) := {p | Sum.elim (fun p => p.2.1.1 ≠ 0) (fun _ => True) p}

/-- The identification of the pieces along the cuts and by the period of the sheets. -/
def pieceRel (eH : EH × Bool ≃ Σ i, Fin (T i).β) (p q : Piece T SH R) : Prop := p = q ∨ (p ∈ offWaist ∧ q ∈ offWaist ∧ pieceKey eH p = pieceKey eH q)

theorem pieceRel_equivalence (eH : EH × Bool ≃ Σ i, Fin (T i).β) : Equivalence (pieceRel (SH := SH) (R := R) eH) where
  refl _ := .inl rfl
  symm := by
    rintro p q (rfl | ⟨a, b, c⟩)
    · exact .inl rfl
    · exact .inr ⟨b, a, c.symm⟩
  trans := by
    rintro p q r (rfl | ⟨a, b, c⟩) (rfl | ⟨a', b', c'⟩)
    · exact .inl rfl
    · exact .inr ⟨a', b', c'⟩
    · exact .inr ⟨a, b, c⟩
    · exact .inr ⟨a, b', c.trans c'⟩

/-- **The facts about the charts** used for the covering: they are charts with edge of the exterior surface `M`, which has charts at all points; the edges are on the sphere; the centres are separated; neck and sheet match at every cut; the sheets are
periodic and go to infinity at their ends. -/
structure _root_.Steklov.Realization.Analytic.SurfaceCharts.IsBrokenAtlas (G : SurfaceCharts EF EH I T) (SF : EF → ℝ) (SH : EH → ℝ) (R m : ℝ) (M : Set ExteriorAmbient) (eH : EH × Bool ≃ Σ i, Fin (T i).β) : Prop where
  noFull : ∀ i, IsEmpty (Fin (T i).γ)
  charts : G.AreEdgeCharts SF SH R m M
  edges : G.HasSphereEdges R
  pos : 0 < m
  waist : ∀ e, 0 < G.aH e
  length : ∀ e, 0 < SH e
  radius : 0 < R
  exterior : ∀ X ∈ M, 1 ≤ ‖X‖
  hasCharts : HasCharts M
  narrow : ∀ i, 37 / 20 * R ≤ filledDoublingC (T i).d * Real.pi
  apart : ∀ i, CentresApart R (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) fun j => filledDoublingScale (T i).d (sheetTau (T i).tF j)
  cut : ∀ p : EH × Bool, CutMatch (fun x => G.qH p.1 (G.YH p.1 x)) (G.X (eH p).1) (cutOf T R eH p) (endSign p.2) (SH p.1)
  periodic : ∀ i (a b : ℝ), G.X i (a, b + 2 * Real.pi) = G.X i (a, b)
  proper : ∀ r : ℝ, ∃ t : ℝ, ∀ i, ∀ q ∈ sheetDom (T i) R, ‖G.X i q‖ ≤ r → q.1 ≤ t

section keys
variable {eH : EH × Bool ≃ Σ i, Fin (T i).β}

theorem doublingC_pos (T : ReferenceSheet) : 0 < filledDoublingC T.d := filledDoublingScale_side T.pole.le T.le_half ▸ filledDoublingScale_pos_all T.pole.le T.le_half _

/-- The flat coordinate of a point of a cut. -/
theorem centreCoord_cutOf (hR : 0 < R) (nar : ∀ i, 37 / 20 * R ≤ filledDoublingC (T i).d * Real.pi) (p : EH × Bool) {x : Pl} (hx : Real.exp x.1 < 37 / 20) :
    centreCoord (sheetTau (T (eH p).1).tF (.inr (eH p).2)) (mixAngle (T (eH p).1).θF (T (eH p).1).θH (.inr (eH p).2)) (filledDoublingScale (T (eH p).1).d (sheetTau (T (eH p).1).tF (.inr (eH p).2))) (cutOf T R eH p x) = polarPoint R x := by
  change centreCoord (Real.artanh (filledDoublingC (T (eH p).1).d)) ((T (eH p).1).θH (eH p).2) (filledDoublingScale (T (eH p).1).d (filledDoublingA (T (eH p).1).d)) _ = _
  rw [filledDoublingScale_side (T (eH p).1).pole.le (T (eH p).1).le_half]
  exact centreCoord_cutPoint (doublingC_pos _) hR _ (by nlinarith [nar (eH p).1])

theorem centreCoord_period (t θ l a b : ℝ) (n : ℤ) : centreCoord t θ l (a, b + 2 * Real.pi * n) = centreCoord t θ l (a, b) := by
  refine Complex.ext rfl ?_
  change l * wrap (b + 2 * Real.pi * n - θ) = l * wrap (b - θ)
  rw [show b + 2 * Real.pi * n - θ = b - θ + 2 * Real.pi * n by ring, wrap_add_int]

theorem holeDist_period (t θ a b : ℝ) (n : ℤ) : holeDist t θ (a, b + 2 * Real.pi * n) = holeDist t θ (a, b) := by
  unfold holeDist
  change √((a - t) ^ 2 + wrap (b + 2 * Real.pi * n - θ) ^ 2) = √((a - t) ^ 2 + wrap (b - θ) ^ 2)
  rw [show b + 2 * Real.pi * n - θ = b - θ + 2 * Real.pi * n by ring, wrap_add_int]

theorem sheetDom_period {T : ReferenceSheet} {a b : ℝ} (h : (a, b) ∈ sheetDom T R) (n : ℤ) : (a, b + 2 * Real.pi * n) ∈ sheetDom T R := ⟨h.1, fun j => by rw [holeDist_period]; exact h.2 j⟩

theorem coe_eq_iff_period {a b : ℝ} : (a : AddCircle (2 * Real.pi)) = b ↔ ∃ n : ℤ, b = a + 2 * Real.pi * n := by
  have h : (a : AddCircle (2 * Real.pi)) = b ↔ ((b - a : ℝ) : AddCircle (2 * Real.pi)) = 0 := by rw [AddCircle.coe_sub, sub_eq_zero, eq_comm]
  rw [h, AddCircle.coe_eq_zero_iff]
  refine exists_congr fun n => ?_
  rw [zsmul_eq_mul]
  constructor <;> intro k <;> linarith

/-- On one sheet the cuts are disjoint and simple. -/
theorem cut_simple {T : ReferenceSheet} (hR : 0 < R) (nar : 37 / 20 * R ≤ filledDoublingC T.d * Real.pi) (apart : CentresApart R (sheetTau T.tF) (mixAngle T.θF T.θH) fun j => filledDoublingScale T.d (sheetTau T.tF j)) {j j' : Fin T.β} {φ φ' : ℝ}
    (h : |φ| ≤ Real.pi / 2) (h' : |φ'| ≤ Real.pi / 2) (e1 : (cutPoint (filledDoublingC T.d) (T.θH j) R (0, φ)).1 = (cutPoint (filledDoublingC T.d) (T.θH j') R (0, φ')).1)
    (e2 : ((cutPoint (filledDoublingC T.d) (T.θH j) R (0, φ)).2 : AddCircle (2 * Real.pi)) = (cutPoint (filledDoublingC T.d) (T.θH j') R (0, φ')).2) : j = j' ∧ φ = φ' := by
  have cc (k : Fin T.β) (ψ : ℝ) : centreCoord (sheetTau T.tF (.inr k)) (mixAngle T.θF T.θH (.inr k)) (filledDoublingScale T.d (sheetTau T.tF (.inr k))) (cutPoint (filledDoublingC T.d) (T.θH k) R (0, ψ)) = polarPoint R (0, ψ) := by
    change centreCoord (Real.artanh (filledDoublingC T.d)) (T.θH k) (filledDoublingScale T.d (filledDoublingA T.d)) _ = _
    rw [filledDoublingScale_side T.pole.le T.le_half]
    exact centreCoord_cutPoint (doublingC_pos _) hR _ (by simp; nlinarith)
  obtain ⟨n, hn⟩ := coe_eq_iff_period.mp e2
  have eq : cutPoint (filledDoublingC T.d) (T.θH j') R (0, φ') = ((cutPoint (filledDoublingC T.d) (T.θH j) R (0, φ)).1, (cutPoint (filledDoublingC T.d) (T.θH j) R (0, φ)).2 + 2 * Real.pi * n) := Prod.ext e1.symm hn
  have c1 := cc j φ
  have c2 := cc j' φ'
  rw [eq, centreCoord_period] at c2
  have nr (ψ : ℝ) : ‖polarPoint R (0, ψ)‖ = R := by rw [norm_polarPoint hR]; simp
  have hj : j = j' := by
    by_contra ne
    have k := (apart (cutPoint (filledDoublingC T.d) (T.θH j) R (0, φ)) (.inr j) (.inr j') (fun q => ne (Sum.inr_injective q)) (by rw [c1, nr]; linarith)).1
    change _ ≤ ‖centreCoord _ _ _ ((cutPoint (filledDoublingC T.d) (T.θH j) R (0, φ)).1, (cutPoint (filledDoublingC T.d) (T.θH j) R (0, φ)).2)‖ at k
    rw [c2, nr] at k
    linarith
  subst hj
  refine ⟨rfl, ?_⟩
  have k := congrArg Complex.im (c1.symm.trans c2)
  rw [polar_ring, polar_ring] at k
  exact Real.injOn_sin (abs_le.mp h) (abs_le.mp h') (mul_left_cancel₀ hR.ne' k)

variable {G : SurfaceCharts EF EH I T} {SF : EF → ℝ} {m : ℝ} {M : Set ExteriorAmbient}

/-- The cut determines the end of the neck and the angle. -/
theorem cutOf_injective (hR : 0 < R) (nar : ∀ i, 37 / 20 * R ≤ filledDoublingC (T i).d * Real.pi) (apart : ∀ i, CentresApart R (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) fun j => filledDoublingScale (T i).d (sheetTau (T i).tF j))
    {p p' : EH × Bool} {φ φ' : ℝ} (h : |φ| ≤ Real.pi / 2) (h' : |φ'| ≤ Real.pi / 2) (e0 : (eH p).1 = (eH p').1) (e1 : (cutOf T R eH p (0, φ)).1 = (cutOf T R eH p' (0, φ')).1)
    (e2 : ((cutOf T R eH p (0, φ)).2 : AddCircle (2 * Real.pi)) = (cutOf T R eH p' (0, φ')).2) : p = p' ∧ φ = φ' := by
  unfold cutOf at e1 e2
  have key (a a' : Σ i, Fin (T i).β) (e0 : a.1 = a'.1) (e1 : (cutPoint (filledDoublingC (T a.1).d) ((T a.1).θH a.2) R (0, φ)).1 = (cutPoint (filledDoublingC (T a'.1).d) ((T a'.1).θH a'.2) R (0, φ')).1)
      (e2 : ((cutPoint (filledDoublingC (T a.1).d) ((T a.1).θH a.2) R (0, φ)).2 : AddCircle (2 * Real.pi)) = (cutPoint (filledDoublingC (T a'.1).d) ((T a'.1).θH a'.2) R (0, φ')).2) : a = a' ∧ φ = φ' := by
    obtain ⟨i, j⟩ := a
    obtain ⟨i', j'⟩ := a'
    dsimp only at e0
    subst e0
    obtain ⟨k1, k2⟩ := cut_simple hR (nar i) (apart i) h h' e1 e2
    exact ⟨congrArg (Sigma.mk i) k1, k2⟩
  obtain ⟨k1, k2⟩ := key _ _ e0 e1 e2
  exact ⟨eH.injective k1, k2⟩

theorem sign_of_abs {t S : ℝ} (h : |t| = S) (hS : 0 < S) : t = endSign (decide (0 < t)) * S := by
  rcases lt_trichotomy t 0 with k | k | k
  · rw [abs_of_neg k] at h
    simp [endSign, not_lt.mpr k.le, ← h]
  · rw [k, abs_zero] at h; linarith
  · rw [abs_of_pos k] at h
    rw [decide_eq_true k, h]
    simp [endSign]

theorem decide_endSign {S : ℝ} (hS : 0 < S) (b : Bool) : decide (0 < endSign b * S) = b := by cases b <;> simp [endSign, hS, hS.le]

/-- Points of necks are identified only with themselves. -/
theorem rel_neck (h : G.IsBrokenAtlas SF SH R m M eH) {a b : Σ e : EH, ↥(halfBox (SH e))} (r : pieceRel (T := T) (R := R) eH (.inl a) (.inl b)) : a = b := by
  rcases r with r | ⟨w1, w2, r⟩
  · exact Sum.inl_injective r
  obtain ⟨e, x, hx⟩ := a
  obtain ⟨e', x', hx'⟩ := b
  change x.1 ≠ 0 at w1
  change x'.1 ≠ 0 at w2
  simp only [pieceKey, Sum.elim_inl, Prod.mk.injEq] at r
  obtain ⟨r0, r1, r2, r3⟩ := r
  obtain ⟨k1, k2⟩ := cutOf_injective h.radius h.narrow h.apart hx.2 hx'.2 r0 r1 r2
  obtain ⟨k3, k4⟩ := Prod.mk.inj k1
  subst k3
  have ab : |x.1| = |x'.1| := by linarith
  have : x.1 = x'.1 := by
    rcases w1.lt_or_gt with s | s <;> rcases w2.lt_or_gt with s' | s'
    · rw [abs_of_neg s, abs_of_neg s'] at ab; linarith
    · simp [not_lt.mpr s.le, s'] at k4
    · simp [not_lt.mpr s'.le, s] at k4
    · rwa [abs_of_pos s, abs_of_pos s'] at ab
  have : x = x' := Prod.ext this k2
  subst this
  rfl

/-- A neck point is identified with the points of its cut only if it is an end point. -/
theorem rel_neck_sheet (hS : ∀ e, 0 < SH e) {e : EH} {x : ↥(halfBox (SH e))} {b : Σ i : I, ↥(sheetDom (T i) R)} (r : pieceRel eH (.inl ⟨e, x⟩) (.inr b)) :
    ∃ s : Bool, x.1 = (endSign s * SH e, x.1.2) ∧ (eH (e, s)).1 = b.1 ∧ ∃ n : ℤ, b.2.1 = ((cutOf T R eH (e, s) (0, x.1.2)).1, (cutOf T R eH (e, s) (0, x.1.2)).2 + 2 * Real.pi * n) := by
  rcases r with r | ⟨-, -, r⟩
  · exact absurd r Sum.inl_ne_inr
  simp only [pieceKey, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at r
  obtain ⟨r0, r1, r2, r3⟩ := r
  obtain ⟨n, hn⟩ := coe_eq_iff_period.mp r2
  exact ⟨_, Prod.ext (sign_of_abs (by linarith) (hS e)) rfl, r0, n, Prod.ext r1.symm hn⟩

theorem rel_cut (hS : ∀ e, 0 < SH e) (p : EH × Bool) {φ : ℝ} (hx : ((endSign p.2 * SH p.1, φ) : Pl) ∈ halfBox (SH p.1)) (n : ℤ) (hq : ((cutOf T R eH p (0, φ)).1, (cutOf T R eH p (0, φ)).2 + 2 * Real.pi * n) ∈ sheetDom (T (eH p).1) R) :
    pieceRel (R := R) eH (.inl ⟨p.1, ⟨_, hx⟩⟩) (.inr ⟨(eH p).1, ⟨_, hq⟩⟩) := by
  have ne : endSign p.2 * SH p.1 ≠ 0 := mul_ne_zero (by cases p.2 <;> simp [endSign]) (hS p.1).ne'
  have ab : |endSign p.2 * SH p.1| = SH p.1 := by rw [abs_mul, abs_of_pos (hS _)]; cases p.2 <;> simp [endSign]
  refine .inr ⟨ne, trivial, ?_⟩
  simp only [pieceKey, Sum.elim_inl, Sum.elim_inr, decide_endSign (hS p.1), ab, sub_self]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
  exact coe_eq_iff_period.mpr ⟨n, rfl⟩

/-- Points of sheets are identified by the period. -/
theorem rel_sheet {i i' : I} {q : ↥(sheetDom (T i) R)} {q' : ↥(sheetDom (T i') R)} : pieceRel (SH := SH) eH (.inr ⟨i, q⟩) (.inr ⟨i', q'⟩) ↔ i = i' ∧ ∃ n : ℤ, q'.1 = (q.1.1, q.1.2 + 2 * Real.pi * n) := by
  constructor
  · rintro (r | ⟨-, -, r⟩)
    · obtain ⟨r1, r2⟩ := Sigma.mk.inj (Sum.inr_injective r)
      subst r1
      refine ⟨rfl, 0, ?_⟩
      rw [← eq_of_heq r2]
      simp
    · simp only [pieceKey, Sum.elim_inr, Prod.mk.injEq] at r
      obtain ⟨n, hn⟩ := coe_eq_iff_period.mp r.2.2.1
      exact ⟨r.1, n, Prod.ext r.2.1.symm hn⟩
  · rintro ⟨rfl, n, hn⟩
    refine .inr ⟨trivial, trivial, Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))⟩
    · exact (congrArg Prod.fst hn).symm
    · exact coe_eq_iff_period.mpr ⟨n, congrArg Prod.snd hn⟩

/-- A point of the closed sheet on the circle around a half centre is a point of the cut. -/
theorem sheet_on_cut {T : ReferenceSheet} (hR : 0 < R) {q : Pl} (hq : q ∈ sheetDom T R) {j : Fin T.β} (e : holeDist (sheetTau T.tF (.inr j)) (mixAngle T.θF T.θH (.inr j)) q = sheetHole R T.tF (.inr j)) :
    ∃ (φ : ℝ) (n : ℤ), |φ| ≤ Real.pi / 2 ∧ q = ((cutPoint (filledDoublingC T.d) (T.θH j) R (0, φ)).1, (cutPoint (filledDoublingC T.d) (T.θH j) R (0, φ)).2 + 2 * Real.pi * n) := by
  have hc := doublingC_pos T
  have sc := filledDoublingScale_side T.pole.le T.le_half
  let y := centreCoord (filledDoublingA T.d) (T.θH j) (filledDoublingC T.d) q
  have ny : ‖y‖ = R := by
    change ‖centreCoord _ _ _ q‖ = R
    rw [norm_centreCoord hc]
    change holeDist (filledDoublingA T.d) (T.θH j) q = R / filledDoublingScale T.d (filledDoublingA T.d) at e
    rw [e, sc]; field_simp
  have re : 0 ≤ y.re := mul_nonneg hc.le (sub_nonneg.mpr hq.1)
  have pol : polarPoint R (0, Complex.arg y) = y := by
    rw [polar_ring]
    refine Complex.ext ?_ ?_
    · change R * Real.cos _ = _; rw [← ny]; exact Complex.norm_mul_cos_arg y
    · change R * Real.sin _ = _; rw [← ny]; exact Complex.norm_mul_sin_arg y
  have mk := centreMark_centreCoord hc (filledDoublingA T.d) (T.θH j) q
  refine ⟨Complex.arg y, round ((q.2 - T.θH j) / (2 * Real.pi)), Complex.abs_arg_le_pi_div_two_iff.mpr re, ?_⟩
  have cp : cutPoint (filledDoublingC T.d) (T.θH j) R (0, Complex.arg y) = centreMark (filledDoublingA T.d) (T.θH j) (filledDoublingC T.d) y := by
    change Analytic.Collar.markPoint _ _ (polarPoint R (0, Complex.arg y)) = _
    rw [pol]; rfl
  rw [cp, mk]
  refine Prod.ext rfl ?_
  change q.2 = q.2 - 2 * Real.pi * _ + 2 * Real.pi * _
  ring

end keys
end Steklov.Realization.Nonlinear
