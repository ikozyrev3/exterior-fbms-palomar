module

public import SteklovLean.Realization.Finite.ArticleJoinedCircles
public import SteklovLean.Realization.Finite.ArticleStackingRetention
public import SteklovLean.Realization.Finite.ArticleStackingRimArcs

@[expose] public section

/-! The rims above the third sheet form one embedded arc.

From the third interface on there is a single half bridge at each interface.
The edges of these bridges together with the rims of all later sheets are
one arc, so the later sheets do not change the number of boundary cycles. -/
noncomputable section
open Set Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite

/-- Rim curves `g k` on the retained angles and the edge arcs `E i j side` of
the half bridges, which join the window exits on sheets `i` and `i+1`. -/
structure stackRimData (ell : ℕ) (n : ℕ → ℕ) (a : (i : ℕ) → Fin (n i) → Real.Angle)
    (R : ℕ → Set Real.Angle) (σ δ : Bool → (i : ℕ) → Fin (n i) → ℝ) (η d : ℝ)
    (g : ℕ → Real.Angle → ExteriorAmbient) (E : (i : ℕ) → Fin (n i) → Bool → Set ExteriorAmbient) :
    Prop extends stackRimWindows ell n a R σ δ η d where
  cont : ∀ k ∈ Finset.Icc 1 ell, ContinuousOn (g k) (R k)
  inj : ∀ k ∈ Finset.Icc 1 ell, ∀ l ∈ Finset.Icc 1 ell, ∀ φ ∈ R k, ∀ ψ ∈ R l,
    g k φ = g l ψ → k = l ∧ φ = ψ
  edge : ∀ i, 0 < i → i < ell → ∀ j side, ∃ h : Icc (0:ℝ) 1 ≃ₜ E i j side,
    (h ⟨0,by simp⟩ : ExteriorAmbient) =
      g i (a i j + ((if side then δ false i j else σ false i j : ℝ) : Real.Angle)) ∧
    (h ⟨1,by simp⟩ : ExteriorAmbient) =
      g (i+1) (a i j + ((if side then δ true i j else σ true i j : ℝ) : Real.Angle))
  disj : ∀ i, 0 < i → i < ell → ∀ i', 0 < i' → i' < ell → ∀ j j' side side',
    (⟨i,j,side⟩ : Σ i, Fin (n i) × Bool) ≠ ⟨i',j',side'⟩ → Disjoint (E i j side) (E i' j' side')
  meet : ∀ i, 0 < i → i < ell → ∀ j side, ∀ k ∈ Finset.Icc 1 ell, ∀ φ ∈ R k,
    g k φ ∈ E i j side →
      (k = i ∧ φ = a i j + ((if side then δ false i j else σ false i j : ℝ) : Real.Angle)) ∨
      (k = i+1 ∧ φ = a i j + ((if side then δ true i j else σ true i j : ℝ) : Real.Angle))

/-- Edges at the interfaces `≥ i` and rims of the sheets above `i`. -/
def rimTail (ell : ℕ) {n : ℕ → ℕ} (R : ℕ → Set Real.Angle) (g : ℕ → Real.Angle → ExteriorAmbient)
    (E : (i : ℕ) → Fin (n i) → Bool → Set ExteriorAmbient) (i : ℕ) : Set ExteriorAmbient :=
  {X | (∃ i', i ≤ i' ∧ i' < ell ∧ ∃ j side, X ∈ E i' j side) ∨
    ∃ k, i < k ∧ k ≤ ell ∧ X ∈ g k '' R k}

/-- Lifts of distant angles are distant, also from a nearby window end. -/
theorem lift_far {θ θ' : Real.Angle} {η d c lo : ℝ} (hc : (c : Real.Angle) = θ')
    (hd : d < dist θ' θ) (h : 2*η ≤ d) (hl : |lo - c| ≤ η) (x : ℝ) (hx : (x : Real.Angle) = θ) :
    η < |x - lo| := by
  have b : ‖((c - x : ℝ) : Real.Angle)‖ ≤ |c - x| := QuotientAddGroup.norm_mk_le_norm
  rw [Real.Angle.coe_sub,hc,hx,← dist_eq_norm] at b
  have := abs_sub_le c lo x
  rw [abs_sub_comm c lo,abs_sub_comm lo x] at this
  linarith

/-- The angles off one window form a closed arc. -/
theorem off_window_arc {x s t η : ℝ} (hs : s ∈ Ico (-η) 0) (ht : t ∈ Ioc 0 η) (hη : η ≤ 1)
    (φ : Real.Angle) : (φ - (x : Real.Angle)).toReal ∉ Ioo s t ↔
      φ ∈ (fun y : ℝ => (y : Real.Angle)) '' Icc (x+t) (x+s+2*Real.pi) := by
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := exists_lift_Ioc (x+s) φ
    refine ⟨y,⟨?_,hy.2⟩,rfl⟩
    by_contra! hn
    apply h
    rw [← Real.Angle.coe_sub,angle_small_toReal
      (abs_le.mpr ⟨by linarith [hs.1,hy.1],by linarith [ht.2]⟩)]
    exact ⟨by linarith [hy.1],by linarith⟩
  · rintro ⟨y,hy,rfl⟩ hw
    let r := ((y : Real.Angle) - (x : Real.Angle)).toReal
    have h1 : s < r := hw.1
    have h2 : r < t := hw.2
    have e : ((x + r : ℝ) : Real.Angle) = (y : Real.Angle) := by
      rw [Real.Angle.coe_add,Real.Angle.coe_toReal]
      abel
    have := no_turn (lo := x+s) (hi := x+s+2*Real.pi) (by linarith)
      ⟨by linarith,by linarith [ht.2,hs.1,Real.pi_gt_three]⟩
      ⟨by linarith [hy.1,hs.2,ht.1],hy.2⟩ e
    linarith [hy.1]

theorem coe_injOn {lo hi : ℝ} (hper : hi - lo < 2*Real.pi) :
    InjOn (fun y : ℝ => (y : Real.Angle)) (Icc lo hi) := by
  intro x hx y hy e
  let c := (2*Real.pi - (hi-lo))/2
  have hc : 0 < c := by unfold c; linarith
  exact no_turn (lo := lo-c) (hi := hi+c) (by unfold c; linarith)
    ⟨by linarith [hx.1],by linarith [hx.2]⟩ ⟨by linarith [hy.1],by linarith [hy.2]⟩ e

/-- An angular interval shorter than a full turn gives an arc of the rim. -/
theorem coeArc {X : Type} [TopologicalSpace X] {g : Real.Angle → X} {lo hi : ℝ} (hl : lo < hi)
    (hper : hi - lo < 2*Real.pi) (hc : ContinuousOn g ((fun y : ℝ => (y : Real.Angle)) '' Icc lo hi))
    (hi' : InjOn g ((fun y : ℝ => (y : Real.Angle)) '' Icc lo hi)) :
    simpleArc (g '' ((fun y : ℝ => (y : Real.Angle)) '' Icc lo hi)) (g (lo : Real.Angle))
      (g (hi : Real.Angle)) := by
  rw [image_image]
  exact simpleArc_image (f := fun y : ℝ => g (y : Real.Angle)) hl
    (hc.comp Real.Angle.continuous_coe.continuousOn (mapsTo_image _ _))
    (hi'.comp (coe_injOn hper) (mapsTo_image _ _))

/-- An arc with one hole, completed by an arc between the ends of the hole. -/
theorem holedArc_arc {X : Type} [TopologicalSpace X] {g : Real.Angle → X} {T : Set X}
    {θ : Real.Angle} {lo hi s t η : ℝ} (hper : hi - lo < 2*Real.pi)
    (hs : s ∈ Ico (-η) 0) (ht : t ∈ Ioc 0 η)
    (hlo : ∀ x : ℝ, (x : Real.Angle) = θ → η < |x - lo|)
    (hhi : ∀ x : ℝ, (x : Real.Angle) = θ → η < |x - hi|)
    (hg : ContinuousOn g (holedArc θ lo hi s t)) (hinj : InjOn g (holedArc θ lo hi s t))
    (hT : simpleArc T (g (θ + (s : Real.Angle))) (g (θ + (t : Real.Angle))))
    (meet : ∀ φ ∈ holedArc θ lo hi s t, g φ ∈ T →
      φ = θ + (s : Real.Angle) ∨ φ = θ + (t : Real.Angle))
    (hθ : θ ∈ (fun x : ℝ => (x : Real.Angle)) '' Icc lo hi) :
    simpleArc (g '' holedArc θ lo hi s t ∪ T) (g (lo : Real.Angle)) (g (hi : Real.Angle)) := by
  obtain ⟨x,ex,h1,h2,eq⟩ := hole_position hper.le hs ht hlo hhi hθ
  have e1 : θ + (s : Real.Angle) = ((x+s : ℝ) : Real.Angle) := by rw [Real.Angle.coe_add,ex]
  have e2 : θ + (t : Real.Angle) = ((x+t : ℝ) : Real.Angle) := by rw [Real.Angle.coe_add,ex]
  rw [eq] at hg hinj meet ⊢
  rw [e1,e2] at hT meet
  let U := Icc lo (x+s) ∪ Icc (x+t) hi
  have sub : U ⊆ Icc lo hi := by
    rintro y (hy|hy)
    · exact ⟨hy.1,by linarith [hy.2,hs.2,ht.1,ht.2]⟩
    · exact ⟨by linarith [hy.1,hs.1,hs.2,ht.1],hy.2⟩
  let f := fun y : ℝ => g (y : Real.Angle)
  have fc : ContinuousOn f U :=
    hg.comp Real.Angle.continuous_coe.continuousOn (mapsTo_image _ _)
  have ci := coe_injOn hper
  have fi : InjOn f U := hinj.comp (ci.mono sub) (mapsTo_image _ _)
  have mt (y) (hy : y ∈ U) (hY : f y ∈ T) : y = x+s ∨ y = x+t := by
    have u1 : x+s ∈ U := Or.inl ⟨by linarith [hs.1],le_rfl⟩
    have u2 : x+t ∈ U := Or.inr ⟨le_rfl,by linarith [ht.2]⟩
    rcases meet _ ⟨y,hy,rfl⟩ hY with e|e
    · exact Or.inl (ci (sub hy) (sub u1) e)
    · exact Or.inr (ci (sub hy) (sub u2) e)
  have l1 : lo < x+s := by linarith [hs.1]
  have l2 : x+t < hi := by linarith [ht.2]
  have st : x+s < x+t := by linarith [hs.2,ht.1]
  have a1 := simpleArc_image l1 (fc.mono subset_union_left) (fi.mono subset_union_left)
  have a2 := simpleArc_image l2 (fc.mono subset_union_right) (fi.mono subset_union_right)
  have r := (a1.join hT (fun e => by
      have := fi (Or.inl ⟨le_rfl,l1.le⟩) (Or.inr ⟨le_rfl,l2.le⟩) e
      linarith) (by
      rintro _ ⟨y,hy,rfl⟩ hY
      rcases mt y (Or.inl hy) hY with e|e
      · rw [e]
      · linarith [hy.2])).join a2 (fun e => by
      have := fi (Or.inl ⟨le_rfl,l1.le⟩) (Or.inr ⟨l2.le,le_rfl⟩) e
      linarith) (by
      rintro _ (⟨y,hy,rfl⟩|hY) ⟨z,hz,e⟩
      · have := fi (Or.inr hz) (Or.inl hy) e
        linarith [hz.1,hy.2]
      · rw [← e] at hY ⊢
        rcases mt z (Or.inr hz) hY with e|e
        · linarith [hz.1]
        · rw [e])
  convert r using 1
  rw [image_image,image_union,union_right_comm]

namespace stackRimData
variable {ell : ℕ} {n : ℕ → ℕ} {a : (i : ℕ) → Fin (n i) → Real.Angle}
  {R : ℕ → Set Real.Angle} {σ δ : Bool → (i : ℕ) → Fin (n i) → ℝ} {η d : ℝ}
  {g : ℕ → Real.Angle → ExteriorAmbient} {E : (i : ℕ) → Fin (n i) → Bool → Set ExteriorAmbient}
  (H : stackRimData ell n a R σ δ η d g E)
include H


theorem edge_arc {i : ℕ} (hi : 0 < i) (hi' : i < ell) (j : Fin (n i)) (side : Bool) :
    simpleArc (E i j side)
      (g i (a i j + ((if side then δ false i j else σ false i j : ℝ) : Real.Angle)))
      (g (i+1) (a i j + ((if side then δ true i j else σ true i j : ℝ) : Real.Angle))) := by
  obtain ⟨h,h0,h1⟩ := H.edge i hi hi' j side
  rw [← h0,← h1]
  exact simpleArc_of_homeomorph h

/-- A rim up to sheet `i` meets the tail above interface `i` only in the exits
on sheet `i`. -/
theorem rim_tail_meet {i k : ℕ} (hi : 0 < i) (hk : 0 < k) (hk' : k ≤ i) (hie : i ≤ ell)
    {φ : Real.Angle} (hφ : φ ∈ R k) (hX : g k φ ∈ rimTail ell R g E i) :
    k = i ∧ i < ell ∧ ∃ (j : Fin (n i)) (side : Bool),
      φ = a i j + ((if side then δ false i j else σ false i j : ℝ) : Real.Angle) := by
  have kk : k ∈ Finset.Icc 1 ell := Finset.mem_Icc.mpr ⟨hk,by omega⟩
  rcases hX with ⟨i',h1,h2,j,side,hX⟩|⟨k',h1,h2,ψ,hψ,e⟩
  · rcases H.meet i' (by omega) h2 j side k kk φ hφ hX with ⟨h3,h4⟩|⟨h3,_⟩
    · obtain rfl : i' = i := by omega
      exact ⟨h3,h2,j,side,h4⟩
    · omega
  · have := (H.inj k' (Finset.mem_Icc.mpr ⟨by omega,h2⟩) k kk ψ hψ φ hφ e).1
    omega

/-- An edge at interface `i` meets the rim and tail above it in one point. -/
theorem edge_tail_meet {i : ℕ} (hi : 0 < i) (hi' : i < ell) (j : Fin (n i)) (side : Bool)
    {X : ExteriorAmbient} (hX : X ∈ E i j side)
    (hQ : X ∈ g (i+1) '' R (i+1) ∪ rimTail ell R g E (i+1)) :
    X = g (i+1) (a i j + ((if side then δ true i j else σ true i j : ℝ) : Real.Angle)) := by
  rcases hQ with ⟨φ,hφ,rfl⟩|⟨i',h1,h2,j',side',hY⟩|⟨k,h1,h2,φ,hφ,rfl⟩
  · rcases H.meet i hi hi' j side (i+1) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩) φ hφ hX with
      ⟨h,_⟩|⟨_,h⟩
    · omega
    · rw [h]
  · exact (disjoint_left.mp (H.disj i hi hi' i' (by omega) h2 j j' side side' (fun h => by
      have := congrArg Sigma.fst h
      simp only at this
      omega)) hX hY).elim
  · rcases H.meet i hi hi' j side k (Finset.mem_Icc.mpr ⟨by omega,h2⟩) φ hφ hX with
      ⟨h,_⟩|⟨h,_⟩ <;> omega

/-- The rim of the sheet above a single bridge, with the tail above it, is an
arc between the two exits of this bridge. -/
theorem rim_with_tail
    (one : ∀ i, 3 ≤ i → i < ell → Nonempty (Fin (n i)) ∧ ∀ j j' : Fin (n i), j = j')
    {i : ℕ} (hi : 3 ≤ i) (hi' : i < ell) (j0 : Fin (n i))
    (ih : i+1 < ell → ∀ j, simpleArc (rimTail ell R g E (i+1))
      (g (i+1) (a (i+1) j + (σ false (i+1) j : Real.Angle)))
      (g (i+1) (a (i+1) j + (δ false (i+1) j : Real.Angle)))) :
    simpleArc (g (i+1) '' R (i+1) ∪ rimTail ell R g E (i+1))
      (g (i+1) (a i j0 + (δ true i j0 : Real.Angle)))
      (g (i+1) (a i j0 + (σ true i j0 : Real.Angle))) := by
  obtain ⟨_,uniq⟩ := one i hi hi'
  have p : 0 < i := by omega
  obtain ⟨hs,ht⟩ := H.window true i p hi' j0
  obtain ⟨small,d1⟩ := H.small
  have hη := H.pos p hi' j0
  let x := (a i j0).toReal
  have ex : (x : Real.Angle) = a i j0 := Real.Angle.coe_toReal _
  let lo := x + δ true i j0
  let hi1 := x + σ true i j0 + 2*Real.pi
  have hp := Real.pi_gt_three
  have lt : lo < hi1 := by unfold lo hi1; linarith [hs.1,ht.2]
  have per : hi1 - lo < 2*Real.pi := by unfold lo hi1; linarith [hs.2,ht.1]
  have hk : i+1 ∈ Finset.Icc 1 ell := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have e1 : a i j0 + (δ true i j0 : Real.Angle) = (lo : Real.Angle) := by
    rw [← ex,← Real.Angle.coe_add]
  have e2 : a i j0 + (σ true i j0 : Real.Angle) = (hi1 : Real.Angle) := by
    unfold hi1
    rw [Real.Angle.coe_add _ (2*Real.pi),Real.Angle.coe_two_pi,add_zero,← ex,Real.Angle.coe_add]
  rw [e1,e2]
  -- membership is the window at the lower interface and, if present, the upper one
  have mem (φ : Real.Angle) : φ ∈ R (i+1) ↔
      φ ∈ (fun y : ℝ => (y : Real.Angle)) '' Icc lo hi1 ∧
      ∀ (_ : i+1 < ell) (j : Fin (n (i+1))),
        (φ - a (i+1) j).toReal ∉ Ioo (σ false (i+1) j) (δ false (i+1) j) := by
    rw [← off_window_arc hs ht (by linarith) φ,ex,H.ret (i+1) hk]
    constructor
    · intro h
      exact ⟨(h i p hi' j0).2 rfl,fun h1 j => (h (i+1) (by omega) h1 j).1 rfl⟩
    · rintro ⟨h1,h2⟩ i' p' q' j
      refine ⟨?_,?_⟩
      · rintro rfl
        exact h2 q' j
      · intro e
        obtain rfl : i' = i := by omega
        rw [uniq j j0]
        exact h1
  have hc := H.cont (i+1) hk
  have hj : InjOn (g (i+1)) (R (i+1)) := fun φ hφ ψ hψ e => (H.inj _ hk _ hk φ hφ ψ hψ e).2
  by_cases h : i+1 < ell
  · obtain ⟨⟨j1⟩,uniq'⟩ := one (i+1) (by omega) h
    have w := H.window false (i+1) (by omega) h j1
    have far := H.next i p h j1 j0
    rw [dist_comm] at far
    have eq : R (i+1) = holedArc (a (i+1) j1) lo hi1 (σ false (i+1) j1) (δ false (i+1) j1) := by
      ext φ
      rw [mem]
      constructor
      · rintro ⟨h1,h2⟩
        exact ⟨h1,h2 h j1⟩
      · rintro ⟨h1,h2⟩
        refine ⟨h1,fun _ j => ?_⟩
        rw [uniq' j j1]
        exact h2
    have mt : ∀ φ ∈ R (i+1), g (i+1) φ ∈ rimTail ell R g E (i+1) →
        φ = a (i+1) j1 + (σ false (i+1) j1 : Real.Angle) ∨
          φ = a (i+1) j1 + (δ false (i+1) j1 : Real.Angle) := by
      intro φ hφ hX
      obtain ⟨_,_,j,side,e⟩ := H.rim_tail_meet (by omega) (by omega) le_rfl h.le hφ hX
      rw [uniq' j j1] at e
      cases side
      · exact Or.inl e
      · exact Or.inr e
    rw [eq] at hc hj mt ⊢
    apply holedArc_arc per w.1 w.2
      (lift_far ex far (by linarith) (by
        unfold lo
        rw [add_sub_cancel_left]
        exact abs_le.mpr ⟨by linarith [ht.1],ht.2⟩))
      (lift_far (c := x + 2*Real.pi) (by simp [ex]) far (by linarith) (by
        unfold hi1
        rw [show x + σ true i j0 + 2*Real.pi - (x+2*Real.pi) = σ true i j0 by ring]
        exact abs_le.mpr ⟨hs.1,by linarith [hs.2]⟩)) hc hj (ih h j1) mt
    rw [← off_window_arc hs ht (by linarith),ex]
    have := angle_off_window (x := 0) (H.next i p h j1 j0) (by linarith) (by simp [hη.le])
      hs.1 ht.2
    simpa using this
  · have e1 : rimTail ell R g E (i+1) = ∅ := by
      ext X
      constructor
      · rintro (⟨i',h1,h2,_⟩|⟨k,h1,h2,_⟩) <;> omega
      · simp
    have eq : R (i+1) = (fun y : ℝ => (y : Real.Angle)) '' Icc lo hi1 := by
      ext φ
      rw [mem]
      exact ⟨fun h => h.1,fun h1 => ⟨h1,fun h2 => absurd h2 h⟩⟩
    rw [e1,union_empty]
    rw [eq] at hc hj ⊢
    exact coeArc lt per hc hj

/-- The tail above each interface from the third on is an arc between the two
exits of the bridge at this interface on the lower sheet. -/
theorem tail_arc
    (one : ∀ i, 3 ≤ i → i < ell → Nonempty (Fin (n i)) ∧ ∀ j j' : Fin (n i), j = j') :
    ∀ m i, i+m+1 = ell → 3 ≤ i → ∀ j0, simpleArc (rimTail ell R g E i)
      (g i (a i j0 + (σ false i j0 : Real.Angle))) (g i (a i j0 + (δ false i j0 : Real.Angle))) := by
  have step (i : ℕ) (hi : 3 ≤ i) (hi' : i < ell) (j0 : Fin (n i))
      (ih : i+1 < ell → ∀ j, simpleArc (rimTail ell R g E (i+1))
        (g (i+1) (a (i+1) j + (σ false (i+1) j : Real.Angle)))
        (g (i+1) (a (i+1) j + (δ false (i+1) j : Real.Angle)))) :
      simpleArc (rimTail ell R g E i) (g i (a i j0 + (σ false i j0 : Real.Angle)))
        (g i (a i j0 + (δ false i j0 : Real.Angle))) := by
    have hQ := H.rim_with_tail one hi hi' j0 ih
    obtain ⟨_,uniq⟩ := one i hi hi'
    have p : 0 < i := by omega
    obtain ⟨small,d1⟩ := H.small
    let Q := g (i+1) '' R (i+1) ∪ rimTail ell R g E (i+1)
    have eq : rimTail ell R g E i = E i j0 false ∪ Q ∪ E i j0 true := by
      ext X
      constructor
      · rintro (⟨i',h1,h2,j,side,hX⟩|⟨k,h1,h2,hX⟩)
        · by_cases e : i' = i
          · subst e
            rw [uniq j j0] at hX
            cases side
            · exact Or.inl (Or.inl hX)
            · exact Or.inr hX
          · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨i',by omega,h2,j,side,hX⟩)))
        · by_cases e : k = i+1
          · subst e
            exact Or.inl (Or.inr (Or.inl hX))
          · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨k,by omega,h2,hX⟩)))
      · rintro ((hX|hX|⟨i',h1,h2,h3⟩|⟨k,h1,h2,h3⟩)|hX)
        · exact Or.inl ⟨i,le_rfl,hi',j0,false,hX⟩
        · exact Or.inr ⟨i+1,by omega,by omega,hX⟩
        · exact Or.inl ⟨i',by omega,h2,h3⟩
        · exact Or.inr ⟨k,by omega,h2,h3⟩
        · exact Or.inl ⟨i,le_rfl,hi',j0,true,hX⟩
    have m1 : i ∈ Finset.Icc 1 ell := Finset.mem_Icc.mpr ⟨p,hi'.le⟩
    have m2 : i+1 ∈ Finset.Icc 1 ell := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    have x0 := H.exit_mem false p hi' j0
    have x1 := H.exit_mem true p hi' j0
    have w := H.window false i p hi' j0
    rw [eq]
    refine ((H.edge_arc p hi' j0 false).join hQ.symm ?_ ?_).join
      (H.edge_arc p hi' j0 true).symm ?_ ?_
    · intro e
      have := (H.inj i m1 (i+1) m2 _ x0.1 _ x1.2 e).1
      omega
    · exact fun X h1 h2 => H.edge_tail_meet p hi' j0 false h1 h2
    · intro e
      have h1 := add_left_cancel (H.inj i m1 i m1 _ x0.1 _ x1.1 e).2
      have h2 := congrArg Real.Angle.toReal h1
      change ((σ false i j0 : ℝ) : Real.Angle).toReal = ((δ false i j0 : ℝ) : Real.Angle).toReal at h2
      rw [angle_small_toReal (abs_le.mpr ⟨by linarith [w.1.1],by linarith [w.1.2]⟩),
        angle_small_toReal (abs_le.mpr ⟨by linarith [w.2.1],by linarith [w.2.2]⟩)] at h2
      linarith [w.1.2,w.2.1]
    · rintro X (h1|h1) h2
      · exact (disjoint_left.mp (H.disj i p hi' i p hi' j0 j0 false true (by simp)) h1 h2).elim
      · exact H.edge_tail_meet p hi' j0 true h2 h1
  intro m
  induction m with
  | zero => exact fun i hm hi j0 => step i hi (by omega) j0 fun h => by omega
  | succ m ih =>
    exact fun i hm hi j0 => step i hi (by omega) j0 fun _ => ih (i+1) (by omega) (by omega)

end stackRimData

end SteklovLean.Realization.Finite
