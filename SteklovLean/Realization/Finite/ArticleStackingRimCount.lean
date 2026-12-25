module

public import SteklovLean.Realization.Finite.ArticleStackingRimTail
public import SteklovLean.Realization.Finite.ArticleStackingThreeSheets
public import SteklovLean.Realization.Finite.StackingAmbientBoundary

@[expose] public section

/-! Number of boundary cycles of a stacking with any number of sheets.

The first three sheets give `b` cycles by the count of `StackingDistinctRibbon`.
All later sheets are attached by single bands, whose edges and rims form one
arc inserted in one arc of the third rim. -/
noncomputable section
open Set Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SteklovLean.Realization.Finite
open DistinctRibbon BridgeScale
open SameGapBandDart (cyclePrev cycleNext)

/-- The rims and edges as boundary cycles: every dart carries an edge and the
following arc of a rim, or of a rim together with the tail of later sheets. -/
theorem stackRimData.cycles {ell : ℕ} {N : ℕ → ℕ}
    {a : (i : ℕ) → Fin (stackingHeightSourceCount N i) → Real.Angle}
    {R : ℕ → Set Real.Angle} {σ δ : Bool → (i : ℕ) → Fin (stackingHeightSourceCount N i) → ℝ}
    {η d : ℝ} {g : ℕ → Real.Angle → ExteriorAmbient}
    {E : (i : ℕ) → Fin (stackingHeightSourceCount N i) → Bool → Set ExteriorAmbient}
    (H : stackRimData ell (stackingHeightSourceCount N) a R σ δ η d g E) {γ b : ℕ} [NeZero b]
    (hell : 3 ≤ ell) (h₁ : N 0 + 1 = γ + b) (h₂ : N 1 + 1 = γ + 1)
    (one : ∀ i, 2 ≤ i → i+1 < ell → N i = 0)
    (place : stackingLiftedDistinctGapPlacement (N := N 0) (M := N 1 + 1) (a 1) (a 2)) :
    ∃ (e : Equiv.Perm (Fin (N 0 + 1))) (o : Fin (N 1 + 1) ↪ Fin (N 0 + 1))
      (C : SameGapBandDart (N 0 + 1) (N 1 + 1) → Set ExteriorAmbient)
      (cut : Fin (N 0 + 1 + (N 1 + 1)) × Bool → Bool → ExteriorAmbient),
      let s := face o (Tuple.sort o)
      let B := fun x : Fin (N 0 + 1 + (N 1 + 1)) × Bool =>
        (Sum.elim (fun i => E 1 (e i)) (E 2) : Fin (N 0 + 1) ⊕ Fin (N 1 + 1) → Bool →
          Set ExteriorAmbient) (finSumFinEquiv.symm x.1) x.2
      Nat.card (Quotient (orbits s)) = b ∧
      (Pairwise fun x y => Disjoint (B x) (B y)) ∧ (Pairwise fun c d => Disjoint (C c) (C d)) ∧
      (∀ d, simpleArc (B (physicalSideLabels d)) (cut (physicalSideLabels d) (dartRev d))
        (cut (physicalSideLabels d) (!dartRev d))) ∧
      (∀ d, simpleArc (C d) (cut (physicalSideLabels d) (!dartRev d))
        (cut (physicalSideLabels (s d)) (dartRev (s d)))) ∧
      (∀ d, C d ∩ ⋃ x, B x = {cut (physicalSideLabels d) (!dartRev d),
        cut (physicalSideLabels (s d)) (dartRev (s d))}) ∧
      (∀ d, C d ⊆ g ((dartSheet d).val+1) '' R ((dartSheet d).val+1) ∪
        {X | dartSheet d = 2 ∧ X ∈ rimTail ell R g E 3}) ∧
      (∀ x (k : Fin 3), ∀ φ ∈ R (k.val+1), g (k.val+1) φ ∈ B x →
        ∃ up, g (k.val+1) φ = cut x up) ∧
      (⋃ k : Finset.Icc 1 ell, g k '' R k) ∪
        (⋃ i : Finset.Ioo 0 ell, ⋃ j, ⋃ side, E i j side) = (⋃ x, B x) ∪ ⋃ d, C d := by
  classical
  obtain ⟨small,d1⟩ := H.small
  have p1 : 1 < ell := by omega
  have p2 : 2 < ell := by omega
  have hη : 0 < η := H.pos one_pos p1 (0 : Fin (N 0 + 1))
  have hp := Real.pi_gt_three
  have hd : d < 2*Real.pi := by linarith
  obtain ⟨e,o,u,z,hu,hper,hv,hz,horder,hcount,_⟩ := lifted_counts h₁ h₂ place
  have hz2 (j) : (z j : Real.Angle) = a 2 j := (hz j).1
  let sL := fun (c : Bool) (i : Fin (N 0 + 1)) => σ c 1 (e i)
  let sR := fun (c : Bool) (i : Fin (N 0 + 1)) => δ c 1 (e i)
  let tL := fun (c : Bool) (j : Fin (N 1 + 1)) => σ c 2 j
  let tR := fun (c : Bool) (j : Fin (N 1 + 1)) => δ c 2 j
  have hzper (j) : z j ∈ Ioo (u 0) (u 0 + 2*Real.pi) := by
    have h0 := hu.monotone (Fin.zero_le (o j))
    refine ⟨h0.trans_lt (hz j).2.1,(hz j).2.2.trans_le ?_⟩
    unfold stackingCyclicGapRight
    split_ifs
    · exact (hper _).le
    · exact le_rfl
  have W : StackingWindows o (Tuple.sort o) (fun c i => u i + sL c i) (fun c i => u i + sR c i)
      (fun c j => z j + tL c j) (fun c j => z j + tR c j) := by
    apply stackingWindows_of_offsets (η := η) (fun c i => H.window c 1 one_pos p1 (e i))
      (fun c j => H.window c 2 two_pos p2 j)
    · intro k
      have := lifted_gap_length hd hu hper (fun i k hne => by
        rw [hv,hv]
        exact H.same 1 one_pos p1 _ _ fun h => hne (e.injective h)) k
      linarith
    · intro k
      have := lifted_gap_length (u := z ∘ Tuple.sort o) hd horder
        (fun k => by
          have h1 := (hzper (Tuple.sort o k)).2
          have h2 := (hzper (Tuple.sort o 0)).1
          simp only [Function.comp_apply]
          linarith) (fun i k hne => by
        simp only [Function.comp_apply]
        rw [hz2,hz2]
        exact H.same 2 two_pos p2 _ _ fun h => hne ((Tuple.sort o).injective h)) k
      linarith
    · intro j
      have := lift_gap_of_dist (d := d) (hz j).2.1 (by
        rw [hv,hz2,dist_comm]
        exact H.next 1 one_pos p2 j _)
      linarith
    · intro j
      have := lift_gap_of_dist (d := d) (hz j).2.2 (by
        rw [gapRight_coe,hv,hz2]
        exact H.next 1 one_pos p2 j _)
      linarith
  let I := dartInterval o (Tuple.sort o) (fun c i => u i + sL c i) (fun c i => u i + sR c i)
    (fun c j => z j + tL c j) (fun c j => z j + tR c j)
  let J := fun dd => (fun t : ℝ => (t : Real.Angle)) '' I dd
  -- the two lower interfaces are avoided on every dart interval
  have low (dd) (φ : Real.Angle) (hφ : φ ∈ J dd) (i : ℕ) (hi : 0 < i) (hi3 : i < 3) (j) :
      (i = (dartSheet dd).val+1 → (φ - a i j).toReal ∉ Ioo (σ false i j) (δ false i j)) ∧
      (i+1 = (dartSheet dd).val+1 → (φ - a i j).toReal ∉ Ioo (σ true i j) (δ true i j)) := by
    obtain ⟨t,ht,rfl⟩ := hφ
    have av := fun m : ℤ => W.dart_avoids dd ht m
    have off1 (c : Bool) (j : Fin (N 0 + 1))
        (hb : ((t : Real.Angle) - a 1 j).toReal ∈ Ioo (σ c 1 j) (δ c 1 j)) :
        ∃ m : ℤ, t - m*(2*Real.pi) ∈ Ioo (u (e.symm j) + sL c (e.symm j))
          (u (e.symm j) + sR c (e.symm j)) := by
      apply lifted_offset_mem
      rw [hv]
      simp only [sL,sR,Equiv.apply_symm_apply]
      exact hb
    have off2 (c : Bool) (j : Fin (N 1 + 1))
        (hb : ((t : Real.Angle) - a 2 j).toReal ∈ Ioo (σ c 2 j) (δ c 2 j)) :
        ∃ m : ℤ, t - m*(2*Real.pi) ∈ Ioo (z j + tL c j) (z j + tR c j) := by
      apply lifted_offset_mem
      rw [hz2]
      exact hb
    obtain rfl | rfl : i = 1 ∨ i = 2 := by omega
    · refine ⟨fun h hb => ?_,fun h hb => ?_⟩
      · obtain ⟨m,hm⟩ := off1 false j hb
        exact (av m).1 (Fin.ext (by simp; omega)) _ hm
      · obtain ⟨m,hm⟩ := off1 true j hb
        exact ((av m).2.1 (Fin.ext (by simp; omega))).1 _ hm
    · refine ⟨fun h hb => ?_,fun h hb => ?_⟩
      · obtain ⟨m,hm⟩ := off2 false j hb
        exact ((av m).2.1 (Fin.ext (by simp; omega))).2 _ hm
      · obtain ⟨m,hm⟩ := off2 true j hb
        exact (av m).2.2 (Fin.ext (by simp; omega)) _ hm
  have sheet_mem (k : Fin 3) : k.val+1 ∈ Finset.Icc 1 ell :=
    Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have ret (dd) (φ : Real.Angle) (hφ : φ ∈ J dd) : φ ∈ R ((dartSheet dd).val+1) ↔
      (3 < ell → dartSheet dd = 2 → ∀ j, (φ - a 3 j).toReal ∉ Ioo (σ false 3 j) (δ false 3 j)) := by
    rw [H.ret _ (sheet_mem _)]
    constructor
    · intro h h3 hs j
      exact (h 3 (by omega) h3 j).1 (by rw [hs]; rfl)
    · intro h i hi hi' j
      by_cases h3 : i < 3
      · exact low dd φ hφ i hi h3 j
      · refine ⟨fun e' => ?_,fun e' => by omega⟩
        obtain rfl : i = 3 := by omega
        exact h hi' (Fin.ext (by simp; omega)) j
  -- every angle off the lower windows lies in a dart interval
  have cov (k : Fin 3) (φ : Real.Angle)
      (h : ∀ i, 0 < i → i < 3 → ∀ j,
        (i = k.val+1 → (φ - a i j).toReal ∉ Ioo (σ false i j) (δ false i j)) ∧
        (i+1 = k.val+1 → (φ - a i j).toReal ∉ Ioo (σ true i j) (δ true i j))) :
      ∃ dd, dartSheet dd = k ∧ φ ∈ J dd := by
    have out {t c s r : ℝ} {θ : Real.Angle} (hc : (c : Real.Angle) = θ)
        (hs : -η ≤ s) (hr : r ≤ η)
        (hn : ((t : Real.Angle) - θ).toReal ∉ Ioo s r) : t ∉ Ioo (c+s) (c+r) := by
      intro ht
      apply hn
      rw [← hc,← Real.Angle.coe_sub,angle_small_toReal
        (abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩)]
      constructor <;> linarith [ht.1,ht.2]
    have w1 (c i) := H.window c 1 one_pos p1 (e i)
    have w2 (c j) := H.window c 2 two_pos p2 j
    obtain ⟨c0,c1,c2⟩ := W.dart_cover
    fin_cases k
    · obtain ⟨t,ht,rfl⟩ := exists_lift_Ioc (u 0 + sL false 0) φ
      obtain ⟨dd,hd1,hd2⟩ := c0 t ht fun i =>
        out (hv i) (w1 false i).1.1 (w1 false i).2.2 ((h 1 one_pos (by omega) (e i)).1 rfl)
      exact ⟨dd,hd1,t,hd2,rfl⟩
    · obtain ⟨t,ht,rfl⟩ := exists_lift_Ioc (u 0 + sL true 0) φ
      obtain ⟨dd,hd1,hd2⟩ := c1 t ht
        (fun i => out (hv i) (w1 true i).1.1 (w1 true i).2.2
          ((h 1 one_pos (by omega) (e i)).2 rfl))
        (fun j => out (hz2 j) (w2 false j).1.1 (w2 false j).2.2
          ((h 2 two_pos (by omega) j).1 rfl))
      exact ⟨dd,hd1,t,hd2,rfl⟩
    · obtain ⟨t,ht,rfl⟩ := exists_lift_Ioc (z (Tuple.sort o 0) + tL true (Tuple.sort o 0)) φ
      obtain ⟨dd,hd1,hd2⟩ := c2 t ht fun j =>
        out (hz2 j) (w2 true j).1.1 (w2 true j).2.2 ((h 2 two_pos (by omega) j).2 rfl)
      exact ⟨dd,hd1,t,hd2,rfl⟩
  have uniqJ (dd f) (hs : dartSheet dd = dartSheet f) (φ : Real.Angle) (h1 : φ ∈ J dd)
      (h2 : φ ∈ J f) : dd = f := by
    by_contra hne
    have hD := W.dartArc_pairwise_disjoint_of_injective
      (g := fun (k : Fin 3) (t : Real.Angle) => (k,t))
      (fun k x y h => congrArg Prod.snd h)
      (fun k l hkl => by
        rw [disjoint_left]
        rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
        exact hkl (congrArg Prod.fst hy).symm) hne
    obtain ⟨x,hx,ex⟩ := h1
    obtain ⟨y,hy,ey⟩ := h2
    exact disjoint_left.mp hD ⟨x,hx,rfl⟩ ⟨y,hy,Prod.ext hs.symm (ey.trans ex.symm)⟩
  have one' (i : ℕ) (hi : 3 ≤ i) (hi' : i < ell) :
      Nonempty (Fin (stackingHeightSourceCount N i)) ∧
        ∀ j j' : Fin (stackingHeightSourceCount N i), j = j' := by
    have h0 := one (i-1) (by omega) (by omega)
    refine ⟨⟨⟨0,Nat.succ_pos _⟩⟩,fun j j' => Fin.ext ?_⟩
    have h1 : j.val < N (i-1)+1 := j.isLt
    have h2 : j'.val < N (i-1)+1 := j'.isLt
    omega
  let T := rimTail ell R g E 3
  let θ₃ : Fin (stackingHeightSourceCount N 3) := ⟨0,Nat.succ_pos _⟩
  have tail (h3 : 3 < ell) : simpleArc T (g 3 (a 3 θ₃ + (σ false 3 θ₃ : Real.Angle)))
      (g 3 (a 3 θ₃ + (δ false 3 θ₃ : Real.Angle))) :=
    H.tail_arc one' (ell-4) 3 (by omega) le_rfl θ₃
  let holds := fun dd => 3 < ell ∧ dartSheet dd = 2 ∧ a 3 θ₃ ∈ J dd
  let A := fun dd => {φ | φ ∈ J dd ∧ φ ∈ R ((dartSheet dd).val+1)}
  let C := fun dd => g ((dartSheet dd).val+1) '' A dd ∪ {X | holds dd ∧ X ∈ T}
  -- position of the third mark in the arcs of the third rim
  have arc (dd) (h3 : 3 < ell) (hs : dartSheet dd = 2) : ∃ lo hi : ℝ, I dd = Icc lo hi ∧ lo ≤ hi ∧
      hi - lo ≤ 2*Real.pi ∧ (∀ x : ℝ, (x : Real.Angle) = a 3 θ₃ → η < |x-lo|) ∧
      ∀ x : ℝ, (x : Real.Angle) = a 3 θ₃ → η < |x-hi| := by
    cases dd with
    | firstUpper i => simp [dartSheet] at hs
    | lower i => simp [dartSheet] at hs
    | upper i => simp [dartSheet] at hs
    | secondUpper j =>
      have hgap := W.second.gap ((Tuple.sort o).symm j)
      have hsub := W.second.gap_subset_period ((Tuple.sort o).symm j)
      simp only [Function.comp_apply,Equiv.apply_symm_apply] at hgap hsub
      refine ⟨_,_,rfl,hgap.le,?_,?_,?_⟩
      · have h1 := hsub ⟨le_rfl,hgap.le⟩
        have h2 := hsub ⟨hgap.le,le_rfl⟩
        linarith [h1.1,h2.2]
      · refine lift_far (hz2 j) (by rw [dist_comm]; exact H.next 2 two_pos h3 θ₃ j) (by linarith) ?_
        rw [add_sub_cancel_left]
        exact H.abs_offset true true two_pos p2 j
      · let j' := Tuple.sort o (cycleNext ((Tuple.sort o).symm j))
        have ec : ((stackingCyclicGapRight ((fun j => z j + tL true j) ∘ Tuple.sort o)
            ((Tuple.sort o).symm j) - tL true j' : ℝ) : Real.Angle) = a 2 j' := by
          rw [Real.Angle.coe_sub,gapRight_coe]
          simp only [Function.comp_apply]
          rw [Real.Angle.coe_add,hz2]
          simp only [j',add_sub_cancel_right]
        refine lift_far ec (by rw [dist_comm]; exact H.next 2 two_pos h3 θ₃ j') (by linarith) ?_
        rw [sub_sub_cancel]
        exact H.abs_offset true false two_pos p2 j'
  have Ahole (dd) (h3 : 3 < ell) (hs : dartSheet dd = 2) :
      ∃ lo hi : ℝ, I dd = Icc lo hi ∧
      J dd = (fun x : ℝ => (x : Real.Angle)) '' Icc lo hi ∧ lo ≤ hi ∧
      hi - lo ≤ 2*Real.pi ∧ (∀ x : ℝ, (x : Real.Angle) = a 3 θ₃ → η < |x-lo|) ∧
      (∀ x : ℝ, (x : Real.Angle) = a 3 θ₃ → η < |x-hi|) ∧
      A dd = holedArc (a 3 θ₃) lo hi (σ false 3 θ₃) (δ false 3 θ₃) := by
    obtain ⟨lo,hi,eI,hl,h1,h2,h4⟩ := arc dd h3 hs
    have eJ : J dd = (fun x : ℝ => (x : Real.Angle)) '' Icc lo hi := by
      change _ '' I dd = _
      rw [eI]
    refine ⟨lo,hi,eI,eJ,hl,h1,h2,h4,?_⟩
    ext φ
    constructor
    · rintro ⟨h5,h6⟩
      exact ⟨eJ ▸ h5,(ret dd φ h5).mp h6 h3 hs θ₃⟩
    · rintro ⟨h5,h6⟩
      have h5' : φ ∈ J dd := eJ ▸ h5
      refine ⟨h5',(ret dd φ h5').mpr fun _ _ j => ?_⟩
      rw [(one' 3 le_rfl h3).2 j θ₃]
      exact h6
  have plain (dd) (h : ¬(3 < ell ∧ dartSheet dd = 2)) : A dd = J dd :=
    Subset.antisymm (fun φ h => h.1) fun φ hφ =>
      ⟨hφ,(ret dd φ hφ).mpr fun h1 h2 => absurd ⟨h1,h2⟩ h⟩
  have contA (dd) : ContinuousOn (g ((dartSheet dd).val+1)) (A dd) :=
    (H.cont _ (sheet_mem _)).mono fun φ h => h.2
  -- a rim point of a dart on the tail is an exit of the third window
  have rimtail (dd) (h3 : 3 < ell) (φ) (hφ : φ ∈ A dd)
      (hT : g ((dartSheet dd).val+1) φ ∈ T) : holds dd := by
    rcases hT with ⟨i,h1,h2,j,side,hX⟩|⟨k,h1,h2,ψ,hψ,eq⟩
    · have hm := H.meet i (by omega) h2 j side _ (sheet_mem _) φ hφ.2 hX
      have hk := (dartSheet dd).isLt
      rcases hm with ⟨h4,h5⟩|⟨h4,h5⟩
      · obtain rfl : i = 3 := by omega
        have hs : dartSheet dd = 2 := Fin.ext (by simp; omega)
        rw [(one' 3 le_rfl h3).2 j θ₃] at h5
        refine ⟨h3,hs,?_⟩
        obtain ⟨lo,hi,_,eJ,hl,h6,h7,h8,eA⟩ := Ahole dd h3 hs
        have hb := H.abs_offset false side (by omega) h3 θ₃
        obtain ⟨y,hy,ey⟩ := eJ ▸ hφ.1
        have ey' : (y : Real.Angle) = φ := ey
        let c := if side then δ false 3 θ₃ else σ false 3 θ₃
        have ex : ((y - c : ℝ) : Real.Angle) = a 3 θ₃ := by
          rw [Real.Angle.coe_sub,ey',h5]
          exact add_sub_cancel_right _ _
        rw [eJ]
        refine ⟨y-c,?_,ex⟩
        have a1 := h7 _ ex
        have a2 := h8 _ ex
        change |c| ≤ η at hb
        have hb' := abs_le.mp hb
        constructor
        · by_contra! hn
          rw [abs_of_neg (by linarith)] at a1
          linarith [hy.1]
        · by_contra! hn
          rw [abs_of_pos (by linarith)] at a2
          linarith [hy.2]
      · omega
    · obtain ⟨h4,_⟩ := H.inj k (Finset.mem_Icc.mpr ⟨by omega,h2⟩) _ (sheet_mem _) ψ hψ φ hφ.2 eq
      have hk := (dartSheet dd).isLt
      omega
  have disjC : Pairwise fun dd f => Disjoint (C dd) (C f) := by
    intro dd f hne
    rw [disjoint_left]
    have two (h1 : holds dd) (h2 : holds f) : False :=
      hne (uniqJ dd f (h1.2.1.trans h2.2.1.symm) _ h1.2.2 h2.2.2)
    rintro X (⟨φ,hφ,rfl⟩|⟨h1,hT⟩) (⟨ψ,hψ,eq⟩|⟨h2,hT'⟩)
    · obtain ⟨h3,rfl⟩ := H.inj _ (sheet_mem _) _ (sheet_mem _) ψ hψ.2 φ hφ.2 eq
      exact hne (uniqJ dd f (Fin.ext (by omega)) _ hφ.1 hψ.1)
    · exact two (rimtail dd h2.1 φ hφ hT') h2
    · rw [← eq] at hT
      exact two h1 (rimtail f h1.1 ψ hψ hT)
    · exact two h1 h2
  -- edges at the first two interfaces
  let S := Fin (N 0 + 1) ⊕ Fin (N 1 + 1)
  let EE : S → Bool → Set ExteriorAmbient := Sum.elim (fun i => E 1 (e i)) (E 2)
  let ex : S → Bool → Bool → Fin 3 × Real.Angle := fun c side up => match c with
    | .inl i => (if up then 1 else 0,a 1 (e i) +
        ((if side then δ up 1 (e i) else σ up 1 (e i) : ℝ) : Real.Angle))
    | .inr j => (if up then 2 else 1,a 2 j +
        ((if side then δ up 2 j else σ up 2 j : ℝ) : Real.Angle))
  let G : Fin 3 × Real.Angle → ExteriorAmbient := fun x => g (x.1.val+1) x.2
  have exR (c side up) : (ex c side up).2 ∈ R ((ex c side up).1.val+1) := by
    rcases c with i|j <;> cases up
    · exact (H.exit_mem side one_pos p1 (e i)).1
    · exact (H.exit_mem side one_pos p1 (e i)).2
    · exact (H.exit_mem side two_pos p2 j).1
    · exact (H.exit_mem side two_pos p2 j).2
  have homeo (c : S) (side : Bool) : ∃ h : Icc (0:ℝ) 1 ≃ₜ EE c side,
      (h ⟨0,by simp⟩ : ExteriorAmbient) = G (ex c side false) ∧
      (h ⟨1,by simp⟩ : ExteriorAmbient) = G (ex c side true) := by
    rcases c with i|j
    · exact H.edge 1 one_pos p1 (e i) side
    · exact H.edge 2 two_pos p2 j side
  choose HM HM0 HM1 using homeo
  have exE (c side up) : G (ex c side up) ∈ EE c side := by
    cases up
    · rw [← HM0]
      exact (HM c side _).2
    · rw [← HM1]
      exact (HM c side _).2
  have meetE (c : S) (side : Bool) (k : Fin 3) (φ) (hφ : φ ∈ R (k.val+1))
      (hX : g (k.val+1) φ ∈ EE c side) :
      (k,φ) = ex c side false ∨ (k,φ) = ex c side true := by
    rcases c with i|j
    · rcases H.meet 1 one_pos p1 (e i) side _ (sheet_mem k) φ hφ hX with ⟨h1,h2⟩|⟨h1,h2⟩
      · exact Or.inl (Prod.ext (Fin.ext (by simp [ex]; omega)) h2)
      · exact Or.inr (Prod.ext (Fin.ext (by simp [ex]; omega)) h2)
    · rcases H.meet 2 two_pos p2 j side _ (sheet_mem k) φ hφ hX with ⟨h1,h2⟩|⟨h1,h2⟩
      · exact Or.inl (Prod.ext (Fin.ext (by simp [ex]; omega)) h2)
      · exact Or.inr (Prod.ext (Fin.ext (by simp [ex]; omega)) h2)
  have tailE (c : S) (side : Bool) : Disjoint T (EE c side) := by
    rw [disjoint_left]
    rintro X (⟨i,h1,h2,j,side',hX⟩|⟨k,h1,h2,φ,hφ,rfl⟩) hc
    · rcases c with i'|j'
      · exact disjoint_left.mp (H.disj i (by omega) h2 1 one_pos p1 j (e i') side' side
          (fun h => by have := congrArg Sigma.fst h; simp at this; omega)) hX hc
      · exact disjoint_left.mp (H.disj i (by omega) h2 2 two_pos p2 j j' side' side
          (fun h => by have := congrArg Sigma.fst h; simp at this; omega)) hX hc
    · have hk : k ∈ Finset.Icc 1 ell := Finset.mem_Icc.mpr ⟨by omega,h2⟩
      rcases c with i'|j'
      · rcases H.meet 1 one_pos p1 (e i') side k hk φ hφ hc with h|h <;> omega
      · rcases H.meet 2 two_pos p2 j' side k hk φ hφ hc with h|h <;> omega
  let ix : Fin (N 0 + 1 + (N 1 + 1)) → S := finSumFinEquiv.symm
  let B := fun x : Fin (N 0 + 1 + (N 1 + 1)) × Bool => EE (ix x.1) x.2
  have disjB : Pairwise fun x y => Disjoint (B x) (B y) := by
    rintro ⟨x,s⟩ ⟨y,s'⟩ hne
    have hne' : (ix x,s) ≠ (ix y,s') := fun h => hne (Prod.ext
      (finSumFinEquiv.symm.injective (congrArg (fun p : S × Bool => p.1) h))
      (congrArg (fun p : S × Bool => p.2) h))
    change Disjoint (EE (ix x) s) (EE (ix y) s')
    generalize ix x = c at hne'
    generalize ix y = c' at hne'
    rcases c with i|j <;> rcases c' with i'|j'
    · refine H.disj 1 one_pos p1 1 one_pos p1 _ _ _ _ fun h => hne' ?_
      have h' := eq_of_heq (Sigma.mk.inj h).2
      rw [e.injective (congrArg Prod.fst h'),show s = s' from congrArg Prod.snd h']
    · exact H.disj 1 one_pos p1 2 two_pos p2 _ _ _ _ fun h => by
        have := congrArg Sigma.fst h
        simp at this
    · exact H.disj 2 two_pos p2 1 one_pos p1 _ _ _ _ fun h => by
        have := congrArg Sigma.fst h
        simp at this
    · refine H.disj 2 two_pos p2 2 two_pos p2 _ _ _ _ fun h => hne' ?_
      have h' := eq_of_heq (Sigma.mk.inj h).2
      rw [show j = j' from congrArg Prod.fst h',show s = s' from congrArg Prod.snd h']
  let cut := fun (x : Fin (N 0 + 1 + (N 1 + 1)) × Bool) up => G (ex (ix x.1) x.2 up)
  -- the ends of the edges in the angular model
  have model : EdgeEnds (fun (k : Fin 3) (t : Real.Angle) => (k,t))
      (fun c i => u i + sL c i) (fun c i => u i + sR c i)
      (fun c j => z j + tL c j) (fun c j => z j + tR c j)
      (fun x up => ex (ix x.1) x.2 up) := by
    constructor
    · intro i s
      simp only [show ix (finSumFinEquiv (.inl i)) = .inl i from Equiv.symm_apply_apply _ _]
      cases s <;> simp [ex,sL,sR,hv]
    · intro j s
      simp only [show ix (finSumFinEquiv (.inr j)) = .inr j from Equiv.symm_apply_apply _ _]
      cases s <;> simp [ex,tL,tR,hz2]
  have toC (dd) (x up) (h : ex (ix x.1) x.2 up ∈
      dartArc (fun (k : Fin 3) (t : Real.Angle) => (k,t)) o (Tuple.sort o)
        (fun c i => u i + sL c i) (fun c i => u i + sR c i)
        (fun c j => z j + tL c j) (fun c j => z j + tR c j) dd) : cut x up ∈ C dd := by
    obtain ⟨t,ht,eq⟩ := h
    have hR := exR (ix x.1) x.2 up
    left
    change G _ ∈ _
    rw [← eq] at hR ⊢
    exact ⟨_,⟨⟨t,ht,rfl⟩,hR⟩,rfl⟩
  have inc := incidence_of_ends (cut := cut) (a := o) (e := Tuple.sort o) disjC
    (fun dd => ⟨toC dd _ _ (W.ends_mem model dd).1,toC dd _ _ (W.ends_mem model dd).2⟩) B
    (fun x up => exE _ _ _) (by
      rintro dd ⟨x,s⟩ X ⟨⟨φ,hφ,rfl⟩|⟨_,hT⟩,hB⟩
      · rcases meetE (ix x) s _ φ hφ.2 hB with h|h
        · exact Or.inl (congrArg G h)
        · exact Or.inr (congrArg G h)
      · exact (disjoint_left.mp (tailE (ix x) s) hT hB).elim)
  -- every dart set is an arc between its two prescribed edge ends
  have arcC (dd) : simpleArc (C dd) (cut (physicalSideLabels dd) (!dartRev dd))
      (cut (physicalSideLabels (face o (Tuple.sort o) dd))
        (dartRev (face o (Tuple.sort o) dd))) := by
    obtain ⟨lo,hi,eI,hl,hper',ends⟩ := W.interval_ends model dd
    have eI' : I dd = Icc lo hi := eI
    have eJ : J dd = (fun x : ℝ => (x : Real.Angle)) '' Icc lo hi := by
      change _ '' I dd = _
      rw [eI']
    have hc := contA dd
    have hj : InjOn (g ((dartSheet dd).val+1)) (A dd) := fun φ hφ ψ hψ h =>
      (H.inj _ (sheet_mem _) _ (sheet_mem _) φ hφ.2 ψ hψ.2 h).2
    have full (hA : A dd = J dd) (hh : ¬holds dd) :
        simpleArc (C dd) (G (dartSheet dd,(lo : Real.Angle))) (G (dartSheet dd,(hi : Real.Angle))) := by
      have eC : C dd = g ((dartSheet dd).val+1) '' A dd := by
        ext X
        simp [C,hh]
      rw [eC]
      rw [hA,eJ] at hc hj ⊢
      exact coeArc hl hper' hc hj
    have core : simpleArc (C dd) (G (dartSheet dd,(lo : Real.Angle)))
        (G (dartSheet dd,(hi : Real.Angle))) := by
      by_cases h' : 3 < ell ∧ dartSheet dd = 2
      · obtain ⟨h3,hs⟩ := h'
        obtain ⟨lo',hi',e1,_,hl',_,h2,h4,eA⟩ := Ahole dd h3 hs
        have e2 : Icc lo hi = Icc lo' hi' := eI'.symm.trans e1
        have q1 : lo ∈ Icc lo' hi' := e2 ▸ ⟨le_rfl,hl.le⟩
        have q2 : hi ∈ Icc lo' hi' := e2 ▸ ⟨hl.le,le_rfl⟩
        have q3 : lo' ∈ Icc lo hi := e2 ▸ ⟨le_rfl,hl'⟩
        have q4 : hi' ∈ Icc lo hi := e2 ▸ ⟨hl',le_rfl⟩
        obtain rfl : lo = lo' := le_antisymm q3.1 q1.1
        obtain rfl : hi = hi' := le_antisymm q2.2 q4.2
        have hw := H.window false 3 (by omega) h3 θ₃
        by_cases hθ : a 3 θ₃ ∈ J dd
        · have eC : C dd = g ((dartSheet dd).val+1) '' A dd ∪ T := by
            ext X
            simp [C,holds,h3,hs,hθ]
          have mt : ∀ φ ∈ A dd, g ((dartSheet dd).val+1) φ ∈ T →
              φ = a 3 θ₃ + (σ false 3 θ₃ : Real.Angle) ∨
                φ = a 3 θ₃ + (δ false 3 θ₃ : Real.Angle) := by
            intro φ hφ hX
            obtain ⟨_,_,j,side,e⟩ := H.rim_tail_meet (i := 3) (by omega) (by omega)
              (by have := (dartSheet dd).isLt; omega) h3.le hφ.2 hX
            rw [(one' 3 le_rfl h3).2 j θ₃] at e
            cases side
            · exact Or.inl e
            · exact Or.inr e
          have k3 : (dartSheet dd).val+1 = 3 := by rw [hs]; rfl
          rw [eC]
          change simpleArc _ (g ((dartSheet dd).val+1) _) (g ((dartSheet dd).val+1) _)
          rw [eA] at hc hj mt ⊢
          rw [k3] at hc hj mt ⊢
          exact holedArc_arc hper' hw.1 hw.2 h2 h4 hc hj (tail h3) mt (eJ ▸ hθ)
        · refine full ?_ fun h => hθ h.2.2
          rw [eA,eJ]
          exact holedArc_away hw.1 hw.2 h2 h4 fun h => hθ (eJ ▸ h)
      · exact full (plain dd h') fun h => h' ⟨h.1,h.2.1⟩
    rcases ends with ⟨e1,e2⟩|⟨e1,e2⟩
    · rw [← show cut (physicalSideLabels dd) (!dartRev dd) = _ from congrArg G e1,
        ← show cut (physicalSideLabels (face o (Tuple.sort o) dd))
          (dartRev (face o (Tuple.sort o) dd)) = _ from congrArg G e2] at core
      exact core
    · rw [← show cut (physicalSideLabels dd) (!dartRev dd) = _ from congrArg G e1,
        ← show cut (physicalSideLabels (face o (Tuple.sort o) dd))
          (dartRev (face o (Tuple.sort o) dd)) = _ from congrArg G e2] at core
      exact core.symm
  have connC (dd) : IsCompact (C dd) ∧ IsConnected (C dd) :=
    ⟨(arcC dd).isCompact,(arcC dd).isConnected⟩
  have arcB (dd) : simpleArc (B (physicalSideLabels dd))
      (cut (physicalSideLabels dd) (dartRev dd)) (cut (physicalSideLabels dd) (!dartRev dd)) := by
    have h := simpleArc_of_homeomorph
      (HM (ix (physicalSideLabels dd).1) (physicalSideLabels dd).2)
    rw [HM0,HM1] at h
    cases dartRev dd
    · exact h
    · exact h.symm
  have total : (⋃ k : Finset.Icc 1 ell, g k '' R k) ∪
      (⋃ i : Finset.Ioo 0 ell, ⋃ j, ⋃ side, E i j side) = (⋃ x, B x) ∪ ⋃ dd, C dd := by
    have tailC (h3 : 3 < ell) (X) (hX : X ∈ T) : X ∈ ⋃ dd, C dd := by
      obtain ⟨dd,hs,hJ⟩ := cov 2 (a 3 θ₃) fun i hi hi3 j => by
        refine ⟨fun h => by simp at h; omega,fun h => ?_⟩
        obtain rfl : i = 2 := by simp at h; omega
        have hw := H.window true 2 two_pos p2 j
        have := angle_off_window (x := 0) (H.next 2 two_pos h3 θ₃ j) (by linarith)
          (by simp [hη.le]) hw.1.1 hw.2.2
        simpa using this
      exact mem_iUnion.mpr ⟨dd,Or.inr ⟨⟨h3,hs,hJ⟩,hX⟩⟩
    ext X
    constructor
    · rintro (hX|hX)
      · obtain ⟨⟨k,hk⟩,φ,hφ,rfl⟩ := mem_iUnion.mp hX
        have hk' := Finset.mem_Icc.mp hk
        by_cases h3 : k ≤ 3
        · obtain ⟨k,rfl⟩ : ∃ l, k = l+1 := ⟨k-1,by omega⟩
          obtain ⟨dd,hs,hJ⟩ := cov ⟨k,by omega⟩ φ fun i hi hi3 j =>
            (H.ret (k+1) hk φ).mp hφ i hi (by omega) j
          have e1 : k+1 = (dartSheet dd).val+1 := by rw [hs]
          refine Or.inr (mem_iUnion.mpr ⟨dd,Or.inl ⟨φ,⟨hJ,?_⟩,?_⟩⟩)
          · rw [← e1]
            exact hφ
          · rw [← e1]
        · exact Or.inr (tailC (by omega) _ (Or.inr ⟨k,by omega,hk'.2,φ,hφ,rfl⟩))
      · obtain ⟨⟨i,hi⟩,hX⟩ := mem_iUnion.mp hX
        obtain ⟨j,hX⟩ := mem_iUnion.mp hX
        obtain ⟨side,hX⟩ := mem_iUnion.mp hX
        have hi' := Finset.mem_Ioo.mp hi
        by_cases h3 : 3 ≤ i
        · exact Or.inr (tailC (by omega) _ (Or.inl ⟨i,h3,hi'.2,j,side,hX⟩))
        · left
          obtain rfl | rfl : i = 1 ∨ i = 2 := by omega
          · refine mem_iUnion.mpr ⟨(finSumFinEquiv (.inl (e.symm j)),side),?_⟩
            change X ∈ EE (finSumFinEquiv.symm (finSumFinEquiv (.inl (e.symm j)))) side
            rw [Equiv.symm_apply_apply]
            change X ∈ E 1 (e (e.symm j)) side
            rwa [Equiv.apply_symm_apply]
          · refine mem_iUnion.mpr ⟨(finSumFinEquiv (.inr j),side),?_⟩
            change X ∈ EE (finSumFinEquiv.symm (finSumFinEquiv (.inr j))) side
            rw [Equiv.symm_apply_apply]
            exact hX
    · rintro (hX|hX)
      · obtain ⟨⟨x,s⟩,hX⟩ := mem_iUnion.mp hX
        change X ∈ EE (ix x) s at hX
        right
        generalize ix x = c at hX
        rcases c with i|j
        · exact mem_iUnion.mpr ⟨⟨1,Finset.mem_Ioo.mpr ⟨one_pos,p1⟩⟩,
            mem_iUnion.mpr ⟨e i,mem_iUnion.mpr ⟨s,hX⟩⟩⟩
        · exact mem_iUnion.mpr ⟨⟨2,Finset.mem_Ioo.mpr ⟨two_pos,p2⟩⟩,
            mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨s,hX⟩⟩⟩
      · obtain ⟨dd,⟨φ,hφ,rfl⟩|⟨_,hX⟩⟩ := mem_iUnion.mp hX
        · exact Or.inl (mem_iUnion.mpr ⟨⟨_,sheet_mem _⟩,φ,hφ.2,rfl⟩)
        · rcases hX with ⟨i,h1,h2,j,side,hX⟩|⟨k,h1,h2,hX⟩
          · exact Or.inr (mem_iUnion.mpr ⟨⟨i,Finset.mem_Ioo.mpr ⟨by omega,h2⟩⟩,
              mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨side,hX⟩⟩⟩)
          · exact Or.inl (mem_iUnion.mpr ⟨⟨k,Finset.mem_Icc.mpr ⟨by omega,h2⟩⟩,hX⟩)
  refine ⟨e,o,C,cut,hcount,disjB,disjC,arcB,arcC,inc,?_,?_,total⟩
  rotate_left
  · intro x k φ hφ hX
    rcases meetE _ _ k φ hφ hX with h|h
    · exact ⟨false,congrArg G h⟩
    · exact ⟨true,congrArg G h⟩
  rintro dd X (⟨φ,hφ,rfl⟩|⟨h1,h2⟩)
  · exact Or.inl ⟨φ,hφ.2,rfl⟩
  · exact Or.inr ⟨h1.2.1,h2⟩

/-- The boundary has `b` components, all circles. -/
theorem stackRimData.count {ell : ℕ} {N : ℕ → ℕ}
    {a : (i : ℕ) → Fin (stackingHeightSourceCount N i) → Real.Angle}
    {R : ℕ → Set Real.Angle} {σ δ : Bool → (i : ℕ) → Fin (stackingHeightSourceCount N i) → ℝ}
    {η d : ℝ} {g : ℕ → Real.Angle → ExteriorAmbient}
    {E : (i : ℕ) → Fin (stackingHeightSourceCount N i) → Bool → Set ExteriorAmbient}
    (H : stackRimData ell (stackingHeightSourceCount N) a R σ δ η d g E) {γ b : ℕ} [NeZero b]
    (hell : 3 ≤ ell) (h₁ : N 0 + 1 = γ + b) (h₂ : N 1 + 1 = γ + 1)
    (one : ∀ i, 2 ≤ i → i+1 < ell → N i = 0)
    (place : stackingLiftedDistinctGapPlacement (N := N 0) (M := N 1 + 1) (a 1) (a 2)) :
    let S := (⋃ k : Finset.Icc 1 ell, g k '' R k) ∪
      ⋃ i : Finset.Ioo 0 ell, ⋃ j, ⋃ side, E i j side
    Nat.card (ConnectedComponents ↥S) = b ∧ Nonempty ((Fin b × Circle) ≃ₜ ↥S) := by
  intro S
  obtain ⟨e,o,C,cut,hb,disjB,disjC,arcB,arcC,inc,_,_,total⟩ := H.cycles hell h₁ h₂ one place
  have circles := joined_circles (face o (Tuple.sort o))
    (face_bijective o (Tuple.sort o) (Nat.succ_pos (N 0)) (Nat.succ_pos (N 1))).injective
    _ C _ _ arcB arcC (fun dd f hne => disjB (physicalSideLabels.injective.ne hne)) disjC (by
      intro dd f X h1 h2
      have h3 := (inc dd).subset ⟨h1,mem_iUnion.mpr ⟨_,h2⟩⟩
      exact h3) hb
  rw [physicalSideLabels.surjective.iUnion_comp (fun x : Fin (N 0 + 1 + (N 1 + 1)) × Bool =>
    (Sum.elim (fun i => E 1 (e i)) (E 2) : Fin (N 0 + 1) ⊕ Fin (N 1 + 1) → Bool →
      Set ExteriorAmbient) (finSumFinEquiv.symm x.1) x.2),← total] at circles
  refine ⟨?_,circles⟩
  have comp := joined_count (face o (Tuple.sort o))
    (fun d => (Sum.elim (fun i => E 1 (e i)) (E 2) : Fin (N 0 + 1) ⊕ Fin (N 1 + 1) → Bool →
      Set ExteriorAmbient) (finSumFinEquiv.symm (physicalSideLabels d).1) (physicalSideLabels d).2)
    C (fun d => cut (physicalSideLabels d) (dartRev d))
    (fun d => cut (physicalSideLabels d) (!dartRev d))
    (fun d => (arcB d).isCompact) (fun d => (arcB d).isConnected)
    (fun d f hne => disjB (physicalSideLabels.injective.ne hne)) (fun d => (arcB d).left)
    (fun d => (arcB d).right) (fun d => (arcC d).isCompact) (fun d => (arcC d).isConnected) disjC
    (fun d => ⟨(arcC d).left,(arcC d).right⟩) (by
      rintro d f ⟨X,h1,h2⟩
      rcases (inc d).subset ⟨h1,mem_iUnion.mpr ⟨_,h2⟩⟩ with h|h
      · left
        by_contra hne
        exact disjoint_left.mp (disjB (physicalSideLabels.injective.ne hne)) h2 (h ▸ (arcB d).right)
      · right
        by_contra hne
        exact disjoint_left.mp (disjB (physicalSideLabels.injective.ne hne)) h2 (h ▸ (arcB _).left))
  rw [physicalSideLabels.surjective.iUnion_comp (fun x : Fin (N 0 + 1 + (N 1 + 1)) × Bool =>
    (Sum.elim (fun i => E 1 (e i)) (E 2) : Fin (N 0 + 1) ⊕ Fin (N 1 + 1) → Bool →
      Set ExteriorAmbient) (finSumFinEquiv.symm x.1) x.2),← total] at comp
  exact comp.trans hb

end SteklovLean.Realization.Finite
