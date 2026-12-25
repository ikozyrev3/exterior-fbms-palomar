module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import SteklovLean.Realization.Finite.ArticlePolygonRimCircles
public import SteklovLean.Realization.Finite.StackingDistinctRibbon

@[expose] public section

/-! Cyclic chains of arcs are circles.

Edges `B i` from `l i` to `r i` and connecting arcs `A i` from `r i` to
`l (s i)` meet only in these ends. Then the union is a disjoint family of
circles, one for each cycle of the permutation `s`. -/
noncomputable section
open Set Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite
open BridgeScale DistinctRibbon

section Arcs
variable {X : Type} [TopologicalSpace X] {S T : Set X} {x y z : X}

/-- `S` is an embedded arc from `x` to `y`. -/
def simpleArc (S : Set X) (x y : X) : Prop :=
  ∃ p : Path x y, Function.Injective p ∧ range p = S

theorem simpleArc.symm (h : simpleArc S x y) : simpleArc S y x := by
  obtain ⟨p,hp,rfl⟩ := h
  exact ⟨p.symm,fun s t h => unitInterval.symm_bijective.injective (hp h),Path.symm_range p⟩

theorem simpleArc.left (h : simpleArc S x y) : x ∈ S := by
  obtain ⟨p,_,rfl⟩ := h
  exact ⟨0,p.source⟩

theorem simpleArc.right (h : simpleArc S x y) : y ∈ S := by
  obtain ⟨p,_,rfl⟩ := h
  exact ⟨1,p.target⟩


theorem simpleArc.isCompact (h : simpleArc S x y) : IsCompact S := by
  obtain ⟨p,_,rfl⟩ := h
  exact isCompact_range p.continuous

theorem simpleArc.isConnected (h : simpleArc S x y) : IsConnected S := by
  obtain ⟨p,_,rfl⟩ := h
  exact isConnected_range p.continuous

theorem simpleArc.join (h : simpleArc S x y) (k : simpleArc T y z) (hne : x ≠ z)
    (hm : ∀ w ∈ S, w ∈ T → w = y) : simpleArc (S ∪ T) x z := by
  obtain ⟨p,hp,rfl⟩ := h
  obtain ⟨q,hq,rfl⟩ := k
  exact ⟨p.trans q,simple_join p q hp hq hne hm,Path.trans_range p q⟩

theorem simpleArc.circle [T2Space X] (h : simpleArc S x y) (k : simpleArc T x y)
    (hm : ∀ w ∈ S, w ∈ T → w = x ∨ w = y) : Nonempty (AddCircle (1:ℝ) ≃ₜ ↥(S ∪ T)) := by
  obtain ⟨p,hp,rfl⟩ := h
  obtain ⟨q,hq,rfl⟩ := k
  exact simple_double_arc p q hp hq hm

theorem simpleArc_of_homeomorph (h : Icc (0:ℝ) 1 ≃ₜ S) :
    simpleArc S (h ⟨0,by simp⟩ : X) (h ⟨1,by simp⟩ : X) := by
  let p : Path (h ⟨0,by simp⟩ : X) (h ⟨1,by simp⟩ : X) :=
    { toFun := fun t => h t
      continuous_toFun := continuous_subtype_val.comp h.continuous
      source' := rfl
      target' := rfl }
  refine ⟨p,fun s t e => h.injective (Subtype.ext e),?_⟩
  ext w
  constructor
  · rintro ⟨t,rfl⟩
    exact (h t).2
  · intro hw
    obtain ⟨t,ht⟩ := h.surjective ⟨w,hw⟩
    exact ⟨t,congrArg Subtype.val ht⟩

theorem simpleArc_image {f : ℝ → X} {lo hi : ℝ} (h : lo < hi) (hc : ContinuousOn f (Icc lo hi))
    (hi' : InjOn f (Icc lo hi)) : simpleArc (f '' Icc lo hi) (f lo) (f hi) := by
  let m := fun t : unitInterval => lo + t.val*(hi-lo)
  have mem (t : unitInterval) : m t ∈ Icc lo hi := by
    have h1 := t.2.1
    have h2 := t.2.2
    constructor <;> simp only [m] <;> nlinarith
  let p : Path (f lo) (f hi) :=
    { toFun := fun t => f (m t)
      continuous_toFun := hc.comp_continuous (by fun_prop) mem
      source' := by simp [m]
      target' := by simp [m] }
  refine ⟨p,?_,?_⟩
  · intro s t e
    have := hi' (mem s) (mem t) e
    apply Subtype.ext
    simp only [m] at this
    have h3 : (s.val - t.val)*(hi-lo) = 0 := by linarith
    rcases mul_eq_zero.mp h3 with h4|h4 <;> linarith
  · ext w
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨_,mem t,rfl⟩
    · rintro ⟨u,hu,rfl⟩
      have hp : 0 < hi - lo := by linarith
      refine ⟨⟨(u-lo)/(hi-lo),div_nonneg (by linarith [hu.1]) hp.le,
        (div_le_one hp).mpr (by linarith [hu.2])⟩,?_⟩
      change f (lo + (u-lo)/(hi-lo)*(hi-lo)) = f u
      rw [div_mul_cancel₀ _ hp.ne']
      congr 1
      ring

end Arcs

section Cycles
variable {D X : Type} [Finite D] [TopologicalSpace X] [T2Space X]
  (s : D → D) (hs : Function.Injective s) (B A : D → Set X) (l r : D → X)
  (hB : ∀ i, simpleArc (B i) (l i) (r i)) (hA : ∀ i, simpleArc (A i) (r i) (l (s i)))
  (dB : Pairwise fun i j => Disjoint (B i) (B j)) (dA : Pairwise fun i j => Disjoint (A i) (A j))
  (only : ∀ i j, ∀ x ∈ A i, x ∈ B j → x = r i ∨ x = l (s i))

include hs in
theorem period_pos (i : D) : 0 < Function.minimalPeriod s i :=
  Function.minimalPeriod_pos_of_mem_periodicPts
    ((Function.injective_iff_periodicPts_eq_univ.mp hs) ▸ mem_univ i)

/-- The part of one cycle passed in the first `k` steps. -/
def chainPart (i : D) (k : ℕ) : Set X := ⋃ j : Fin k, B (s^[j] i) ∪ A (s^[j] i)

include hs hB hA dB dA only in
theorem cycle_circle (i : D) :
    Nonempty (AddCircle (1:ℝ) ≃ₜ ↥(chainPart s B A i (Function.minimalPeriod s i))) := by
  let m := Function.minimalPeriod s i
  have hm : 0 < m := period_pos s hs i
  have inj {j k : ℕ} (hj : j < m) (hk : k < m) (e : s^[j] i = s^[k] i) : j = k :=
    (Function.iterate_injOn_Iio_minimalPeriod (f := s) (x := i)) hj hk e
  have sB {j k : ℕ} (hj : j < m) (hk : k < m) {x} (h1 : x ∈ B (s^[j] i)) (h2 : x ∈ B (s^[k] i)) :
      j = k := inj hj hk (by
    by_contra h
    exact disjoint_left.mp (dB h) h1 h2)
  have sA {j k : ℕ} (hj : j < m) (hk : k < m) {x} (h1 : x ∈ A (s^[j] i)) (h2 : x ∈ A (s^[k] i)) :
      j = k := inj hj hk (by
    by_contra h
    exact disjoint_left.mp (dA h) h1 h2)
  have next (j : ℕ) : s (s^[j] i) = s^[j+1] i := (Function.iterate_succ_apply' s j i).symm
  have step (k : ℕ) (hk : k < m) :
      simpleArc (chainPart s B A i k ∪ B (s^[k] i)) (l i) (r (s^[k] i)) := by
    induction k with
    | zero =>
      have e : chainPart s B A i 0 = ∅ := by simp [chainPart]
      rw [e,empty_union]
      exact hB i
    | succ k ih =>
      have ih := ih (by omega)
      have a1 := hA (s^[k] i)
      rw [next] at a1
      have li : l i ∈ B (s^[0] i) := (hB i).left
      have j1 := ih.join a1 (fun e => by
        have := sB (by omega) hk li (e ▸ (hB (s^[k+1] i)).left)
        omega) (by
        intro w hw hwA
        have key {j : ℕ} (hj : j ≤ k) (hwB : w ∈ B (s^[j] i)) : w = r (s^[k] i) := by
          rcases only _ _ w hwA hwB with h|h
          · exact h
          · rw [next] at h
            have := sB (by omega) hk hwB (h ▸ (hB (s^[k+1] i)).left)
            omega
        rcases hw with hw|hw
        · obtain ⟨j,hw|hw⟩ := mem_iUnion.mp hw
          · exact key j.isLt.le hw
          · have := sA (by omega) (by omega) hw hwA
            omega
        · exact key le_rfl hw)
      have j2 := j1.join (hB (s^[k+1] i)) (fun e => by
        have := sB (by omega) hk li (e ▸ (hB (s^[k+1] i)).right)
        omega) (by
        have key {w} {j : ℕ} (hj : j ≤ k) (hwA : w ∈ A (s^[j] i)) (hwB : w ∈ B (s^[k+1] i)) :
            w = l (s^[k+1] i) := by
          rcases only _ _ w hwA hwB with h|h
          · have := sB (by omega) hk (h ▸ (hB (s^[j] i)).right) hwB
            omega
          · rw [next] at h
            have := sB (by omega) hk (h ▸ (hB (s^[j+1] i)).left) hwB
            rw [h,this]
        rintro w ((hw|hw)|hw) hwB
        · obtain ⟨j,hw|hw⟩ := mem_iUnion.mp hw
          · have := sB (by omega) hk hw hwB
            omega
          · exact key j.isLt.le hw hwB
        · have := sB (by omega) hk hw hwB
          omega
        · exact key le_rfl hw hwB)
      convert j2 using 1
      ext w
      constructor
      · rintro (hw|hw)
        · obtain ⟨j,hw⟩ := mem_iUnion.mp hw
          by_cases e : j.val = k
          · rw [e] at hw
            rcases hw with hw|hw
            · exact Or.inl (Or.inl (Or.inr hw))
            · exact Or.inl (Or.inr hw)
          · exact Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨j,by omega⟩,hw⟩)))
        · exact Or.inr hw
      · rintro (((hw|hw)|hw)|hw)
        · obtain ⟨j,hw⟩ := mem_iUnion.mp hw
          exact Or.inl (mem_iUnion.mpr ⟨⟨j,by omega⟩,hw⟩)
        · exact Or.inl (mem_iUnion.mpr ⟨⟨k,by omega⟩,Or.inl hw⟩)
        · exact Or.inl (mem_iUnion.mpr ⟨⟨k,by omega⟩,Or.inr hw⟩)
        · exact Or.inr hw
  obtain ⟨k,hk⟩ : ∃ k, m = k+1 := ⟨m-1,by omega⟩
  have a1 := hA (s^[k] i)
  rw [next,← hk,show s^[m] i = i from Function.iterate_minimalPeriod] at a1
  have c := (step k (by omega)).circle a1.symm (by
    intro w hw hwA
    have key {j : ℕ} (hwB : w ∈ B (s^[j] i)) : w = l i ∨ w = r (s^[k] i) := by
      rcases only _ _ w hwA hwB with h|h
      · exact Or.inr h
      · rw [next,← hk,show s^[m] i = i from Function.iterate_minimalPeriod] at h
        exact Or.inl h
    rcases hw with hw|hw
    · obtain ⟨j,hw|hw⟩ := mem_iUnion.mp hw
      · exact key hw
      · have := sA (by omega) (by omega) hw hwA
        omega
    · exact key hw)
  have e : chainPart s B A i m = (chainPart s B A i k ∪ B (s^[k] i)) ∪ A (s^[k] i) := by
    ext w
    constructor
    · intro hw
      obtain ⟨j,hw⟩ := mem_iUnion.mp hw
      by_cases e : j.val = k
      · rw [e] at hw
        rcases hw with hw|hw
        · exact Or.inl (Or.inr hw)
        · exact Or.inr hw
      · exact Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨j,by omega⟩,hw⟩))
    · rintro ((hw|hw)|hw)
      · obtain ⟨j,hw⟩ := mem_iUnion.mp hw
        exact mem_iUnion.mpr ⟨⟨j,by omega⟩,hw⟩
      · exact mem_iUnion.mpr ⟨⟨k,by omega⟩,Or.inl hw⟩
      · exact mem_iUnion.mpr ⟨⟨k,by omega⟩,Or.inr hw⟩
  change Nonempty (_ ≃ₜ ↥(chainPart s B A i m))
  rw [e]
  exact c

include hs in
theorem orbits_iterate {i j : D} (h : Quotient.mk (orbits s) i = Quotient.mk (orbits s) j) :
    ∃ k < Function.minimalPeriod s i, j = s^[k] i := by
  have h' : Relation.EqvGen (fun a b : D => s a = b) i j := Quotient.exact h
  have main : ∃ k, j = s^[k] i := by
    clear h
    induction h' with
    | rel a b h => exact ⟨1,h.symm⟩
    | refl a => exact ⟨0,rfl⟩
    | symm a b _ ih =>
      obtain ⟨k,rfl⟩ := ih
      have hp := period_pos s hs a
      refine ⟨Function.minimalPeriod s a*k-k,?_⟩
      rw [← Function.iterate_add_apply,Nat.sub_add_cancel (Nat.le_mul_of_pos_left k hp)]
      exact ((Function.isPeriodicPt_minimalPeriod s a).mul_const k).symm
    | trans a b c _ _ h1 h2 =>
      obtain ⟨k,rfl⟩ := h1
      obtain ⟨k',rfl⟩ := h2
      exact ⟨k'+k,(Function.iterate_add_apply s k' k a).symm⟩
  obtain ⟨k,rfl⟩ := main
  exact ⟨k % Function.minimalPeriod s i,Nat.mod_lt _ (period_pos s hs i),
    Function.iterate_mod_minimalPeriod_eq.symm⟩

end Cycles

/-- The circles of the cyclic chains, each with its cycle. -/
theorem joined_circle_family {D : Type} [Finite D] (s : D → D) (hs : Function.Injective s)
    (B A : D → Set ExteriorAmbient) (l r : D → ExteriorAmbient)
    (hB : ∀ i, simpleArc (B i) (l i) (r i)) (hA : ∀ i, simpleArc (A i) (r i) (l (s i)))
    (dB : Pairwise fun i j => Disjoint (B i) (B j)) (dA : Pairwise fun i j => Disjoint (A i) (A j))
    (only : ∀ i j, ∀ x ∈ A i, x ∈ B j → x = r i ∨ x = l (s i)) {b : ℕ} [NeZero b]
    (hb : Nat.card (Quotient (orbits s)) = b) :
    ∃ (σ : ZMod b ≃ Quotient (orbits s)) (P : ZMod b → Set ExteriorAmbient),
      (Pairwise fun z w => Disjoint (P z) (P w)) ∧
      (∀ z, Nonempty (AddCircle (1:ℝ) ≃ₜ ↥(P z))) ∧
      (⋃ z, P z) = (⋃ i, B i) ∪ ⋃ i, A i ∧
      ∀ z x, x ∈ P z ↔ ∃ j, Quotient.mk (orbits s) j = σ z ∧ x ∈ B j ∪ A j := by
  classical
  let Q := Quotient (orbits s)
  have : Finite Q := inferInstance
  have hc : Nat.card (ZMod b) = Nat.card Q := by rw [Nat.card_zmod,hb]
  let σ : ZMod b ≃ Q := (Finite.card_eq.mp hc).some
  let P := fun q : Q => chainPart s B A q.out (Function.minimalPeriod s q.out)
  have step (i : D) : Quotient.mk (orbits s) i = Quotient.mk (orbits s) (s i) :=
    Quotient.sound (Relation.EqvGen.rel i (s i) rfl)
  have fwd (i : D) (k : ℕ) : Quotient.mk (orbits s) (s^[k] i) = Quotient.mk (orbits s) i := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply',← ih]
      exact (step _).symm
  have part (q : Q) (x) (hx : x ∈ P q) : ∃ j, Quotient.mk (orbits s) j = q ∧ x ∈ B j ∪ A j := by
    obtain ⟨j,hx⟩ := mem_iUnion.mp hx
    exact ⟨_,(fwd _ _).trans (Quotient.out_eq q),hx⟩
  have mixed (i j x) (h1 : x ∈ A i) (h2 : x ∈ B j) :
      Quotient.mk (orbits s) i = Quotient.mk (orbits s) j := by
    rcases only i j x h1 h2 with h|h
    · have : i = j := by
        by_contra hne
        exact disjoint_left.mp (dB hne) (h ▸ (hB i).right) h2
      rw [this]
    · have : s i = j := by
        by_contra hne
        exact disjoint_left.mp (dB hne) (h ▸ (hB (s i)).left) h2
      rw [← this]
      exact step i
  have disj : Pairwise fun p q => Disjoint (P p) (P q) := by
    intro p q hne
    rw [disjoint_left]
    intro x hp hq
    obtain ⟨i,rfl,hi⟩ := part p x hp
    obtain ⟨j,rfl,hj⟩ := part q x hq
    apply hne
    rcases hi with hi|hi <;> rcases hj with hj|hj
    · by_contra h
      exact disjoint_left.mp (dB fun e => h (by rw [e])) hi hj
    · exact (mixed j i x hj hi).symm
    · exact mixed i j x hi hj
    · by_contra h
      exact disjoint_left.mp (dA fun e => h (by rw [e])) hi hj
  have e : (⋃ z, P (σ z)) = (⋃ i, B i) ∪ ⋃ i, A i := by
    ext x
    constructor
    · intro hx
      obtain ⟨z,hx⟩ := mem_iUnion.mp hx
      obtain ⟨j,_,hx|hx⟩ := part _ x hx
      · exact Or.inl (mem_iUnion.mpr ⟨j,hx⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨j,hx⟩)
    · intro hx
      have : ∃ j, x ∈ B j ∪ A j := by
        rcases hx with hx|hx <;> obtain ⟨j,hx⟩ := mem_iUnion.mp hx
        · exact ⟨j,Or.inl hx⟩
        · exact ⟨j,Or.inr hx⟩
      obtain ⟨j,hx⟩ := this
      let q := Quotient.mk (orbits s) j
      obtain ⟨k,hk,ej⟩ := orbits_iterate s hs (i := q.out) (j := j) (Quotient.out_eq q)
      refine mem_iUnion.mpr ⟨σ.symm q,?_⟩
      rw [Equiv.apply_symm_apply]
      exact mem_iUnion.mpr ⟨⟨k,hk⟩,ej ▸ hx⟩
  refine ⟨σ,fun z => P (σ z),fun z w h => disj (σ.injective.ne h),
    fun z => cycle_circle s hs B A l r hB hA dB dA only _,e,fun z x => ⟨part _ x,?_⟩⟩
  rintro ⟨j,ej,hx⟩
  obtain ⟨k,hk,rfl⟩ := orbits_iterate s hs (i := (σ z).out) (j := j)
    ((Quotient.out_eq (σ z)).trans ej.symm)
  exact mem_iUnion.mpr ⟨⟨k,hk⟩,hx⟩

/-- The union of the cyclic chains is a family of circles, one per cycle. -/
theorem joined_circles {D : Type} [Finite D] (s : D → D) (hs : Function.Injective s)
    (B A : D → Set ExteriorAmbient) (l r : D → ExteriorAmbient)
    (hB : ∀ i, simpleArc (B i) (l i) (r i)) (hA : ∀ i, simpleArc (A i) (r i) (l (s i)))
    (dB : Pairwise fun i j => Disjoint (B i) (B j)) (dA : Pairwise fun i j => Disjoint (A i) (A j))
    (only : ∀ i j, ∀ x ∈ A i, x ∈ B j → x = r i ∨ x = l (s i)) {b : ℕ} [NeZero b]
    (hb : Nat.card (Quotient (orbits s)) = b) :
    Nonempty ((Fin b × Circle) ≃ₜ ↥((⋃ i, B i) ∪ ⋃ i, A i)) := by
  obtain ⟨_,P,disj,circ,e,_⟩ := joined_circle_family s hs B A l r hB hA dB dA only hb
  obtain ⟨f⟩ := polygon_circle_family (b := b) P disj circ
  exact ⟨f.trans (Homeomorph.setCongr e)⟩

end SteklovLean.Realization.Finite
