module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Topology.Homotopy.Lifting
public import SteklovLean.Realization.Finite.ArticleBandPrimitive
public import SteklovLean.Realization.Finite.StackingDistinctRibbon

@[expose] public section

/-! Real periods on a surface covered by sheets, bands and boundary caps.

A period has a primitive on every piece. The jumps of the primitives across the
bands determine the period up to exact ones, and their signed sums vanish along
every boundary cycle. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
namespace SteklovLean.Realization.Finite.BridgeScale
open DistinctRibbon

/-- Path connected sets on which every real period has a primitive. -/
def primitiveSet {Y : Type} [TopologicalSpace Y] (S : Set Y) : Prop :=
  IsPathConnected S ∧ ∀ F : ∀ {x y : Y}, Path x y → ℝ,
    (∀ {x y z : Y} (p : Path x y) (q : Path y z), F (p.trans q) = F p + F q) →
    (∀ {x y : Y} (p q : Path x y), p.Homotopic q → F p = F q) → ∃ f, pathPrimitive F f S

/-- Sheets `U`, bands `B` and caps `C`. The band `e` joins the sheets `st e false`
and `st e true`. The boundary cycle runs along the edge `Ed d` of a band, then
along the rim arc `A d` of a sheet, then along the next edge `Ed (s d)`. -/
structure RibbonCover {Y : Type} [TopologicalSpace Y] {V E D : Type} (st : E → Bool → V)
    (s : D → D) (band : D → E) (rev : D → Bool) (U : V → Set Y) (B : E → Set Y)
    (C : Quotient (orbits s) → Set Y) (Ed A : D → Set Y) : Prop where
  U_disj : Pairwise fun v w => Disjoint (U v) (U w)
  B_disj : Pairwise fun e f => Disjoint (B e) (B f)
  C_disj : Pairwise fun p q => Disjoint (C p) (C q)
  U_prim : ∀ v, primitiveSet (U v)
  B_prim : ∀ e, primitiveSet (B e)
  C_prim : ∀ q, primitiveSet (C q)
  st_ne : ∀ e, st e false ≠ st e true
  joint : ∀ e c, IsPathConnected (U (st e c) ∩ B e)
  only : ∀ e v, (U v ∩ B e).Nonempty → ∃ c, v = st e c
  edge : ∀ d, IsPathConnected (Ed d) ∧ Ed d ⊆ B (band d) ∩ C (Quotient.mk _ d)
  rim : ∀ d, IsPathConnected (A d) ∧ A d ⊆ U (st (band d) (!rev d)) ∩ C (Quotient.mk _ d)
  turn : ∀ d, (Ed d ∩ A d).Nonempty ∧ (A d ∩ Ed (s d)).Nonempty
  next : ∀ d, st (band (s d)) (rev (s d)) = st (band d) (!rev d)
  capB : ∀ q e x, x ∈ C q → x ∈ B e → ∃ d, Quotient.mk _ d = q ∧ band d = e ∧ x ∈ Ed d
  capU : ∀ q v x, x ∈ C q → x ∈ U v →
    ∃ d, Quotient.mk _ d = q ∧ st (band d) (!rev d) = v ∧ x ∈ A d
  cover : ∃ (J : Type) (_ : Finite J) (S : J → Set Y),
    (∀ j, IsClosed (S j) ∧ LocallyPathConnectedSpace (S j)) ∧ (∀ x, ∃ j, x ∈ S j) ∧
    ∀ j, (∃ v, S j ⊆ U v) ∨ (∃ e, S j ⊆ B e) ∨ ∃ q, S j ⊆ C q

variable {Y : Type} [TopologicalSpace Y] {V E D : Type} {st : E → Bool → V}
  {s : D → D} {band : D → E} {rev : D → Bool} {U : V → Set Y} {B : E → Set Y}
  {C : Quotient (orbits s) → Set Y} {Ed A : D → Set Y}

/-- `y` is the family of jumps of some primitives of `F` across the bands. -/
def bandJumps (st : E → Bool → V) (U : V → Set Y) (B : E → Set Y)
    (F : ∀ {x y : Y}, Path x y → ℝ) (y : E → ℝ) : Prop :=
  ∃ (f : V → Y → ℝ) (u : E → Y → ℝ) (o : E → Bool → ℝ),
    (∀ v, pathPrimitive F (f v) (U v)) ∧ (∀ e, pathPrimitive F (u e) (B e)) ∧
    (∀ e c x, x ∈ U (st e c) → x ∈ B e → f (st e c) x = u e x + o e c) ∧
    ∀ e, y e = o e true - o e false

theorem bandJumps.add {F G : ∀ {x y : Y}, Path x y → ℝ} {y z : E → ℝ}
    (h : bandJumps st U B F y) (g : bandJumps st U B G z) :
    bandJumps st U B (fun p => F p + G p) (y+z) := by
  obtain ⟨f,u,o,h1,h2,h3,h4⟩ := h
  obtain ⟨f',u',o',g1,g2,g3,g4⟩ := g
  refine ⟨fun v x => f v x + f' v x,fun e x => u e x + u' e x,fun e c => o e c + o' e c,
    ?_,?_,?_,?_⟩
  · intro v x y p hp
    change F p + G p = _
    have a : F p = f v y - f v x := h1 v p hp
    have b : G p = f' v y - f' v x := g1 v p hp
    rw [a,b]
    ring
  · intro v x y p hp
    change F p + G p = _
    have a : F p = u v y - u v x := h2 v p hp
    have b : G p = u' v y - u' v x := g2 v p hp
    rw [a,b]
    ring
  · intro e c x hx hb
    change f _ x + f' _ x = _
    rw [h3 e c x hx hb,g3 e c x hx hb]
    ring
  · intro e
    change y e + z e = _
    rw [h4,g4]
    ring

theorem bandJumps.smul {F : ∀ {x y : Y}, Path x y → ℝ} {y : E → ℝ}
    (h : bandJumps st U B F y) (t : ℝ) : bandJumps st U B (fun p => t * F p) (t • y) := by
  obtain ⟨f,u,o,h1,h2,h3,h4⟩ := h
  refine ⟨fun v x => t * f v x,fun e x => t * u e x,fun e c => t * o e c,?_,?_,?_,?_⟩
  · intro v x y p hp
    change t * F p = _
    have a : F p = f v y - f v x := h1 v p hp
    rw [a]
    ring
  · intro v x y p hp
    change t * F p = _
    have a : F p = u v y - u v x := h2 v p hp
    rw [a]
    ring
  · intro e c x hx hb
    change t * f _ x = _
    rw [h3 e c x hx hb]
    ring
  · intro e
    change t * y e = _
    rw [h4]
    ring

/-- Moving the primitives of the sheets by constants. -/
theorem bandJumps.shift {F : ∀ {x y : Y}, Path x y → ℝ} {y : E → ℝ}
    (h : bandJumps st U B F y) (k : V → ℝ) :
    bandJumps st U B F (fun e => y e + (k (st e true) - k (st e false))) := by
  obtain ⟨f,u,o,h1,h2,h3,h4⟩ := h
  refine ⟨fun v x => f v x + k v,u,fun e c => o e c + k (st e c),
    fun v => primitive_shift (h1 v) (k v),h2,?_,?_⟩
  · intro e c x hx hb
    change f _ x + _ = _
    rw [h3 e c x hx hb]
    ring
  · intro e
    change y e + _ = _
    rw [h4]
    ring

namespace RibbonCover
variable (H : RibbonCover st s band rev U B C Ed A)
include H

theorem exists_jumps (F : ∀ {x y : Y}, Path x y → ℝ)
    (add : ∀ {x y z : Y} (p : Path x y) (q : Path y z), F (p.trans q) = F p + F q)
    (hom : ∀ {x y : Y} (p q : Path x y), p.Homotopic q → F p = F q) :
    ∃ y, bandJumps st U B F y := by
  choose f hf using fun v => (H.U_prim v).2 F add hom
  choose u hu using fun e => (H.B_prim e).2 F add hom
  choose z hz using fun e c => (H.joint e c).nonempty
  refine ⟨_,f,u,fun e c => f (st e c) (z e c) - u e (z e c),hf,hu,?_,fun _ => rfl⟩
  intro e c x hx hb
  have := primitive_offset (hf (st e c)) (hu e) (H.joint e c) Subset.rfl ⟨hx,hb⟩ (hz e c)
  linarith

/-- The jumps relate the offsets to a cap primitive along two consecutive edges. -/
theorem cap_step {F : ∀ {x y : Y}, Path x y → ℝ} {f : V → Y → ℝ} {u : E → Y → ℝ}
    {o : E → Bool → ℝ} (hf : ∀ v, pathPrimitive F (f v) (U v))
    (hu : ∀ e, pathPrimitive F (u e) (B e))
    (ho : ∀ e c x, x ∈ U (st e c) → x ∈ B e → f (st e c) x = u e x + o e c)
    {w : Quotient (orbits s) → Y → ℝ} (hw : ∀ q, pathPrimitive F (w q) (C q)) :
    ∃ c : D → ℝ, (∀ d, ∀ x ∈ Ed d, u (band d) x = w (Quotient.mk _ d) x + c d) ∧
      (∀ d, ∀ x ∈ A d, f (st (band d) (!rev d)) x =
        w (Quotient.mk _ d) x + (c d + o (band d) (!rev d))) ∧
      ∀ d, c d + o (band d) (!rev d) = c (s d) + o (band (s d)) (rev (s d)) := by
  choose z hz using fun d => (H.turn d).1
  choose z' hz' using fun d => (H.turn d).2
  let c := fun d => u (band d) (z d) - w (Quotient.mk _ d) (z d)
  have h1 (d) (x) (hx : x ∈ Ed d) : u (band d) x = w (Quotient.mk _ d) x + c d := by
    have := primitive_offset (hu (band d)) (hw (Quotient.mk _ d)) (H.edge d).1 (H.edge d).2
      hx (hz d).1
    simp only [c]
    linarith
  have h2 (d) (x) (hx : x ∈ A d) : f (st (band d) (!rev d)) x =
      w (Quotient.mk _ d) x + (c d + o (band d) (!rev d)) := by
    have e := primitive_offset (hf (st (band d) (!rev d))) (hw (Quotient.mk _ d)) (H.rim d).1
      (H.rim d).2 hx (hz d).2
    have e2 := ho (band d) (!rev d) (z d) ((H.rim d).2 (hz d).2).1 ((H.edge d).2 (hz d).1).1
    simp only [c]
    linarith
  refine ⟨c,h1,h2,fun d => ?_⟩
  have m1 := h2 d (z' d) (hz' d).1
  have m2 := h1 (s d) (z' d) (hz' d).2
  have mem := ((H.rim d).2 (hz' d).1).1
  rw [← H.next d] at mem m1
  have m3 := ho _ _ _ mem ((H.edge (s d)).2 (hz' d).2).1
  have q : Quotient.mk (orbits s) (s d) = Quotient.mk (orbits s) d :=
    (Quotient.sound (Relation.EqvGen.rel d (s d) rfl)).symm
  rw [q] at m2
  linarith

/-- The signed jumps add up to zero along every boundary cycle. -/
theorem cycle_relation [Fintype D] [DecidableEq (Quotient (orbits s))] (hs : Function.Bijective s)
    {F : ∀ {x y : Y}, Path x y → ℝ}
    (add : ∀ {x y z : Y} (p : Path x y) (q : Path y z), F (p.trans q) = F p + F q)
    (hom : ∀ {x y : Y} (p q : Path x y), p.Homotopic q → F p = F q)
    {y : E → ℝ} (h : bandJumps st U B F y) (q : Quotient (orbits s)) :
    ∑ d, (if Quotient.mk (orbits s) d = q then (if rev d then -y (band d) else y (band d)) else 0)
      = 0 := by
  obtain ⟨f,u,o,hf,hu,ho,hy⟩ := h
  choose w hw using fun q => (H.C_prim q).2 F add hom
  obtain ⟨c,_,_,hc⟩ := H.cap_step hf hu ho hw
  let g := fun d => if Quotient.mk (orbits s) d = q then c d + o (band d) (rev d) else 0
  have eq (d) : (if Quotient.mk (orbits s) d = q then
      (if rev d then -y (band d) else y (band d)) else 0) = g (s d) - g d := by
    have q' : Quotient.mk (orbits s) (s d) = Quotient.mk (orbits s) d :=
      (Quotient.sound (Relation.EqvGen.rel d (s d) rfl)).symm
    simp only [g,q']
    split_ifs with h1 h2
    · have := hc d
      rw [h2] at this ⊢
      rw [hy]
      simp only [Bool.not_true] at this
      linarith
    · have := hc d
      rw [Bool.not_eq_true] at h2
      rw [h2] at this ⊢
      rw [hy]
      simp only [Bool.not_false] at this
      linarith
    · simp
  rw [Finset.sum_congr rfl fun d _ => eq d,Finset.sum_sub_distrib,hs.sum_comp g,sub_self]

/-- A period without jumps is exact. -/
theorem exact_of_zero [CompactSpace Y] [ChartedSpace (ℝ × ℝ) Y]
    {F : ∀ {x y : Y}, Path x y → ℝ}
    (add : ∀ {x y z : Y} (p : Path x y) (q : Path y z), F (p.trans q) = F p + F q)
    (hom : ∀ {x y : Y} (p q : Path x y), p.Homotopic q → F p = F q)
    (h : bandJumps st U B F 0) : ∃ g : Y → ℝ, ∀ {x y : Y} (p : Path x y), F p = g y - g x := by
  classical
  obtain ⟨f,u,o,hf,hu,ho,hy⟩ := h
  choose w hw using fun q => (H.C_prim q).2 F add hom
  obtain ⟨c,c1,c2,c3⟩ := H.cap_step hf hu ho hw
  have oe (e b) : o e b = o e false := by
    have := hy e
    simp only [Pi.zero_apply] at this
    cases b
    · rfl
    · linarith
  let k := fun d => c d + o (band d) false
  have ks (d) : k (s d) = k d := by
    have := c3 d
    rw [oe _ (!rev d),oe _ (rev (s d))] at this
    exact this.symm
  have kq (d d') (e : Quotient.mk (orbits s) d = Quotient.mk (orbits s) d') : k d = k d' := by
    have := Quotient.exact e
    change Relation.EqvGen _ d d' at this
    induction this with
    | rel a b h => rw [← show s a = b from h,ks]
    | refl => rfl
    | symm a b h ih => exact (ih (Quotient.sound h).symm.symm).symm
    | trans a b c h1 h2 i1 i2 => exact (i1 (Quotient.sound h1)).trans (i2 (Quotient.sound h2))
  let P : V ⊕ E ⊕ Quotient (orbits s) → Set Y := Sum.elim U (Sum.elim B C)
  let φ : V ⊕ E ⊕ Quotient (orbits s) → Y → ℝ :=
    Sum.elim f (Sum.elim (fun e x => u e x + o e false) fun q x => w q x + k q.out)
  have pr : ∀ i, pathPrimitive F (φ i) (P i) := by
    rintro (v|e|q)
    · exact hf v
    · exact primitive_shift (hu e) _
    · exact primitive_shift (hw q) _
  have ub (v e x) (hx : x ∈ U v) (hb : x ∈ B e) : f v x = u e x + o e false := by
    obtain ⟨b,rfl⟩ := H.only e v ⟨x,hx,hb⟩
    rw [ho e b x hx hb,oe]
  have uc (v q x) (hx : x ∈ U v) (hq : x ∈ C q) : f v x = w q x + k q.out := by
    obtain ⟨d,rfl,rfl,hd⟩ := H.capU q v x hq hx
    rw [c2 d x hd,oe,kq _ d (Quotient.out_eq _)]
  have bc (e q x) (hx : x ∈ B e) (hq : x ∈ C q) : u e x + o e false = w q x + k q.out := by
    obtain ⟨d,rfl,rfl,hd⟩ := H.capB q e x hq hx
    rw [c1 d x hd,kq _ d (Quotient.out_eq _),add_assoc]
  have same {I : Type} {S : I → Set Y} (hS : Pairwise fun i j => Disjoint (S i) (S j))
      {i j x} (hi : x ∈ S i) (hj : x ∈ S j) : i = j := by
    by_contra hne
    exact disjoint_left.mp (hS hne) hi hj
  obtain ⟨g,hg,_⟩ := primitive_glue P φ pr (by
    rintro (v|e|q) (v'|e'|q') x hi hj
    · rw [same H.U_disj hi hj]
    · exact ub _ _ x hi hj
    · exact uc _ _ x hi hj
    · exact (ub _ _ x hj hi).symm
    · rw [same H.B_disj hi hj]
    · exact bc _ _ x hi hj
    · exact (uc _ _ x hj hi).symm
    · exact (bc _ _ x hj hi).symm
    · rw [same H.C_disj hi hj])
  obtain ⟨J,_,S,hS,cov,sub⟩ := H.cover
  refine ⟨g,fun p => primitive_closed_cover F add hom S (fun j => (hS j).1) (fun j => (hS j).2)
    cov g (fun j => ?_) p⟩
  rcases sub j with ⟨v,hv⟩|⟨e,he⟩|⟨q,hq⟩
  · exact fun p hp => hg (.inl v) p fun t => hv (hp t)
  · exact fun p hp => hg (.inr (.inl e)) p fun t => he (hp t)
  · exact fun p hp => hg (.inr (.inr q)) p fun t => hq (hp t)

/-- The jumps of an exact period come from constants on the sheets. -/
theorem jumps_of_exact {F : ∀ {x y : Y}, Path x y → ℝ} {y : E → ℝ} (h : bandJumps st U B F y)
    {g : Y → ℝ} (hg : ∀ {x y : Y} (p : Path x y), F p = g y - g x) :
    ∃ k : V → ℝ, ∀ e, y e = k (st e true) - k (st e false) := by
  obtain ⟨f,u,o,hf,hu,ho,hy⟩ := h
  have all (S : Set Y) : pathPrimitive F g S := fun p _ => hg p
  choose z hz using fun v => (H.U_prim v).1.nonempty
  refine ⟨fun v => f v (z v) - g (z v),fun e => ?_⟩
  obtain ⟨a,ha,ha'⟩ := (H.joint e false).nonempty
  obtain ⟨b,hb,hb'⟩ := (H.joint e true).nonempty
  have e1 := primitive_offset (hf _) (all _) (H.U_prim _).1
    (subset_inter Subset.rfl Subset.rfl) ha (hz _)
  have e2 := primitive_offset (hf _) (all _) (H.U_prim _).1
    (subset_inter Subset.rfl Subset.rfl) hb (hz _)
  have e3 := primitive_offset (hu e) (all _) (H.B_prim e).1
    (subset_inter Subset.rfl Subset.rfl) ha' hb'
  have e4 := ho e false a ha ha'
  have e5 := ho e true b hb hb'
  rw [hy]
  linarith

end RibbonCover
end SteklovLean.Realization.Finite.BridgeScale
