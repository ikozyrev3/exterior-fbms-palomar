module

public import SteklovLean.Realization.Finite.ArticleClosedPrimitive

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.FinitePunctureCompactness
end SteklovLean.FinitePunctureCompactness
namespace SteklovLean.FinitePunctureHausdorff
end SteklovLean.FinitePunctureHausdorff
namespace SteklovLean.FinitePunctureOpenCharts
end SteklovLean.FinitePunctureOpenCharts
namespace SteklovLean.FinitePunctureTopology
end SteklovLean.FinitePunctureTopology
namespace SteklovLean.FinitePunctureValueGluing
end SteklovLean.FinitePunctureValueGluing

@[expose] public section

noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder isCompact_time_truncation)
open FinitePunctureCompactness FinitePunctureHausdorff
open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureOpenCharts

open CartesianCap
variable {X : Type} [TopologicalSpace X] {G : Type*} [AddCommGroup G]
  {F : ∀ {x y : X}, Path x y → G} {S T : Set X} {f g : X → G}

theorem primitive_offset (hf : pathPrimitive F f S) (hg : pathPrimitive F g T)
    {P : Set X} (h : IsPathConnected P) (sub : P ⊆ S ∩ T)
    {x y : X} (hx : x ∈ P) (hy : y ∈ P) : f x - g x = f y - g y := by
  obtain ⟨p,hp⟩ := h.joinedIn x hx y hy
  have e := (hf p (fun t => (sub (hp t)).1)).symm.trans (hg p (fun t => (sub (hp t)).2))
  calc
    _ = f y - g x - (f y - f x) := by abel
    _ = _ := by rw [e]; abel

theorem primitive_shift (hf : pathPrimitive F f S) (c : G) :
    pathPrimitive F (fun x => f x + c) S := by
  intro x y p hp
  exact (hf p hp).trans (add_sub_add_right_eq_sub _ _ _).symm

theorem primitive_glue {J : Type} (S : J → Set X) (f : J → X → G)
    (hf : ∀ i, pathPrimitive F (f i) (S i))
    (agree : ∀ i j x, x ∈ S i → x ∈ S j → f i x = f j x) :
    ∃ k, (∀ i, pathPrimitive F k (S i)) ∧ ∀ i x, x ∈ S i → k x = f i x := by
  classical
  let k := fun x => if h : ∃ i, x ∈ S i then f h.choose x else 0
  have eq (i x) (hx : x ∈ S i) : k x = f i x := by
    have h : ∃ j, x ∈ S j := ⟨i,hx⟩
    rw [show k x = f h.choose x from dite_eq_left h]
    exact agree _ _ _ h.choose_spec hx
  refine ⟨k,?_,eq⟩
  intro i x y p hp
  rw [eq i x (p.source ▸ hp 0),eq i y (p.target ▸ hp 1)]
  exact hf i p hp

variable {b : ℕ} [NeZero b]

def bandLadder (S T : Set X) (B D : ZMod b → Set X) :=
  Disjoint S T ∧ (Pairwise fun i j => Disjoint (B i) (B j)) ∧
  (Pairwise fun i j => Disjoint (D i) (D j)) ∧
  (∀ i, IsPathConnected (S ∩ B i) ∧ IsPathConnected (T ∩ B i)) ∧
  ∀ i, ∃ R Q P W : Set X,
    IsPathConnected R ∧ IsPathConnected Q ∧ IsPathConnected P ∧ IsPathConnected W ∧
    R ⊆ S ∩ D i ∧ Q ⊆ T ∩ D i ∧ P ⊆ B i ∩ D i ∧ W ⊆ B (i+1) ∩ D i ∧
    (R ∩ P).Nonempty ∧ (Q ∩ P).Nonempty ∧ (R ∩ W).Nonempty ∧ (Q ∩ W).Nonempty ∧
    D i ∩ (S ∪ T ∪ ⋃ j, B j) ⊆ R ∪ Q ∪ P ∪ W

theorem band_offsets {B D : ZMod b → Set X} (h : bandLadder S T B D)
    (hf : pathPrimitive F f S) (hg : pathPrimitive F g T)
    (u v : ZMod b → X → G) (hu : ∀ i, pathPrimitive F (u i) (B i))
    (hv : ∀ i, pathPrimitive F (v i) (D i)) :
    ∃ (a : ZMod b → G) (d : G), (∀ i x, x ∈ S ∩ B i → u i x + a i = f x) ∧
      ∀ i x, x ∈ T ∩ B i → u i x + a i = g x + d := by
  choose p hp using fun i => (h.2.2.2.1 i).1.nonempty
  choose q hq using fun i => (h.2.2.2.1 i).2.nonempty
  let a := fun i => f (p i) - u i (p i)
  let c := fun i => g (q i) - u i (q i)
  have left (i x) (hx : x ∈ S ∩ B i) : f x - u i x = a i :=
    primitive_offset hf (hu i) (h.2.2.2.1 i).1 Subset.rfl hx (hp i)
  have right (i x) (hx : x ∈ T ∩ B i) : g x - u i x = c i :=
    primitive_offset hg (hu i) (h.2.2.2.1 i).2 Subset.rfl hx (hq i)
  have step (i) : a i - c i = a (i+1) - c (i+1) := by
    obtain ⟨R,Q,P,W,hr,hq',hp',hw,sr,sq,sp,sw,⟨x,xr,xp⟩,⟨y,yq,yp⟩,
      ⟨z,zr,zw⟩,⟨t,tq,tw⟩,_⟩ := h.2.2.2.2 i
    have e₁ := primitive_offset hf (hv i) hr sr xr zr
    have e₂ := primitive_offset hg (hv i) hq' sq yq tq
    have e₃ := primitive_offset (hu i) (hv i) hp' sp xp yp
    have e₄ := primitive_offset (hu (i+1)) (hv i) hw sw zw tw
    rw [← left i x ⟨(sr xr).1,(sp xp).1⟩,← right i y ⟨(sq yq).1,(sp yp).1⟩,
      ← left (i+1) z ⟨(sr zr).1,(sw zw).1⟩,← right (i+1) t ⟨(sq tq).1,(sw tw).1⟩]
    calc
      _ = (f x - v i x) - (g y - v i y) - (u i x - v i x) + (u i y - v i y) := by abel
      _ = _ := by rw [e₁,e₂,e₃,sub_add_cancel]; exact (by
        rw [show f z - u (i+1) z - (g t - u (i+1) t) =
          (f z - v i z) - (g t - v i t) - (u (i+1) z - v i z) + (u (i+1) t - v i t) by abel,
          e₄,sub_add_cancel])
  have const (n : ℕ) : a n - c n = a 0 - c 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ,← step,ih]
  refine ⟨a,a 0 - c 0,fun i x hx => ?_,fun i x hx => ?_⟩
  · rw [← left i x hx]; abel
  have e := const i.val
  rw [ZMod.natCast_zmod_val] at e
  rw [← e,← right i x hx]
  abel

def bandPart (S T : Set X) (B : ZMod b → Set X) : Fin 2 ⊕ ZMod b → Set X :=
  Sum.elim ![S,T] B

theorem band_primitive {B D : ZMod b → Set X} (h : bandLadder S T B D)
    (hf : pathPrimitive F f S) (hg : pathPrimitive F g T)
    (u v : ZMod b → X → G) (hu : ∀ i, pathPrimitive F (u i) (B i))
    (hv : ∀ i, pathPrimitive F (v i) (D i)) :
    ∃ k, ∀ i, pathPrimitive F k (Sum.elim (bandPart S T B) D i) := by
  obtain ⟨a,d,hl,hr⟩ := band_offsets h hf hg u v hu hv
  let w : Fin 2 ⊕ ZMod b → X → G :=
    Sum.elim ![f,fun x => g x + d] (fun i x => u i x + a i)
  let L := bandPart S T B
  have hw (i) : pathPrimitive F (w i) (L i) := by
    rcases i with i|i
    · fin_cases i
      · exact hf
      exact primitive_shift hg d
    exact primitive_shift (hu i) _
  have agree (i j x) (hi : x ∈ L i) (hj : x ∈ L j) : w i x = w j x := by
    rcases i with i|i <;> rcases j with j|j
    · fin_cases i <;> fin_cases j
      · rfl
      · exact (disjoint_left.mp h.1 hi hj).elim
      · exact (disjoint_left.mp h.1 hj hi).elim
      rfl
    · fin_cases i
      · exact (hl j x ⟨hi,hj⟩).symm
      exact (hr j x ⟨hi,hj⟩).symm
    · fin_cases j
      · exact hl i x ⟨hj,hi⟩
      exact hr i x ⟨hj,hi⟩
    by_cases e : i = j
    · rw [e]
    exact (disjoint_left.mp (h.2.1 e) hi hj).elim
  obtain ⟨k,hk,_⟩ := primitive_glue L w hw agree
  have shift (i) : ∃ c, ∀ x ∈ D i ∩ (S ∪ T ∪ ⋃ j, B j), k x - v i x = c := by
    obtain ⟨R,Q,P,W,r,q,p,m,sr,sq,sp,sw,⟨x,xr,xp⟩,⟨y,yq,yp⟩,⟨z,zr,zw⟩,_,sub⟩ :=
      h.2.2.2.2 i
    have hR {a b : X} := primitive_offset (x := a) (y := b) (hk (.inl 0)) (hv i) r sr
    have hQ {a b : X} := primitive_offset (x := a) (y := b) (hk (.inl 1)) (hv i) q sq
    have hP {a b : X} := primitive_offset (x := a) (y := b) (hk (.inr i)) (hv i) p sp
    have hW {a b : X} := primitive_offset (x := a) (y := b) (hk (.inr (i+1))) (hv i) m sw
    refine ⟨k x - v i x,?_⟩
    intro t ht
    rcases sub ht with ((ht|ht)|ht)|ht
    · exact hR ht xr
    · exact (hQ ht yq).trans (hP yp xp)
    · exact hP ht xp
    exact (hW ht zw).trans (hR zr xr)
  choose c hc using shift
  let m := Sum.elim (fun _ : Fin 2 ⊕ ZMod b => k) (fun i x => v i x + c i)
  have hm (i) : pathPrimitive F (m i) (Sum.elim L D i) := by
    rcases i with j|j
    · exact hk j
    exact primitive_shift (hv j) _
  have cross (i j x) (hi : x ∈ L i) (hj : x ∈ D j) : k x = v j x + c j := by
    rw [← hc j x ⟨hj,?_⟩]
    · abel
    rcases i with i|i
    · fin_cases i
      · exact .inl (.inl hi)
      exact .inl (.inr hi)
    exact .inr (mem_iUnion.mpr ⟨i,hi⟩)
  suffices e : ∀ i j x, x ∈ Sum.elim L D i → x ∈ Sum.elim L D j → m i x = m j x by
    obtain ⟨k',h',_⟩ := primitive_glue _ _ hm e
    exact ⟨k',h'⟩
  rintro (i|i) (j|j) x hi hj
  · rfl
  · exact cross i j x hi hj
  · exact (cross j i x hj hi).symm
  by_cases e : i = j
  · rw [e]
  exact (disjoint_left.mp (h.2.2.1 e) hi hj).elim

def cappedBandPart (S T : Set X) (B D : ZMod b → Set X) :=
  Sum.elim (bandPart S T B) D

theorem band_rank_zero (Y : TopCat.{0}) [ChartedSpace (ℝ × ℝ) Y] [CompactSpace Y]
    {S T : Set Y} {B D : ZMod b → Set Y} (h : bandLadder S T B D)
    (pieces : ∀ i, let P := cappedBandPart S T B D i
                   IsClosed P ∧ LocallyPathConnectedSpace P ∧ ContractibleSpace P)
    (cov : ∀ x, ∃ i, x ∈ cappedBandPart S T B D i) :
    firstRationalRank Y = 0 := by
  refine rank_zero_closed_cover Y (cappedBandPart S T B D) (fun i => (pieces i).1)
    (fun i => (pieces i).2.1) cov ?_
  intro H _ A add hom
  have ex (i) : ∃ f, pathPrimitive A f (cappedBandPart S T B D i) := by
    let P := cappedBandPart S T B D i
    have cp : ContractibleSpace P := (pieces i).2.2
    obtain ⟨x⟩ := (inferInstance : Nonempty ↥P)
    obtain ⟨f,_,hf⟩ := patch_primitive A add hom P cp x x.property
    exact ⟨f,hf⟩
  choose f hf using ex
  exact band_primitive h (hf (.inl (.inl 0))) (hf (.inl (.inl 1)))
    (fun i => f (.inl (.inr i))) (fun i => f (.inr i))
    (fun i => hf (.inl (.inr i))) (fun i => hf (.inr i))

end SteklovLean.Realization.Finite.BridgeScale
