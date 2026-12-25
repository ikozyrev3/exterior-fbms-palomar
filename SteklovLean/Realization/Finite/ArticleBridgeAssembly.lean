module

public import SteklovLean.Realization.Finite.ArticleForcedAttachment

@[expose] public section

/-! Simultaneous attachment of the forced bridges. The angular spaces may
vary with the centre, so intervals and circles occur in the same union. -/
noncomputable section
open Set Topology
set_option autoImplicit false
namespace SteklovLean.Realization.Finite.BridgeScale

variable {ι : Type} {A : ι → Type}
    (F : ∀ i, Icc (0:ℝ) 1 × A i → ExteriorAmbient)

def bridgeFamilyMap (p : Icc (0:ℝ) 1 × (Σ i, A i)) :=
  F p.2.1 (p.1,p.2.2)

theorem bridgeFamily_range : range (bridgeFamilyMap F) = ⋃ i, range (F i) := by
  ext x
  constructor
  · rintro ⟨⟨u,⟨i,φ⟩⟩,rfl⟩
    exact mem_iUnion.mpr ⟨i,⟨(u,φ),rfl⟩⟩
  · intro h
    obtain ⟨i,⟨u,φ⟩,rfl⟩ := mem_iUnion.mp h
    exact ⟨(u,⟨i,φ⟩),rfl⟩

variable [∀ i, TopologicalSpace (A i)]

theorem bridgeFamily_continuous (h : ∀ i, Continuous (F i)) :
    Continuous (bridgeFamilyMap F) := by
  let G := fun p : Σ i, A i × Icc (0:ℝ) 1 => F p.1 p.2.swap
  have hg : Continuous G := continuous_sigma fun i => (h i).comp continuous_swap
  let e : (Σ i, A i) × Icc (0:ℝ) 1 ≃ₜ Σ i, A i × Icc (0:ℝ) 1 :=
    Homeomorph.sigmaProdDistrib
  exact hg.comp (e.continuous.comp continuous_swap)

variable [Finite ι] [∀ i, CompactSpace (A i)]

theorem bridgeFamily_embedding (h : ∀ i, IsClosedEmbedding (F i))
    (hd : Pairwise fun i j => Disjoint (range (F i)) (range (F j))) :
    IsClosedEmbedding (bridgeFamilyMap F) := by
  apply (bridgeFamily_continuous F (fun i => (h i).continuous)).isClosedEmbedding
  rintro ⟨u,⟨i,φ⟩⟩ ⟨v,⟨j,ψ⟩⟩ e
  change F i (u,φ) = F j (v,ψ) at e
  have hij : i = j := by
    by_contra ne
    exact disjoint_left.mp (hd ne) (mem_range_self (u,φ)) ⟨(v,ψ),e.symm⟩
  subst j
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj ((h i).injective e)
  rfl

theorem bridgeFamily_attach {S : Set ExteriorAmbient} (hS : IsClosed S)
    (h : ∀ i, IsClosedEmbedding (F i))
    (hd : Pairwise fun i j => Disjoint (range (F i)) (range (F j)))
    (hi : ∀ i, range (F i) ∩ S = range (endEdge (F i)) ∪ range (startEdge (F i))) :
    realizesAttachment S (⋃ i, range (F i))
      (fun p : Σ i, A i => startEdge (F p.1) p.2)
      (fun p : Σ i, A i => endEdge (F p.1) p.2) (bridgeFamilyMap F) := by
  refine attach_closed hS (bridgeFamily_embedding F h hd) (bridgeFamily_range F) rfl rfl ?_
  ext x
  rw [iUnion_inter]
  constructor
  · intro hx
    obtain ⟨i,hx⟩ := mem_iUnion.mp hx
    rw [hi i] at hx
    rcases hx with ⟨φ,rfl⟩ | ⟨φ,rfl⟩
    · exact Or.inl ⟨⟨i,φ⟩,rfl⟩
    · exact Or.inr ⟨⟨i,φ⟩,rfl⟩
  · rintro (⟨⟨i,φ⟩,rfl⟩ | ⟨⟨i,φ⟩,rfl⟩)
    · exact mem_iUnion.mpr ⟨i,by rw [hi]; exact Or.inl ⟨φ,rfl⟩⟩
    · exact mem_iUnion.mpr ⟨i,by rw [hi]; exact Or.inr ⟨φ,rfl⟩⟩

theorem attachment_edges {D : Type} [TopologicalSpace D]
    {S P : Set ExteriorAmbient} {l r : D → ExteriorAmbient}
    {G : Icc (0:ℝ) 1 × D → ExteriorAmbient}
    (hl : ∀ φ, l φ ∈ S) (hr : ∀ φ, r φ ∈ S)
    (h : realizesAttachment S P l r G) :
    startEdge G = l ∧ endEdge G = r := by
  obtain ⟨e,el,er⟩ := h
  constructor <;> funext φ
  · let x : S := ⟨_,hl φ⟩
    have H := congrArg (fun q => (e q).val)
      (Quot.sound (endRelation.left (S := S) (l := l) (r := r) φ x rfl))
    rw [el,er] at H
    exact H.symm
  · let x : S := ⟨_,hr φ⟩
    have H := congrArg (fun q => (e q).val)
      (Quot.sound (endRelation.right (S := S) (l := l) (r := r) φ x rfl))
    rw [el,er] at H
    exact H.symm

/-- No finiteness or separation hypothesis on the sheets is needed to
read off the exact intersection from an attachment homeomorphism. -/
theorem attachment_inter {D : Type} [TopologicalSpace D]
    {S P : Set ExteriorAmbient} {l r : D → ExteriorAmbient}
    {G : Icc (0:ℝ) 1 × D → ExteriorAmbient}
    (hl : ∀ φ, l φ ∈ S) (hr : ∀ φ, r φ ∈ S)
    (h : realizesAttachment S P l r G) :
    range G ∩ S = range (endEdge G) ∪ range (startEdge G) := by
  obtain ⟨L,R⟩ := attachment_edges hl hr h
  obtain ⟨e,el,er⟩ := h
  have cross (x : S) (p) (hp : G p = x.val) : p.1.val = 0 ∨ p.1.val = 1 := by
    let f : ↥S ⊕ (Icc (0:ℝ) 1 × D) → Prop :=
      Sum.elim (fun _ => True) (fun q => q.1.val = 0 ∨ q.1.val = 1)
    have glue : ∀ u v, endRelation S l r u v → f u = f v := by
      intro u v huv
      cases huv <;> simp [f]
    have eq := e.injective (show e (Quot.mk _ (.inl x)) = e (Quot.mk _ (.inr p)) from
      Subtype.ext ((el x).trans (hp.symm.trans (er p).symm)))
    exact Eq.mp (congrArg (Quot.lift f glue) eq) trivial
  ext y
  constructor
  · rintro ⟨⟨⟨u,φ⟩,rfl⟩,hy⟩
    rcases cross ⟨_,hy⟩ (u,φ) rfl with hu | hu
    · have eu : u = ⟨0,by simp⟩ := Subtype.ext hu
      subst u
      exact Or.inr ⟨φ,rfl⟩
    · have eu : u = ⟨1,by simp⟩ := Subtype.ext hu
      subst u
      exact Or.inl ⟨φ,rfl⟩
  · rintro (⟨φ,rfl⟩ | ⟨φ,rfl⟩)
    · refine ⟨⟨(⟨1,by simp⟩,φ),rfl⟩,?_⟩
      rw [R]
      exact hr φ
    · refine ⟨⟨(⟨0,by simp⟩,φ),rfl⟩,?_⟩
      rw [L]
      exact hl φ

theorem assemble_attachments {S : Set ExteriorAmbient} (hS : IsClosed S)
    (h : ∀ i, IsClosedEmbedding (F i))
    (hd : Pairwise fun i j => Disjoint (range (F i)) (range (F j)))
    {P : ι → Set ExteriorAmbient} (l r : ∀ i, A i → ExteriorAmbient)
    (hl : ∀ i φ, l i φ ∈ S) (hr : ∀ i φ, r i φ ∈ S)
    (hi : ∀ i, realizesAttachment S (P i) (l i) (r i) (F i)) :
    realizesAttachment S (⋃ i, range (F i))
      (fun p : Σ i, A i => startEdge (F p.1) p.2)
      (fun p : Σ i, A i => endEdge (F p.1) p.2) (bridgeFamilyMap F) :=
  bridgeFamily_attach F hS h hd (fun i => attachment_inter (hl i) (hr i) (hi i))

omit [Finite ι] [∀ i, CompactSpace (A i)] [∀ i, TopologicalSpace (A i)] in
/-- The sheet indices run from zero to n. One bridge across each
interface suffices, and all remaining bridges need only meet a sheet. -/
theorem assembly_pathConnected {n : ℕ} (S : Fin (n+1) → Set ExteriorAmbient)
    (hS : ∀ i, IsPathConnected (S i)) (hF : ∀ j, IsPathConnected (range (F j)))
    (ht : ∀ j, ∃ i, (S i ∩ range (F j)).Nonempty)
    (hstep : ∀ i : Fin n, ∃ j, (S i.castSucc ∩ range (F j)).Nonempty ∧
      (S i.succ ∩ range (F j)).Nonempty) :
    IsPathConnected ((⋃ i, S i) ∪ ⋃ j, range (F j)) := by
  let M := (⋃ i, S i) ∪ ⋃ j, range (F j)
  have subS (i) : S i ⊆ M := (subset_iUnion S i).trans subset_union_left
  have subF (j) : range (F j) ⊆ M :=
    (subset_iUnion (fun j => range (F j)) j).trans subset_union_right
  obtain ⟨x,hx⟩ := (hS 0).nonempty
  have reach (i : Fin (n+1)) : ∀ y ∈ S i, JoinedIn M x y := by
    induction i using Fin.induction with
    | zero => exact fun y hy => ((hS 0).joinedIn _ hx y hy).mono (subS 0)
    | succ i ih =>
      obtain ⟨j,⟨u,hu,huj⟩,v,hv,hvj⟩ := hstep i
      intro y hy
      exact ((ih u hu).trans (((hF j).joinedIn u huj v hvj).mono (subF j))).trans
        (((hS i.succ).joinedIn v hv y hy).mono (subS i.succ))
  refine ⟨x,subS 0 hx,?_⟩
  rintro y (hy | hy)
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    exact reach i y hi
  · obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    obtain ⟨i,u,hu,huj⟩ := ht j
    exact (reach i u hu).trans (((hF j).joinedIn u huj y hj).mono (subF j))


end SteklovLean.Realization.Finite.BridgeScale
