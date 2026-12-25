module

public import SteklovLean.Realization.Finite.ArticleSourceScaleBridgeBoundary
public import SteklovLean.Realization.Finite.StackingDistinctRibbon

@[expose] public section

/-! Computing connected components of a union in the ambient space from
compact connected pieces and their incidences. No parametrization or
injectivity of the individual sheet pieces is needed. -/

noncomputable section
set_option autoImplicit false
open Set Topology
namespace SteklovLean.Realization.Finite.DistinctRibbon

variable {D X : Type} [Finite D] [TopologicalSpace X] [T2Space X]

/-- The quotient by successor steps classifies the connected components
of the literal union. Accidental contacts inside a single orbit are allowed. -/
def ambientEquiv (s : D → D) (P : D → Set X)
    (hk : ∀ i, IsCompact (P i)) (hc : ∀ i, IsConnected (P i))
    (hs : ∀ i, (P i ∩ P (s i)).Nonempty)
    (hsep : ∀ i j, (P i ∩ P j).Nonempty →
      Quotient.mk (orbits s) i = Quotient.mk (orbits s) j) :
    Quotient (orbits s) ≃ ConnectedComponents (↥(⋃ i, P i)) := by
  classical
  let U := ⋃ i, P i
  let A : D → Set U := fun i => Subtype.val ⁻¹' P i
  have hA (i : D) : IsPreconnected (A i) := by
    apply IsInducing.subtypeVal.isPreconnected_image.mp
    rw [show A i = Subtype.val ⁻¹' P i from rfl, Subtype.image_preimage_coe,
      inter_eq_right.mpr (subset_iUnion P i)]
    exact (hc i).2
  let x : D → U := fun i =>
    ⟨(hc i).1.choose, mem_iUnion.mpr ⟨i, (hc i).1.choose_spec⟩⟩
  have hx (i : D) : x i ∈ A i := (hc i).1.choose_spec
  let f := fun i => ConnectedComponents.mk (x i)
  have he (i : D) (y : U) (hy : y ∈ A i) : ConnectedComponents.mk y = f i :=
    ConnectedComponents.coe_eq_coe'.mpr ((hA i).subset_connectedComponent (hx i) hy)
  have hstep (i : D) : f i = f (s i) := by
    obtain ⟨y, hy, hz⟩ := hs i
    let z : U := ⟨y, mem_iUnion.mpr ⟨i, hy⟩⟩
    exact (he i z hy).symm.trans (he _ z hz)
  let q := Quotient.mk (orbits s)
  refine Equiv.ofBijective (Quotient.lift f ?_) ?_
  · intro a b h
    change Relation.EqvGen (fun a b => s a = b) a b at h
    induction h with
    | rel a b hab => subst b; exact hstep a
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ i j => exact i.trans j
  constructor
  · intro a b hab
    obtain ⟨i, rfl⟩ := Quotient.exists_rep a
    obtain ⟨j, rfl⟩ := Quotient.exists_rep b
    change ConnectedComponents.mk (x i) = ConnectedComponents.mk (x j) at hab
    let V := ⋃ k : {k // q k = q j}, A k.val
    have hclosed (k : D) : IsClosed (A k) :=
      (hk k).isClosed.preimage continuous_subtype_val
    have hv : IsClopen V := by
      have hcomp : Vᶜ = ⋃ k : {k // q k ≠ q j}, A k.val := by
        ext y
        constructor
        · intro hy
          obtain ⟨k, hk'⟩ := mem_iUnion.mp y.property
          exact mem_iUnion.mpr ⟨⟨k, fun h => hy (mem_iUnion.mpr ⟨⟨k,h⟩,hk'⟩)⟩, hk'⟩
        · intro hy hz
          obtain ⟨k,hk'⟩ := mem_iUnion.mp hy
          obtain ⟨l,hl⟩ := mem_iUnion.mp hz
          exact k.property ((hsep _ _ ⟨y.val,hk',hl⟩).trans l.property)
      refine ⟨isClosed_iUnion_of_finite (fun k => hclosed k.val), ?_⟩
      rw [← isClosed_compl_iff, hcomp]
      exact isClosed_iUnion_of_finite (fun k => hclosed k.val)
    have hj : x j ∈ V := mem_iUnion.mpr ⟨⟨j,rfl⟩, hx j⟩
    obtain ⟨k,hk'⟩ := mem_iUnion.mp
      (hv.connectedComponent_subset hj (ConnectedComponents.coe_eq_coe'.mp hab))
    exact (hsep _ _ ⟨(x i).val,hx i,hk'⟩).trans k.property
  · intro C
    obtain ⟨y,rfl⟩ := ConnectedComponents.surjective_coe C
    obtain ⟨i,hy⟩ := mem_iUnion.mp y.property
    exact ⟨q i, (he i y hy).symm⟩

theorem disjoint_component_count (B : D → Set X)
    (hk : ∀ i, IsCompact (B i)) (hc : ∀ i, IsConnected (B i))
    (hd : Pairwise fun i j => Disjoint (B i) (B j)) :
    Nat.card (ConnectedComponents (↥(⋃ i, B i))) = Nat.card D := by
  let E := ambientEquiv id B hk hc
    (fun i => by simpa using (hc i).1)
    (fun i j hij => congrArg (Quotient.mk (orbits id))
      (Classical.byContradiction fun hne => (hd hne).le_bot hij.choose_spec))
  have H : Function.Bijective (Quotient.mk (orbits (id : D → D))) := by
    refine ⟨?_,Quotient.exists_rep⟩
    intro i j hij
    have h' : Relation.EqvGen (fun a b : D => id a = b) i j :=
      Quotient.exact hij
    clear hij
    induction h' with
    | rel _ _ hrel => exact hrel
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ i j => exact i.trans j
  rw [Nat.card_congr E.symm, Nat.card_congr (Equiv.ofBijective _ H).symm]

/-- Following one bridge side and the next sheet arc gives a connected
piece. Only incidences between these two families need to be checked. -/
theorem joined_count (s : D → D) (B A : D → Set X) (l r : D → X)
    (hk : ∀ i, IsCompact (B i)) (hc : ∀ i, IsConnected (B i))
    (hd : Pairwise fun i j => Disjoint (B i) (B j))
    (hl : ∀ i, l i ∈ B i) (hr : ∀ i, r i ∈ B i)
    (ha : ∀ i, IsCompact (A i)) (hb : ∀ i, IsConnected (A i))
    (had : Pairwise fun i j => Disjoint (A i) (A j))
    (hcut : ∀ i, r i ∈ A i ∧ l (s i) ∈ A i)
    (honly : ∀ i j, (A i ∩ B j).Nonempty → j = i ∨ j = s i) :
    Nat.card (ConnectedComponents (↥((⋃ i, B i) ∪ ⋃ i, A i))) =
      Nat.card (Quotient (orbits s)) := by
  have hunion : (⋃ i, B i) ∪ (⋃ i, A i) = ⋃ i, B i ∪ A i := by
    ext x
    simp only [mem_union, mem_iUnion, exists_or]
  rw [hunion]
  apply (Nat.card_congr (ambientEquiv s (fun i => B i ∪ A i)
    (fun i => (hk i).union (ha i))
    (fun i => (hc i).union ⟨r i,hr i,(hcut i).1⟩ (hb i))
    (fun i => ⟨l (s i), Or.inr (hcut i).2, Or.inl (hl _)⟩) ?_)).symm
  have step (i : D) : Quotient.mk (orbits s) i = Quotient.mk (orbits s) (s i) :=
    Quotient.sound (Relation.EqvGen.rel i (s i) rfl)
  rintro i j ⟨x,hi,hj⟩
  by_cases h : i = j
  · rw [h]
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · exact (Set.disjoint_left.mp (hd h) hi hj).elim
  · rw [(honly j i ⟨x,hj,hi⟩).resolve_left h]
    exact (step j).symm
  · rw [(honly i j ⟨x,hi,hj⟩).resolve_left (Ne.symm h)]
    exact step i
  · exact (Set.disjoint_left.mp (had h) hi hj).elim

variable {M : ℕ} {τ : ℝ} (c : ℝ) (w : Fin M → Real.Angle)
  (Q : ArticleSourceScaleHalfBridgeData M τ)


variable {n m : ℕ}


end SteklovLean.Realization.Finite.DistinctRibbon
