module

public import Mathlib.SetTheory.Cardinal.Finite
public import SteklovLean.CompactComplementEnds

@[expose] public section

/-! Count ACTUAL all-compact-complement ends from a cofinal family of
pairwise disjoint connected open tails. No end enumeration or finite
component count is assumed; component labels and all ends are derived. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Topology
namespace SteklovLean.Realization.Finite.FiniteTailEndEquivalence
open CompactComplementEnds
variable {X J : Type*} [TopologicalSpace X]
  (K : ℕ → Compacta X) (hK : Monotone (fun n ↦ (K n).val))
  (T : J → ℕ → Set X)
  (hopen : ∀ j n, IsOpen (T j n))
  (hconn : ∀ j n, IsConnected (T j n))
  (hdis : ∀ n, Pairwise (fun i j ↦ Disjoint (T i n) (T j n)))
  (hcover : ∀ n, (⋃ j, T j n) = (K n).valᶜ)
  (hnested : ∀ j, Antitone (T j))

/-- The literal tail subset of the actual compact-complement carrier. -/
def tailPiece (n : ℕ) (j : J) : Set ((K n).valᶜ : Set X) :=
  Subtype.val ⁻¹' T j n

include hcover in
theorem tail_subset_complement (j : J) (n : ℕ) : T j n ⊆ (K n).valᶜ := by
  rw [← hcover n]
  exact subset_iUnion (fun i ↦ T i n) j

include hcover in
theorem tailPiece_cover (n : ℕ) : (⋃ j, tailPiece K T n j) = univ := by
  ext x
  simp only [mem_iUnion,mem_univ,iff_true,tailPiece,mem_preimage]
  exact mem_iUnion.mp ((Set.ext_iff.mp (hcover n) x.val).mpr x.property)

include hdis in
theorem tailPiece_disjoint (n : ℕ) : Pairwise (fun i j ↦ Disjoint (tailPiece K T n i) (tailPiece K T n j)) := by
  intro i j hij
  exact (hdis n hij).preimage _

include hopen hdis hcover in
/-- Openness, disjointness and coverage DERIVE clopenness in the genuine
compact complement, without assuming a partition of its components. -/
theorem tailPiece_clopen (n : ℕ) (j : J) : IsClopen (tailPiece K T n j) := by
  have hcomp : (tailPiece K T n j)ᶜ = ⋃ i : {i : J // i ≠ j}, tailPiece K T n i.val := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp ((Set.ext_iff.mp (tailPiece_cover K T hcover n) x).mpr (mem_univ x))
      have hij : i ≠ j := by intro h; subst i; exact hx hi
      exact mem_iUnion.mpr ⟨⟨i,hij⟩,hi⟩
    · intro hx hxj
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact Set.disjoint_left.mp (tailPiece_disjoint K T hdis n i.property) hi hxj
  refine ⟨?_,(hopen j n).preimage continuous_subtype_val⟩
  rw [← isOpen_compl_iff,hcomp]
  exact isOpen_iUnion fun i ↦ (hopen i.val n).preimage continuous_subtype_val

include hconn hcover in
/-- Connectedness of each actual tail is transported to its literal subtype
in the compact complement; no connected-component equality is assumed. -/
theorem tailPiece_connected (n : ℕ) (j : J) : IsConnected (tailPiece K T n j) := by
  have hsub := tail_subset_complement K T hcover j n
  have himage : Subtype.val '' tailPiece K T n j = T j n := by
    ext x
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact hq
    · intro hx
      exact ⟨⟨x,hsub hx⟩,hx,rfl⟩
  refine ⟨?_,?_⟩
  · obtain ⟨x,hx⟩ := (hconn j n).nonempty
    exact ⟨⟨x,hsub hx⟩,hx⟩
  · apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    rw [himage]
    exact (hconn j n).isPreconnected

/-- Native component labels are DERIVED from the actual disjoint connected
open decomposition of the compact complement. -/
def componentLabel (n : ℕ) : ConnectedComponents ((K n).valᶜ : Set X) ≃ J :=
  ConnectedComponents.equivOfIsClopenOfIsConnected
    (tailPiece_clopen K T hopen hdis hcover n) (tailPiece_disjoint K T hdis n)
    (tailPiece_cover K T hcover n) (tailPiece_connected K T hconn hcover n)

theorem componentLabel_mk (n : ℕ) (j : J) (x : ((K n).valᶜ : Set X)) (hx : x.val ∈ T j n) :
    componentLabel K T hopen hconn hdis hcover n (ConnectedComponents.mk x) = j :=
  ConnectedComponents.equivOfIsClopenOfIsConnected_mk _ _ _ _ x hx

include hnested in
/-- Actual inclusion between exterior stages preserves the derived label. -/
theorem componentLabel_naturality {n m : ℕ} (h : n ≤ m)
    (c : ConnectedComponents ((K m).valᶜ : Set X)) :
    componentLabel K T hopen hconn hdis hcover n
      (componentMap (compl_subset_compl.mpr (hK h)) c) =
        componentLabel K T hopen hconn hdis hcover m c := by
  obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨j,hj⟩ := mem_iUnion.mp ((Set.ext_iff.mp (hcover m) x.val).mpr x.property)
  rw [componentLabel_mk K T hopen hconn hdis hcover m j x hj]
  exact componentLabel_mk K T hopen hconn hdis hcover n j
    ⟨x.val,compl_subset_compl.mpr (hK h) x.property⟩ (hnested j h hj)

/-- Every coherent branch has ONE constant tail label, and every tail label
constructs a branch. This derives exhaustiveness, rather than assuming it. -/
def branchLabel : Branch K hK ≃ J where
  toFun u := componentLabel K T hopen hconn hdis hcover 0 (u.val 0)
  invFun j := ⟨fun n ↦ (componentLabel K T hopen hconn hdis hcover n).symm j,by
    intro n m h
    apply (componentLabel K T hopen hconn hdis hcover n).injective
    rw [componentLabel_naturality K hK T hopen hconn hdis hcover hnested h,
      Equiv.apply_symm_apply,Equiv.apply_symm_apply]⟩
  left_inv u := by
    apply Subtype.ext
    funext n
    apply (componentLabel K T hopen hconn hdis hcover n).injective
    rw [Equiv.apply_symm_apply]
    change componentLabel K T hopen hconn hdis hcover 0 (u.val 0) = _
    have hn := componentLabel_naturality K hK T hopen hconn hdis hcover hnested (Nat.zero_le n) (u.val n)
    rw [u.property (Nat.zero_le n)] at hn
    exact hn
  right_inv j := (componentLabel K T hopen hconn hdis hcover 0).apply_symm_apply j

/-- Cofinality identifies ALL native ends with the proved tail labels, even
when the label carrier is infinite. Finite labels then give finite ends. -/
def endLabel
    (hco : ∀ A : Compacta X, ∃ n, A.val ⊆ (K n).val) : SourceEnd X ≃ J :=
  (cofinalEquiv K hK hco).trans (branchLabel K hK T hopen hconn hdis hcover hnested)

/-- Every actual compact-complement component has the same end label. -/
theorem endLabel_component
    (hco : ∀ A : Compacta X, ∃ n, A.val ⊆ (K n).val)
    (a : SourceEnd X) (n : ℕ) :
    componentLabel K T hopen hconn hdis hcover n (a.component (K n)) =
      endLabel K hK T hopen hconn hdis hcover hnested hco a := by
  change _ = componentLabel K T hopen hconn hdis hcover 0 (a.component (K 0))
  rw [← a.coherent (hK (Nat.zero_le n))]
  exact (componentLabel_naturality K hK T hopen hconn hdis hcover hnested
    (Nat.zero_le n) (a.component (K n))).symm

/-- The actual native end neighborhood is EXACTLY its chosen tail, at every
cofinal stage. No equality of desired end neighborhoods is an input. -/
theorem neighborhood_eq_tail
    (hco : ∀ A : Compacta X, ∃ n, A.val ⊆ (K n).val)
    (a : SourceEnd X) (n : ℕ) :
    neighborhood a (K n) = T (endLabel K hK T hopen hconn hdis hcover hnested hco a) n := by
  ext x
  constructor
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp ((Set.ext_iff.mp (hcover n) q.val).mpr q.property)
    have he := componentLabel_mk K T hopen hconn hdis hcover n j q hj
    rw [hq,endLabel_component K hK T hopen hconn hdis hcover hnested hco a n] at he
    exact he ▸ hj
  · intro hx
    let q : ((K n).valᶜ : Set X) := ⟨x,tail_subset_complement K T hcover _ n hx⟩
    refine ⟨q,?_,rfl⟩
    apply (componentLabel K T hopen hconn hdis hcover n).injective
    rw [componentLabel_mk K T hopen hconn hdis hcover n _ q hx,
      endLabel_component K hK T hopen hconn hdis hcover hnested hco a n]


end SteklovLean.Realization.Finite.FiniteTailEndEquivalence


