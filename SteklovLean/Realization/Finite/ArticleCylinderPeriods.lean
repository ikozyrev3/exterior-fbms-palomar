module

public import SteklovLean.Realization.Finite.ArticleBandPrimitive
public import SteklovLean.Realization.Finite.ArticlePeriodBound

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

/-! Attaching cylinders along two path-connected ends. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder isCompact_time_truncation)
open FinitePunctureCompactness FinitePunctureHausdorff
open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureOpenCharts

variable {X : Type} [TopologicalSpace X] {G : Type} [AddCommGroup G]
  {F : ∀ {x y : X}, Path x y → G} {J K : Type}
  {U : J → Set X} {B : K → Set X}

def twoContacts (U : J → Set X) (B : K → Set X) :=
  (Pairwise fun i j => Disjoint (B i) (B j)) ∧
  ∀ i, ∃ j k : J, IsPathConnected (U j ∩ B i) ∧ IsPathConnected (U k ∩ B i) ∧
    ∀ l, U l ∩ B i ⊆ U j ∪ U k

theorem twoContacts.glue (h : twoContacts U B) (f : X → G) (g : K → X → G)
    (hf : ∀ j, pathPrimitive F f (U j)) (hg : ∀ i, pathPrimitive F (g i) (B i)) :
    ∃ c : K → G, ∃ w : X → G ⧸ AddSubgroup.closure (range c),
      ∀ i, pathPrimitive (fun p => QuotientAddGroup.mk' (AddSubgroup.closure (range c)) (F p))
        w (Sum.elim U B i) := by
  choose j k hj hk sub using h.2
  choose x hx using fun i => (hj i).nonempty
  choose y hy using fun i => (hk i).nonempty
  let a := fun i => f (x i) - g i (x i)
  let b := fun i => f (y i) - g i (y i)
  let c := fun i => b i - a i
  let C := AddSubgroup.closure (range c)
  let q := QuotientAddGroup.mk' C
  have eq (i) : q (b i) = q (a i) := by
    rw [← sub_eq_zero,← map_sub]
    exact (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure (mem_range_self i))
  let m : J ⊕ K → X → G ⧸ C := Sum.elim (fun _ => q ∘ f) (fun i z => q (g i z) + q (a i))
  have hm (i) : pathPrimitive (fun p => q (F p)) (m i) (Sum.elim U B i) := by
    rcases i with l|i
    · exact pathPrimitive.post (hf l) q
    exact primitive_shift (pathPrimitive.post (hg i) q) _
  have cross (l i z) (hl : z ∈ U l) (hi : z ∈ B i) : m (.inl l) z = m (.inr i) z := by
    change q (f z) = q (g i z) + q (a i)
    rw [add_comm,← sub_eq_iff_eq_add,← map_sub]
    rcases sub i l ⟨hl,hi⟩ with hj'|hk'
    · exact congrArg q (primitive_offset (hf _) (hg i) (hj i) Subset.rfl ⟨hj',hi⟩ (hx i))
    exact (congrArg q (primitive_offset (hf _) (hg i) (hk i) Subset.rfl ⟨hk',hi⟩ (hy i))).trans (eq i)
  have agree (i j z) (hi : z ∈ Sum.elim U B i) (hj : z ∈ Sum.elim U B j) :
      m i z = m j z := by
    rcases i with i|i <;> rcases j with j|j
    · rfl
    · exact cross i j z hi hj
    · exact (cross j i z hj hi).symm
    by_cases e : i = j
    · rw [e]
    exact (disjoint_left.mp (h.1 e) hi hj).elim
  obtain ⟨w,hw,_⟩ := primitive_glue _ m hm agree
  exact ⟨c,w,hw⟩

open CartesianCap

theorem twoContacts.rank_le [ChartedSpace (ℝ × ℝ) X] [CompactSpace X] [Finite J] [Finite K]
    (h : twoContacts U B)
    (pieces : ∀ i, let P := Sum.elim U B i
                   IsClosed P ∧ LocallyPathConnectedSpace P)
    (cov : ∀ x, ∃ i, x ∈ Sum.elim U B i)
    (localize : ∀ {H : Type} [AddCommGroup H] (A : ∀ {x y : X}, Path x y → H),
      (∀ {x y z : X} (p : Path x y) (q : Path y z), A (p.trans q) = A p + A q) →
      (∀ {x y : X} (p q : Path x y), p.Homotopic q → A p = A q) →
      ∃ c : K → H, let q := QuotientAddGroup.mk' (AddSubgroup.closure (range c))
                    ∃ f : X → _, ∃ g : K → X → _,
                      (∀ j, pathPrimitive (fun p => q (A p)) f (U j)) ∧
                      (∀ i, pathPrimitive (fun p => q (A p)) (g i) (B i))) :
    firstRationalRank X ≤ ↑(2 * Nat.card K) := by
  have pb : periodBound X (K ⊕ K) := by
    intro H _ A add hom
    obtain ⟨c,f,g,hf,hg⟩ := localize A add hom
    let q := QuotientAddGroup.mk' (AddSubgroup.closure (range c))
    obtain ⟨d,w,hw⟩ := h.glue (F := fun p => q (A p)) f g hf hg
    let r := QuotientAddGroup.mk' (AddSubgroup.closure (range d))
    refine lift_periods c d w ?_
    exact primitive_closed_cover (fun p => r (q (A p)))
      (fun p s => by rw [add,map_add,map_add])
      (fun p s e => congrArg r (congrArg q (hom p s e))) (Sum.elim U B)
      (fun i => (pieces i).1) (fun i => (pieces i).2) cov w hw
  have e : Cardinal.mk (K ⊕ K) = ↑(2 * Nat.card K) := by
    let _ := Fintype.ofFinite K
    rw [Cardinal.mk_fintype,Fintype.card_sum,Nat.card_eq_fintype_card,two_mul]
  rw [← e]
  exact periodBound.rank_le (TopCat.of X) pb

theorem bandLadder.rank_le [ChartedSpace (ℝ × ℝ) X] [CompactSpace X] [Finite K]
    {b : ℕ} [NeZero b] {S T : Set X} {R D : ZMod b → Set X}
    (h : bandLadder S T R D) (contact : twoContacts (cappedBandPart S T R D) B)
    (pieces : ∀ i, let P := Sum.elim (cappedBandPart S T R D) B i;
                   IsClosed P ∧ LocallyPathConnectedSpace P)
    (cov : ∀ x, ∃ i, x ∈ Sum.elim (cappedBandPart S T R D) B i)
    (bands : ∀ i, ContractibleSpace (R i)) (disks : ∀ i, ContractibleSpace (D i))
    (meridians : ∀ {H : Type} [AddCommGroup H] (A : ∀ {x y : X}, Path x y → H),
      (∀ {x y z : X} (p : Path x y) (q : Path y z), A (p.trans q) = A p + A q) →
      (∀ {x y : X} (p q : Path x y), p.Homotopic q → A p = A q) →
      ∃ c : K → H, let q := QuotientAddGroup.mk' (AddSubgroup.closure (range c));
                    (∃ f, pathPrimitive (fun p => q (A p)) f S) ∧
                    (∃ g, pathPrimitive (fun p => q (A p)) g T) ∧
                    ∀ i, ∃ u, pathPrimitive (fun p => q (A p)) u (B i)) :
    firstRationalRank X ≤ ↑(2 * Nat.card K) := by
  refine contact.rank_le pieces cov ?_
  intro H _ A add hom
  obtain ⟨c,⟨f,hf⟩,⟨g,hg⟩,hb⟩ := meridians A add hom
  let q := QuotientAddGroup.mk' (AddSubgroup.closure (range c))
  have ex (P : Set X) (cp : ContractibleSpace P) :
      ∃ w, pathPrimitive (fun p => q (A p)) w P := by
    obtain ⟨x⟩ := (inferInstance : Nonempty ↥P)
    obtain ⟨w,_,hw⟩ := patch_primitive A add hom P cp x x.property
    exact ⟨_,pathPrimitive.post (F := A) (f := w) hw q⟩
  choose u hu using fun i => ex _ (bands i)
  choose v hv using fun i => ex _ (disks i)
  choose z hz using hb
  obtain ⟨w,hw⟩ := band_primitive (F := fun p => q (A p)) h hf hg u v hu hv
  exact ⟨c,w,z,hw,hz⟩

end SteklovLean.Realization.Finite.BridgeScale
