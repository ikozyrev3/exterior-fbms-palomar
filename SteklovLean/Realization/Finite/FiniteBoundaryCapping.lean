module

public import SteklovLean.FrequencyBallH1Measure
public import SteklovLean.Realization.Finite.InjectiveBoundaryAttachment

@[expose] public section

/-! Actual attachment of finitely many disks to arbitrary boundary-circle
parametrizations. No sphere model or numerical genus is part of the data. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Filter Topology
namespace SteklovLean.Realization.Finite

abbrev BoundaryCapDisk := ↥(Metric.closedBall (0 : ℂ) 1)

def capDiskBoundary (z : Circle) : BoundaryCapDisk :=
  ⟨(z : ℂ), by simp only [Metric.mem_closedBall, dist_zero_right, Circle.norm_coe, le_refl]⟩

theorem capDiskBoundary_injective : Function.Injective capDiskBoundary := by
  intro z w h
  exact Circle.coe_injective (congrArg (fun q : BoundaryCapDisk => (q : ℂ)) h)

theorem capDiskBoundary_continuous : Continuous capDiskBoundary := by
  exact continuous_subtype_val.subtype_mk _

/-- Genuine boundary parametrizations on an arbitrary existing space. The
number of connected components is DERIVED below, not supplied as a field. -/
structure BoundaryCircleParametrization (N : Type*) [TopologicalSpace N] (b : ℕ) (D : Set N) where
  map : Fin b × Circle → N
  continuous : Continuous map
  injective : Function.Injective map
  range_eq : range map = D

/-- The attachment of each circle to its own literal closed disk. -/
def finiteCapBoundary (b : ℕ) (p : Fin b × Circle) : Fin b × BoundaryCapDisk :=
  (p.1, capDiskBoundary p.2)

theorem finiteCapBoundary_injective (b : ℕ) : Function.Injective (finiteCapBoundary b) := by
  rintro ⟨i, z⟩ ⟨j, w⟩ h
  exact Prod.ext (congrArg (fun p : Fin b × BoundaryCapDisk => p.1) h)
    (capDiskBoundary_injective (congrArg (fun p : Fin b × BoundaryCapDisk => p.2) h))

theorem finiteCapBoundary_continuous (b : ℕ) : Continuous (finiteCapBoundary b) :=
  continuous_fst.prodMk (capDiskBoundary_continuous.comp continuous_snd)

variable {N : Type*} [TopologicalSpace N] {b : ℕ} {D : Set N}

abbrev FiniteBoundaryCap (A : BoundaryCircleParametrization N b D) :=
  BoundaryAttachment.Space A.map (finiteCapBoundary b) A.injective (finiteCapBoundary_injective b)

def finiteCapOriginal (A : BoundaryCircleParametrization N b D) : N → FiniteBoundaryCap A :=
  BoundaryAttachment.original A.map (finiteCapBoundary b) A.injective (finiteCapBoundary_injective b)

def finiteCapDisk (A : BoundaryCircleParametrization N b D) (i : Fin b) (z : BoundaryCapDisk) :
    FiniteBoundaryCap A :=
  BoundaryAttachment.attached A.map (finiteCapBoundary b) A.injective (finiteCapBoundary_injective b) (i, z)


theorem finiteCapDisks_injective (A : BoundaryCircleParametrization N b D) :
    Function.Injective (fun p : Fin b × BoundaryCapDisk => finiteCapDisk A p.1 p.2) :=
  BoundaryAttachment.attached_injective _ _ _ _

/-- All cross-piece identifications are exactly the actual attaching maps,
including the disk index. No disk interiors or distinct disks are identified. -/
theorem finiteCap_cross_iff (A : BoundaryCircleParametrization N b D)
    (x : N) (i : Fin b) (z : BoundaryCapDisk) :
    finiteCapOriginal A x = finiteCapDisk A i z ↔
      ∃ θ : Circle, A.map (i, θ) = x ∧ (θ : ℂ) = (z : ℂ) := by
  unfold finiteCapOriginal finiteCapDisk
  rw [BoundaryAttachment.cross_iff]
  constructor
  · rintro ⟨⟨j, θ⟩, hx, hz⟩
    have hi : j = i := congrArg Prod.fst hz
    subst j
    exact ⟨θ, hx, congrArg (fun p : Fin b × BoundaryCapDisk => (p.2 : ℂ)) hz⟩
  · rintro ⟨θ, hx, hz⟩
    exact ⟨(i, θ), hx, Prod.ext rfl (Subtype.ext hz)⟩


theorem finiteCap_cover (A : BoundaryCircleParametrization N b D) (p : FiniteBoundaryCap A) :
    p ∈ range (finiteCapOriginal A) ∨
      p ∈ range (fun z : Fin b × BoundaryCapDisk => finiteCapDisk A z.1 z.2) :=
  BoundaryAttachment.cover _ _ _ _ p

theorem finiteCapOriginal_continuous (A : BoundaryCircleParametrization N b D) :
    Continuous (finiteCapOriginal A) := BoundaryAttachment.original_continuous _ _ _ _

theorem finiteCapDisks_continuous (A : BoundaryCircleParametrization N b D) :
    Continuous (fun z : Fin b × BoundaryCapDisk => finiteCapDisk A z.1 z.2) :=
  BoundaryAttachment.attached_continuous _ _ _ _

theorem finiteCap_compact [CompactSpace N] (A : BoundaryCircleParametrization N b D) :
    CompactSpace (FiniteBoundaryCap A) := BoundaryAttachment.compact _ _ _ _

/-- Capping a connected space along finitely many actual boundary circles
preserves connectedness. Each literal disk image meets the retained original
piece along its parametrized boundary. -/
theorem finiteCap_connectedSpace [ConnectedSpace N]
    (A : BoundaryCircleParametrization N b D) : ConnectedSpace (FiniteBoundaryCap A) := by
  let o : Set (FiniteBoundaryCap A) := range (finiteCapOriginal A)
  have ho : IsConnected o := by
    simpa [o] using (isConnected_univ : IsConnected (Set.univ : Set N)).image
      (finiteCapOriginal A) (finiteCapOriginal_continuous A).continuousOn
  have hdisk : IsConnected (Set.univ : Set BoundaryCapDisk) := by
    letI : ConnectedSpace BoundaryCapDisk :=
      (isConnected_iff_connectedSpace.mp
        (Metric.isConnected_closedBall (x := (0 : ℂ)) (r := (1 : ℝ)) (by norm_num)))
    exact isConnected_univ
  let disk : Fin b → Set (FiniteBoundaryCap A) := fun i =>
    range (fun z : BoundaryCapDisk => finiteCapDisk A i z)
  have hdisk (i : Fin b) : IsConnected (disk i) := by
    have hf : Continuous (fun z : BoundaryCapDisk => finiteCapDisk A i z) :=
      (finiteCapDisks_continuous A).comp (continuous_const.prodMk continuous_id)
    simpa [disk] using hdisk.image (fun z => finiteCapDisk A i z) hf.continuousOn
  have hint (i : Fin b) : (o ∩ disk i).Nonempty := by
    let θ : Circle := 1
    let z : BoundaryCapDisk := capDiskBoundary θ
    have heq : finiteCapOriginal A (A.map (i, θ)) = finiteCapDisk A i z :=
      (finiteCap_cross_iff A (A.map (i, θ)) i z).2 ⟨θ, rfl, rfl⟩
    refine ⟨finiteCapOriginal A (A.map (i, θ)), ⟨A.map (i, θ), rfl⟩, ⟨z, heq.symm⟩⟩
  let s : Option (Fin b) → Set (FiniteBoundaryCap A) := fun q =>
    match q with
    | none => o
    | some i => o ∪ disk i
  have hs (q : Option (Fin b)) : IsConnected (s q) := by
    cases q with
    | none => simpa [s] using ho
    | some i => exact IsConnected.union (hint i) ho (hdisk i)
  have hbase (q : Option (Fin b)) : o ⊆ s q := by
    cases q <;> simp [s]
  have hmeet (q r : Option (Fin b)) : (s q ∩ s r).Nonempty := by
    obtain ⟨x, hx⟩ := ho.nonempty
    exact ⟨x, hbase q hx, hbase r hx⟩
  have hchain (q r : Option (Fin b)) :
      Relation.ReflTransGen (fun q r => (s q ∩ s r).Nonempty) q r :=
    Relation.ReflTransGen.single (hmeet q r)
  have hUnion : IsConnected (⋃ q : Option (Fin b), s q) :=
    IsConnected.iUnion_of_reflTransGen hs hchain
  have hcover : (⋃ q : Option (Fin b), s q) = (Set.univ : Set (FiniteBoundaryCap A)) := by
    ext p
    constructor
    · intro _
      simp
    · intro _
      rcases finiteCap_cover A p with hp | hp
      · exact mem_iUnion.mpr ⟨none, hp⟩
      · rcases hp with ⟨⟨i, z⟩, hp⟩
        exact mem_iUnion.mpr ⟨some i, Or.inr ⟨z, hp⟩⟩
  have hu : IsConnected (Set.univ : Set (FiniteBoundaryCap A)) := by
    rw [← hcover]
    exact hUnion
  exact connectedSpace_iff_univ.mpr hu

/-- Actual boundary is homeomorphic to the finite disjoint family of circles;
this follows from compactness and the given geometric parametrization. -/
def boundaryCircleHomeomorph [T2Space N] (A : BoundaryCircleParametrization N b D) :
    (Fin b × Circle) ≃ₜ D :=
  A.continuous.isClosedEmbedding A.injective |>.isEmbedding.toHomeomorph |>.trans
    (Homeomorph.setCongr A.range_eq)

/-- A finite family of circles has exactly the stated number of connected
components, derived through its genuine clopen connected partition. -/
theorem boundary_component_count [T2Space N] (A : BoundaryCircleParametrization N b D) :
    Nat.card (ConnectedComponents D) = b := by
  let H := (boundaryCircleHomeomorph A).symm
  let U : Fin b → Set D := fun i => {x | (H x).1 = i}
  have hl : Continuous (fun x : D => (H x).1) := continuous_fst.comp H.continuous
  have hcl (i : Fin b) : IsClopen (U i) :=
    (isClopen_discrete ({i} : Set (Fin b))).preimage hl
  have hdis : Pairwise (fun i j => Disjoint (U i) (U j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hi hj
    exact hij (hi.symm.trans hj)
  have hu : ⋃ i, U i = univ := by
    apply Set.iUnion_eq_univ_iff.mpr
    intro x
    exact ⟨(H x).1, rfl⟩
  have hc (i : Fin b) : IsConnected (U i) := by
    have hEq : U i = range (fun z : Circle => H.symm (i, z)) := by
      ext x
      constructor
      · intro hx
        refine ⟨(H x).2, ?_⟩
        have hp : (i, (H x).2) = H x := Prod.ext hx.symm rfl
        change H.symm (i, (H x).2) = x
        rw [hp, H.symm_apply_apply]
      · rintro ⟨z, rfl⟩
        change (H (H.symm (i, z))).1 = i
        rw [H.apply_symm_apply]
    rw [hEq]
    exact isConnected_range (H.symm.continuous.comp (continuous_const.prodMk continuous_id))
  exact (Nat.card_congr (ConnectedComponents.equivOfIsClopenOfIsConnected hcl hdis hu hc)).trans (by simp)

end SteklovLean.Realization.Finite


