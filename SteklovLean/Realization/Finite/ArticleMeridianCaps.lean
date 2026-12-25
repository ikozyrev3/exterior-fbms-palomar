module

public import SteklovLean.Realization.Finite.ArticleCappedReturn
public import SteklovLean.Realization.Finite.ArticleMeridianCriteria

@[expose] public section

/-! Extending angles through the actual attached disks using real boundary lifts. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder isCompact_time_truncation)
open FinitePunctureCompactness FinitePunctureHausdorff
open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureOpenCharts


theorem paste_angle_image {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Set X} (hs : IsClosed S) {e : Y → X} (he : IsClosedEmbedding e)
    {f : X → Real.Angle} (hf : ContinuousOn f S) {g : Y → Real.Angle} (hg : Continuous g)
    (h : ∀ y, e y ∈ S → f (e y) = g y) :
    ∃ u : X → Real.Angle, ContinuousOn u (S ∪ range e) ∧ EqOn u f S ∧ ∀ y, u (e y) = g y := by
  classical
  let E := he.isEmbedding.toHomeomorph
  let u := fun x => if hx : x ∈ range e then g (E.symm ⟨x,hx⟩) else f x
  have eq (y) : u (e y) = g y := by
    unfold u
    rw [dite_eq_left (mem_range_self (f := e) y)]
    exact congrArg g (E.symm_apply_apply y)
  have onS : EqOn u f S := by
    intro x hx
    by_cases m : x ∈ range e
    · obtain ⟨y,rfl⟩ := m
      exact (eq _).trans (h _ hx).symm
    exact dite_eq_right m
  have onE : ContinuousOn u (range e) := by
    rw [← image_univ,he.isInducing.continuousOn_image_iff,continuousOn_univ,
      show u ∘ e = g from funext eq]
    exact hg
  exact ⟨u,(hf.congr onS).union_of_isClosed onE hs he.isClosed_range,onS,eq⟩

variable {N : Type} [TopologicalSpace N] [T2Space N] {b : ℕ} {D S : Set N}

theorem cap_angle_extension (Q : BoundaryCircleParametrization N b D)
    (hs : IsClosed S) (u : N → Real.Angle) (hu : ContinuousOn u S)
    (lift : ∀ i, ∃ l : C(Circle,ℝ), ∀ z, (l z : Real.Angle) = u (Q.map (i,z))) :
    let E := fun p : Fin b × BoundaryCapDisk => finiteCapDisk Q p.1 p.2
    ∃ v : FiniteBoundaryCap Q → Real.Angle,
      ContinuousOn v (finiteCapOriginal Q '' S ∪ range E) ∧
      ∀ x ∈ S, v (finiteCapOriginal Q x) = u x := by
  classical
  intro E
  choose l hl using lift
  let L : C(Fin b × Circle,ℝ) := ⟨fun x => l x.1 x.2,
    continuous_prod_of_discrete_left.mpr (fun i => (l i).continuous)⟩
  obtain ⟨g,hg⟩ := L.exists_extension' ((finiteCapBoundary_continuous b).isClosedEmbedding
    (finiteCapBoundary_injective b))
  let f := finiteCapOriginal Q
  have hf := finiteCapOriginal_isClosedEmbedding Q
  let w := Function.extend f u 0
  have ew (x) : w (f x) = u x := hf.injective.extend_apply _ _ _
  have cw : ContinuousOn w (f '' S) := by
    rw [hf.isInducing.continuousOn_image_iff,show w ∘ f = u from funext ew]
    exact hu
  let a := fun p => (g p : Real.Angle)
  have ca : Continuous a := Real.Angle.continuous_coe.comp g.continuous
  have eq (p : Fin b × BoundaryCapDisk) (m : E p ∈ f '' S) : w (E p) = a p := by
    obtain ⟨x,_,e⟩ := m
    obtain ⟨z,rfl,ez⟩ := (finiteCap_cross_iff Q x p.1 p.2).mp e
    rw [← e,ew,← hl p.1 z]
    have ep : finiteCapBoundary b (p.1,z) = p := Prod.ext rfl (Subtype.ext ez)
    exact congrArg ((↑) : ℝ → Real.Angle) ((congrFun hg (p.1,z)).symm.trans (congrArg g ep))
  obtain ⟨v,cv,ev,_⟩ := paste_angle_image (hf.isClosedMap _ hs)
    (finiteCapDisks_isClosedEmbedding Q) cw ca eq
  exact ⟨v,cv,fun x hx => (ev (mem_image_of_mem f hx)).trans (ew x)⟩


variable {J : Type} [Fintype J] [NeZero b] {T : Set N}
    {B : ZMod b → Set N} {C : J → fullCylinder → N}

open CartesianCap Classical in
theorem mixedPieces.rank_of_lifts [CompactSpace N] (h : mixedPieces S T B C)
    (Q : BoundaryCircleParametrization N b D) (miss : ∀ i p, C i p ∉ D)
    (edge : ∀ i p, (C i p ∈ S ↔ p.1 = 0) ∧ (C i p ∈ T ↔ p.1 = 1))
    (join : ∀ i, JoinedIn (S ∪ T ∪ ⋃ j, B j) (C i (0,0)) (C i (1,0)))
    (traces : ∀ j, ∃ u : N → Real.Angle, ContinuousOn u (S ∪ T ∪ ⋃ j, B j) ∧
      (∀ i p, C i p ∈ S ∪ T → u (C i p) = if i = j then p.2 else 0) ∧
      ∀ i, ∃ l : C(Circle,ℝ), ∀ z, (l z : Real.Angle) = u (Q.map (i,z))) :
    ↑(2 * Fintype.card J) ≤ firstRationalRank (FiniteBoundaryCap Q) := by
  let _ := finiteCap_hausdorff Q
  let _ := finiteCap_compact Q
  obtain ⟨W,base⟩ := h.capped_base Q miss edge join
  obtain ⟨_,cs,ct,_,patch,_,_,_,_,_,cov⟩ := h
  let f := finiteCapOriginal Q
  let L := S ∪ T ∪ ⋃ j, B j
  have cl : IsClosed L := (cs.union ct).union (isClosed_iUnion_of_finite (fun j => (patch j).1))
  have endmem (i p) (m : f (C i p) ∈ W) : C i p ∈ S ∪ T :=
    ((base.2.2.2.2.1 i p).mp m).imp (edge i p).1.mpr (edge i p).2.mpr
  apply base.rank_of_end_angles
  intro j
  obtain ⟨u,cu,ends,lifts⟩ := traces j
  obtain ⟨v,cv,ev⟩ := cap_angle_extension Q cl u cu lifts
  have cw : ContinuousOn v W := by
    apply cv.mono
    intro x m
    rcases finiteCap_cover Q x with ⟨y,rfl⟩|⟨p,rfl⟩
    · left
      refine ⟨y,?_,rfl⟩
      rcases cov y with a|a|⟨i,a⟩|⟨i,p,rfl⟩
      · exact .inl (.inl a)
      · exact .inl (.inr a)
      · exact .inr (mem_iUnion.mpr ⟨i,a⟩)
      exact .inl (endmem i p m)
    exact .inr (mem_range_self _)
  have val (i p) (m : f (C i p) ∈ W) :
      v (f (C i p)) = if i = j then p.2 else 0 :=
    (ev _ (.inl (endmem i p m))).trans (ends i p (endmem i p m))
  refine ⟨⟨_,continuousOn_iff_continuous_domRestrict.mp cw⟩,?_,?_⟩
  · exact fun p m => (val j p m).trans (ite_eq_left rfl)
  exact fun i hi p m => (val i p m).trans (ite_eq_right hi)

end SteklovLean.Realization.Finite.BridgeScale
