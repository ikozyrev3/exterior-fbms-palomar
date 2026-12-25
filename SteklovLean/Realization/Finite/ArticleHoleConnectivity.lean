module

public import SteklovLean.Realization.Finite.ArticleHolePaths
public import SteklovLean.Realization.Finite.ArticleSheetCuts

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

/-! Local path connectivity survives a finite family of closed cuts. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder isCompact_time_truncation)
open FinitePunctureCompactness FinitePunctureHausdorff
open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureOpenCharts

variable {Y K : Type} [TopologicalSpace Y] [Finite K] {S : Set Y} {D : K → Set Y}

theorem joinedIn_subtype_inter {x y : ↥S} {V : Set Y}
    (h : JoinedIn (S ∩ V) x.val y.val) :
    JoinedIn (Subtype.val ⁻¹' V) x y := by
  obtain ⟨p,hp⟩ := h
  exact ⟨{ toFun := fun t => ⟨p t,(hp t).1⟩
           continuous_toFun := p.continuous.subtype_mk _
           source' := Subtype.ext p.source
           target' := Subtype.ext p.target },fun t => (hp t).2⟩

theorem near_joined_inter {T V : Set Y} (cl : IsClosed T)
    (hl : LocallyPathConnectedSpace T) (op : IsOpen V) {x : Y} (hx : x ∈ V) :
    ∀ᶠ y in 𝓝 x, y ∈ T → JoinedIn (T ∩ V) x y := by
  by_cases h : x ∈ T
  · apply eventually_nhdsWithin_iff.mp
    rw [nhdsWithin_eq_map_subtype_coe h, eventually_map]
    let W : Set ↥T := Subtype.val ⁻¹' V
    let a : ↥T := ⟨x,h⟩
    have ha : a ∈ W := hx
    filter_upwards [((op.preimage continuous_subtype_val).pathComponentIn a).mem_nhds
      (mem_pathComponentIn_self ha)] with y hy
    obtain ⟨p,hp⟩ := (show JoinedIn W a y from hy)
    exact ⟨p.map continuous_subtype_val,fun t => ⟨(p t).property,hp t⟩⟩
  filter_upwards [cl.isOpen_compl.mem_nhds h] with y hy
  exact fun e => (hy e).elim

theorem locallyPathConnected_cuts [RegularSpace Y] [LocallyPathConnectedSpace Y]
    (cl : IsClosed S) (hd : ∀ k, IsClosed (D k))
    (cov : ∀ x, x ∈ S ∨ ∃ k, x ∈ D k)
    (hr : ∀ k, LocallyPathConnectedSpace ↥(S ∩ D k)) :
    LocallyPathConnectedSpace S := by
  rw [locallyPathConnectedSpace_iff_pathComponentIn_mem_nhds]
  intro x U ho hx
  obtain ⟨V,op,rfl⟩ := isOpen_induced_iff.mp ho
  have xv : x.val ∈ V := hx
  have ev : ∀ᶠ y in 𝓝 x.val, ∀ k, y ∈ S ∩ D k → JoinedIn ((S ∩ D k) ∩ V) x.val y :=
    eventually_all.mpr fun k => near_joined_inter (cl.inter (hd k)) (hr k) op xv
  obtain ⟨W,hw,cw,sub⟩ := exists_mem_nhds_isClosed_subset (ev.and (op.mem_nhds xv))
  by_cases e : x.val ∈ ⋃ k, D k
  case neg =>
    have no := (isClosed_iUnion_of_finite hd).isOpen_compl.mem_nhds e
    filter_upwards [continuous_subtype_val.continuousAt (pathComponentIn_mem_nhds (inter_mem no (op.mem_nhds xv)))] with y hy
    apply joinedIn_subtype_inter
    exact (show JoinedIn ((⋃ k, D k)ᶜ ∩ V) x.val y.val from hy).mono
      (fun z hz => ⟨(cov z).resolve_right (fun h => hz.1 (mem_iUnion.mpr h)),hz.2⟩)
  filter_upwards [continuous_subtype_val.continuousAt (pathComponentIn_mem_nhds hw)] with y hy
  apply joinedIn_subtype_inter
  have wv : W ⊆ V := fun _ h => (sub h).2
  have j : JoinedIn W x.val y.val := hy
  have hsub : W ⊆ (S ∩ W) ∪ (⋃ k, D k) ∩ W := by
    intro z hz
    rcases cov z with hs|hk
    · exact .inl ⟨hs,hz⟩
    exact .inr ⟨mem_iUnion.mpr hk,hz⟩
  obtain ⟨z,⟨⟨zs,zw⟩,zd,_⟩,p⟩ :=
    path_to_cut (S := S ∩ W) (D := (⋃ k, D k) ∩ W)
      (x := y.val) (y := x.val) ⟨y.property,j.target_mem⟩
      ⟨e,j.source_mem⟩ (cl.inter cw) ((isClosed_iUnion_of_finite hd).inter cw) (j.symm.mono hsub)
  obtain ⟨k,hk⟩ := mem_iUnion.mp zd
  exact (((sub zw).1 k ⟨zs,hk⟩).mono (V := S ∩ V) (fun _ h => ⟨h.1.1,h.2⟩)).trans
    (p.symm.mono (fun _ h => ⟨h.1,wv h.2⟩))

theorem closed_cuts_detection {X : Type} [TopologicalSpace X] [ChartedSpace (ℝ × ℝ) X]
    [Nonempty X] [RegularSpace Y] [LocallyPathConnectedSpace Y] [SimplyConnectedSpace Y]
    (cl : IsClosed S) (hd : ∀ k, IsClosed (D k))
    (dis : Pairwise fun i j => Disjoint (D i) (D j))
    (cov : ∀ x, x ∈ S ∨ ∃ k, x ∈ D k)
    (hr : ∀ k, LocallyPathConnectedSpace ↥(S ∩ D k))
    {v : ↥S → X} (hv : IsEmbedding v) {R : K → Set X}
    (sub : ∀ k, ∀ x : ↥S, x.val ∈ D k → v x ∈ R k) :
    LocallyPathConnectedSpace ↥(range v) ∧ detectedByRims (range v) R := by
  classical
  have hl := locallyPathConnected_cuts cl hd cov hr
  refine ⟨hv.toHomeomorph.locallyPathConnectedSpace,?_⟩
  let w := Function.extend (@Subtype.val _ S) v (fun _ => Classical.arbitrary X)
  have e (x : ↥S) : w x.val = v x := Subtype.val_injective.extend_apply _ _ x
  have eq : S.domRestrict w = v := funext e
  have im : w '' S = range v := by
    rw [← eq]
    ext y
    exact ⟨fun ⟨x,hx,h⟩ => ⟨⟨x,hx⟩,h⟩,fun ⟨x,h⟩ => ⟨_,x.property,h⟩⟩
  rw [← im]
  have emb : IsEmbedding (S.domRestrict w) := eq.symm ▸ hv
  have subw : ∀ k, w '' (S ∩ D k) ⊆ R k := by
    rintro k _ ⟨x,⟨hx,hk⟩,rfl⟩
    exact (e ⟨x,hx⟩).symm ▸ sub k ⟨x,hx⟩ hk
  intro H _ A add hom rim
  exact detectedByRims.of_holes emb cl hl hd dis cov hr subw A add hom rim

end SteklovLean.Realization.Finite.BridgeScale
