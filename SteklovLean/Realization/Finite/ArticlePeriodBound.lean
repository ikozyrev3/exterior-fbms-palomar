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

/-! Bounding rational homology by periods on a closed cover. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder isCompact_time_truncation)
open FinitePunctureCompactness FinitePunctureHausdorff
open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureOpenCharts

open CartesianCap CategoryTheory CategoryTheory.Limits Convexity
open scoped Simplicial unitInterval

def periodBound (Y : Type) [TopologicalSpace Y] (J : Type) :=
  ∀ {G : Type} [AddCommGroup G] (F : ∀ {x y : Y}, Path x y → G),
    (∀ {x y z : Y} (p : Path x y) (q : Path y z), F (p.trans q) = F p + F q) →
    (∀ {x y : Y} (p q : Path x y), p.Homotopic q → F p = F q) →
    ∃ c : J → G, ∃ f : Y → G, ∀ {x y : Y} (p : Path x y),
      F p - (f y - f x) ∈ AddSubgroup.closure (range c)

theorem periodBound.rank_le (Y : TopCat.{0}) {J : Type} (h : periodBound Y J) :
    firstRationalRank Y ≤ Cardinal.mk J := by
  let K := chains Y
  let S := TopCat.toSSet.obj Y
  obtain ⟨P,hP,hzero⟩ := extend_cycles K
  let F : S _⦋1⦌ → (rationals ⟶ K.homology 1) := fun a => S.ιChainComplex a ≫ P
  have rel := edge_relation Y P hzero
  obtain ⟨c,f,hf⟩ := h (fun p => F (edge (X := Y) p.toContinuousMap))
    (edge_add F rel) (edge_hom F rel)
  obtain ⟨d,hd⟩ := endpoint_boundary Y f
  let A := K.homology 1
  let B := P - K.d 1 0 ≫ d
  let s := range c
  have hb (a : S _⦋1⦌) : S.ιChainComplex a ≫ B ∈ AddSubgroup.closure s := by
    unfold B
    rw [Preadditive.comp_sub,hd]
    let g := Y.toSSetObjEquiv _ a
    let p : Path (g (StdSimplex.homeomorphI.symm 0)) (g (StdSimplex.homeomorphI.symm 1)) :=
      { toFun := fun t => g (StdSimplex.homeomorphI.symm t)
        continuous_toFun := g.continuous.comp StdSimplex.homeomorphI.symm.continuous
        source' := rfl
        target' := rfl }
    have he : edge (X := Y) p.toContinuousMap = a := by
      apply (Y.toSSetObjEquiv _).injective
      ext z
      rw [edge,Equiv.apply_symm_apply]
      change g (StdSimplex.homeomorphI.symm (StdSimplex.homeomorphI z)) = g z
      rw [Homeomorph.symm_apply_apply]
    have h := hf p
    rw [he] at h
    exact h
  let ev : (rationals ⟶ A) →+ A :=
    { toFun := fun l => l (ULift.up (1:ℚ))
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let W := Submodule.span ℚ (ev '' s)
  let Q := ModuleCat.of ℚ (A ⧸ W)
  let π : A ⟶ Q := ModuleCat.ofHom W.mkQ
  have mem : AddSubgroup.closure s ≤ W.toAddSubgroup.comap ev := by
    apply (AddSubgroup.closure_le _).mpr
    intro a ha
    exact Submodule.subset_span (mem_image_of_mem ev ha)
  have killed : B ≫ π = 0 := by
    apply SSet.chainComplex_hom_ext
    intro a
    rw [← Category.assoc,comp_zero]
    let l := S.ιChainComplex a ≫ B
    have h : l (ULift.up (1:ℚ)) ∈ W := mem (hb a)
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change W.mkQ (l z) = 0
    have he : z = z.down • (ULift.up (1:ℚ) : ULift.{0} ℚ) := by
      apply ULift.ext
      change z.down = z.down * 1
      rw [mul_one]
    rw [he,map_smul,map_smul,show W.mkQ (l (ULift.up (1:ℚ))) = 0 from
      (Submodule.Quotient.mk_eq_zero W).mpr h,smul_zero]
  have hb' : K.iCycles 1 ≫ B = K.homologyπ 1 := by
    unfold B
    rw [Preadditive.comp_sub,hP,← Category.assoc,
      HomologicalComplex.iCycles_d,zero_comp,sub_zero]
  have hπ : π = 0 := by
    rw [← cancel_epi (K.homologyπ 1),← hb',Category.assoc,killed,comp_zero,comp_zero]
  have top : W = ⊤ := by
    apply top_unique
    intro x _
    exact (Submodule.Quotient.mk_eq_zero W).mp (ConcreteCategory.congr_hom hπ x)
  change Module.rank ℚ A ≤ _
  rw [← rank_top ℚ A,← top]
  exact (rank_span_le _).trans ((Cardinal.mk_image_le).trans (Cardinal.mk_range_le))

variable {X : Type} [TopologicalSpace X] {G : Type} [AddCommGroup G]
  {F : ∀ {x y : X}, Path x y → G} {J K : Type}

theorem pathPrimitive.post {f : X → G} {S : Set X} (h : pathPrimitive F f S)
    {H : Type} [AddCommGroup H] (q : G →+ H) :
    pathPrimitive (fun p => q (F p)) (q ∘ f) S := by
  intro x y p hp
  exact (congrArg q (h p hp)).trans (map_sub q _ _)

theorem lift_periods (c : J → G)
    (d : K → G ⧸ AddSubgroup.closure (range c))
    (f : X → (G ⧸ AddSubgroup.closure (range c)) ⧸ AddSubgroup.closure (range d))
    (h : ∀ {x y : X} (p : Path x y),
      QuotientAddGroup.mk' (AddSubgroup.closure (range d))
        (QuotientAddGroup.mk' (AddSubgroup.closure (range c)) (F p)) = f y - f x) :
    ∃ a : J ⊕ K → G, ∃ g : X → G, ∀ {x y : X} (p : Path x y),
      F p - (g y - g x) ∈ AddSubgroup.closure (range a) := by
  let C := AddSubgroup.closure (range c)
  let D := AddSubgroup.closure (range d)
  let q := QuotientAddGroup.mk' C
  let r := QuotientAddGroup.mk' D
  choose b hb using fun i => QuotientAddGroup.mk'_surjective C (d i)
  choose g hg using fun x => (QuotientAddGroup.mk'_surjective D).comp
    (QuotientAddGroup.mk'_surjective C) (f x)
  let a := Sum.elim c b
  let S := AddSubgroup.closure (range a)
  have sub : C ≤ S := AddSubgroup.closure_mono (by
    rintro _ ⟨i,rfl⟩
    exact ⟨.inl i,rfl⟩)
  have im : D ≤ S.map q := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨b i,AddSubgroup.subset_closure ⟨.inr i,rfl⟩,hb i⟩
  refine ⟨a,g,?_⟩
  intro x y p
  have e : q (F p - (g y - g x)) ∈ D := by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change r (q _) = 0
    have eq (z) : r (q (g z)) = f z := hg z
    rw [map_sub,map_sub,map_sub,map_sub,eq,eq,h,sub_self]
  obtain ⟨w,hw,ew⟩ := im e
  have v : F p - (g y - g x) - w ∈ C := by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change q _ = 0
    rw [map_sub,ew,sub_self]
  simpa using S.add_mem (sub v) hw

end SteklovLean.Realization.Finite.BridgeScale
