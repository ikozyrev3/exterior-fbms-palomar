module

public import SteklovLean.Realization.Finite.ArticleHoleDescent
public import SteklovLean.Realization.Finite.ArticleMeridianPeriod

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

/-! Path primitives on an embedded sheet with finitely many holes. -/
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
open scoped unitInterval

variable {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y] [AddCommGroup G]
  {F : ∀ {x y : X}, Path x y → G}

theorem primitive_pull_agree {P U V : Set Y} {v : Y → X} {f g : X → G}
    (hv : ContinuousOn v P) (hl : LocallyPathConnectedSpace P)
    (hf : pathPrimitive F f (v '' (P ∩ U))) (hg : pathPrimitive F g (v '' (P ∩ V)))
    {x : Y} (hx : x ∈ P) (hu : IsOpen U) (hv' : IsOpen V) (xu : x ∈ U) (xv : x ∈ V) :
    localDifference P (f ∘ v) (g ∘ v) x := by
  apply eventually_nhdsWithin_iff.mp
  rw [nhdsWithin_eq_map_subtype_coe hx, eventually_map]
  let W : Set ↥P := Subtype.val ⁻¹' (U ∩ V)
  let a : ↥P := ⟨x,hx⟩
  have ha : a ∈ W := ⟨xu,xv⟩
  filter_upwards [(((hu.inter hv').preimage continuous_subtype_val).pathComponentIn a).mem_nhds
    (mem_pathComponentIn_self ha)] with y hy
  obtain ⟨p,hp⟩ := (show JoinedIn W a y from hy)
  let q := p.map (continuousOn_iff_continuous_domRestrict.mp hv)
  exact (hf q (fun t => ⟨_,⟨(p t).property,(hp t).1⟩,rfl⟩)).symm.trans
    (hg q (fun t => ⟨_,⟨(p t).property,(hp t).2⟩,rfl⟩))

theorem pathPrimitive.mono {S T : Set X} {f : X → G} (h : pathPrimitive F f T)
    (sub : S ⊆ T) : pathPrimitive F f S := fun p hp => h p (fun t => sub (hp t))

theorem pathPrimitive_of_local {S : Set X}
    (add : ∀ {x y z : X} (p : Path x y) (q : Path y z), F (p.trans q) = F p + F q)
    (hom : ∀ {x y : X} (p q : Path x y), p.Homotopic q → F p = F q)
    (f : X → G)
    (loc : ∀ x : ↥S, ∃ U : Set X, IsOpen U ∧ x.val ∈ U ∧ pathPrimitive F f (S ∩ U)) :
    pathPrimitive F f S := by
  choose U op mem h using loc
  intro x y p hp
  obtain ⟨t,t0,mono,⟨N,hN⟩,sub⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (fun i => (op i).preimage p.continuous)
    (fun a _ => mem_iUnion.mpr ⟨⟨p a,hp a⟩,mem _⟩)
  have main (k : ℕ) : F (p.subpath (t 0) (t k)) = f (p (t k)) - f (p (t 0)) := by
    induction k with
    | zero =>
      rw [Path.subpath_self]
      let i : ↥S := ⟨p (t 0),hp _⟩
      exact h i _ (fun _ => ⟨hp _,mem i⟩)
    | succ k ih =>
      obtain ⟨i,hi⟩ := sub k
      have hs : ∀ a, p.subpath (t k) (t (k+1)) a ∈ S ∩ U i := by
        intro a
        have m := mem_range_self (f := (p.subpath (t k) (t (k+1)) : I → X)) a
        rw [Path.range_subpath_of_le _ _ _ (mono (Nat.le_succ k))] at m
        obtain ⟨b,hb,eq⟩ := m
        rw [← eq]
        exact ⟨hp b,hi hb⟩
      have step : F (p.subpath (t k) (t (k+1))) = f (p (t (k+1))) - f (p (t k)) := h i _ hs
      rw [← hom _ _ (Path.Homotopic.subpath_trans_subpath p (t 0) (t k) (t (k+1))),
        add,ih,step]
      abel
  have hh := main N
  rw [t0,hN N le_rfl,Path.subpath_zero_one] at hh
  have cast_eq {a b : X} (ha : a = x) (hb : b = y) : F (p.cast ha hb) = F p := by
    subst a b
    rfl
  rwa [cast_eq,p.source,p.target] at hh

variable {S : Set Y} {v : Y → X}

theorem pathPrimitive_image (hv : IsEmbedding (S.domRestrict v))
    (add : ∀ {x y z : X} (p : Path x y) (q : Path y z), F (p.trans q) = F p + F q)
    (hom : ∀ {x y : X} (p q : Path x y), p.Homotopic q → F p = F q)
    (U : Y → Set Y) (op : ∀ i, IsOpen (U i)) (mem : ∀ i, i ∈ U i)
    (f : Y → X → G) (hf : ∀ i, pathPrimitive F (f i) (v '' (S ∩ U i)))
    (g : Y → G) (hg : ∀ i, i ∈ S → localDifference S g (f i ∘ v) i) :
    ∃ w, pathPrimitive F w (v '' S) := by
  classical
  let w := Function.extend (S.domRestrict v) (S.domRestrict g) (fun _ => 0)
  have eq (i) (hi : i ∈ S) : w (v i) = g i :=
    hv.injective.extend_apply _ _ (⟨i,hi⟩ : S)
  refine ⟨w,pathPrimitive_of_local add hom w ?_⟩
  rintro ⟨_,i,hi,rfl⟩
  obtain ⟨V,sub,ho,hx⟩ := mem_nhds_iff.mp ((hg i hi).and ((op i).mem_nhds (mem i)))
  obtain ⟨W,hw,e⟩ := hv.isInducing.isOpen_iff.mp (ho.preimage (continuous_subtype_val (p := S)))
  have im (x) (h : x ∈ v '' S ∩ W) : x ∈ v '' (S ∩ U i) ∧
      w x - g i = f i x - f i (v i) := by
    obtain ⟨⟨j,hj,rfl⟩,hw'⟩ := h
    have m : (⟨j,hj⟩ : S) ∈ (S.domRestrict v) ⁻¹' W := hw'
    rw [e] at m
    have a := sub (show j ∈ V from m)
    exact ⟨⟨j,⟨hj,a.2⟩,rfl⟩,by rw [eq j hj]; exact a.1 hj⟩
  refine ⟨W,hw,?_,?_⟩
  · change (⟨i,hi⟩ : S) ∈ (S.domRestrict v) ⁻¹' W
    rw [e]
    exact hx
  intro x y p hp
  have ex := (im x (p.source ▸ hp 0)).2
  have ey := (im y (p.target ▸ hp 1)).2
  refine (hf i p (fun t => (im _ (hp t)).1)).trans ?_
  calc
    _ = (f i y - f i (v i)) - (f i x - f i (v i)) := by abel
    _ = _ := by rw [← ex,← ey]; abel

theorem detectedByRims.of_holes [ChartedSpace (ℝ × ℝ) X]
    [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y]
    {K : Type} [Finite K] {D : K → Set Y} {R : K → Set X}
    (hv : IsEmbedding (S.domRestrict v)) (cl : IsClosed S)
    (hl : LocallyPathConnectedSpace S) (hd : ∀ k, IsClosed (D k))
    (dis : Pairwise fun i j => Disjoint (D i) (D j))
    (cov : ∀ x, x ∈ S ∨ ∃ k, x ∈ D k)
    (hr : ∀ k, LocallyPathConnectedSpace ↥(S ∩ D k))
    (sub : ∀ k, v '' (S ∩ D k) ⊆ R k) :
    detectedByRims (v '' S) R := by
  intro H _ A add hom rim
  choose h hh using rim
  have cont := continuousOn_iff_continuous_domRestrict.mpr hv.continuous
  have loc (i : Y) : ∃ U : Set Y, IsOpen U ∧ i ∈ U ∧
      ∃ f, pathPrimitive A f (v '' (S ∩ U)) := by
    by_cases e : i ∈ S
    · obtain ⟨W,hw,hi,cp⟩ := contractible_patch (v i)
      obtain ⟨f,_,hf⟩ := patch_primitive A add hom W cp _ hi
      have ev : ∀ᶠ y in 𝓝[S] i, v y ∈ W := cont i e (hw.mem_nhds hi)
      obtain ⟨U,hu,op,mem⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp ev)
      refine ⟨U,op,mem,f,?_⟩
      intro x y p hp
      apply hf
      intro t
      obtain ⟨z,⟨hz,hz'⟩,he⟩ := hp t
      rw [← he]
      exact hu hz' hz
    refine ⟨Sᶜ,cl.isOpen_compl,e,fun _ => 0,?_⟩
    intro x y p hp
    obtain ⟨z,⟨hz,hz'⟩,_⟩ := hp 0
    exact (hz' hz).elim
  choose U op mem f hf using loc
  have a (i j x) (hi : x ∈ U i) (hj : x ∈ U j) (hx : x ∈ S) :=
    primitive_pull_agree (F := A) cont hl (hf i) (hf j) hx (op i) (op j) hi hj
  have b (i k) (hi : i ∈ S) (hk : i ∈ D k) :
      localDifference (S ∩ D k) (f i ∘ v) (h k ∘ v) i := by
    refine primitive_pull_agree (F := A) (cont.mono inter_subset_left) (hr k)
      ?_ ?_ ⟨hi,hk⟩ (op i) isOpen_univ (mem i) (mem_univ _)
    · exact pathPrimitive.mono (hf i) (image_mono (fun _ hz => ⟨hz.1.1,hz.2⟩))
    exact pathPrimitive.mono (hh k) ((image_mono inter_subset_left).trans (sub k))
  obtain ⟨g,hg⟩ := hole_descent cl hd dis cov U op mem (fun i => f i ∘ v) (fun k => h k ∘ v) a b
  exact pathPrimitive_image hv add hom U op mem f hf g hg

end SteklovLean.Realization.Finite.BridgeScale
