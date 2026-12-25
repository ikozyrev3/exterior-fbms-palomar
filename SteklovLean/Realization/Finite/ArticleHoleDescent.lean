module

public import SteklovLean.Realization.Finite.ArticlePrimitiveDescent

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

/-! Extending local differences over disjoint closed holes. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder isCompact_time_truncation)
open FinitePunctureCompactness FinitePunctureHausdorff
open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureOpenCharts

variable {Y G K : Type} [TopologicalSpace Y] [AddCommGroup G] [Finite K]
  {S : Set Y} {D : K → Set Y}


theorem hole_descent [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y]
    (cl : IsClosed S) (hd : ∀ k, IsClosed (D k))
    (dis : Pairwise fun i j => Disjoint (D i) (D j))
    (cov : ∀ x, x ∈ S ∨ ∃ k, x ∈ D k)
    (U : Y → Set Y) (op : ∀ x, IsOpen (U x)) (mem : ∀ x, x ∈ U x)
    (f : Y → Y → G) (h : K → Y → G)
    (agree : ∀ i j x, x ∈ U i → x ∈ U j → x ∈ S → localDifference S (f i) (f j) x)
    (rim : ∀ i k, i ∈ S → i ∈ D k → localDifference (S ∩ D k) (f i) (h k) i) :
    ∃ g : Y → G, ∀ i, i ∈ S → localDifference S g (f i) i := by
  classical
  have ext (i : Y) : ∃ V : Set Y, IsOpen V ∧ i ∈ V ∧ V ⊆ U i ∧
      ∃ w : Y → G, (∀ y ∈ V ∩ S, w y = f i y) ∧
        ∀ k, ∀ y ∈ V ∩ D k, w y = h k y - h k i + f i i := by
    have ev : ∀ᶠ y in 𝓝 i, ∀ k, y ∈ S ∩ D k → f i y - f i i = h k y - h k i := by
      apply eventually_all.mpr
      intro k
      by_cases e : i ∈ S ∩ D k
      · exact rim i k e.1 e.2
      filter_upwards [(cl.inter (hd k)).isOpen_compl.mem_nhds e] with y hy
      exact fun a => (hy a).elim
    obtain ⟨V,hv,ho,hi⟩ := mem_nhds_iff.mp (ev.and ((op i).mem_nhds (mem i)))
    let w := fun y => if e : ∃ k, y ∈ D k then h e.choose y - h e.choose i + f i i else f i y
    refine ⟨V,ho,hi,fun y hy => (hv hy).2,w,?_,?_⟩
    · rintro y ⟨hy,hs⟩
      unfold w
      split
      · next e =>
        rw [← (hv hy).1 _ ⟨hs,e.choose_spec⟩,sub_add_cancel]
      rfl
    rintro k y ⟨hy,he⟩
    have e : ∃ j, y ∈ D j := ⟨k,he⟩
    have eq : e.choose = k := by
      by_contra hn
      exact disjoint_left.mp (dis hn) e.choose_spec he
    simp only [w,dite_eq_left e,eq]
  choose V ho hi sub w hw hw' using ext
  let P : Option K → Set Y := fun k => Option.elim k S D
  have cover (x) : ∃ j, x ∈ P j := by
    rcases cov x with hx|⟨k,hx⟩
    · exact ⟨none,hx⟩
    exact ⟨some k,hx⟩
  have a (i j x) (xi : x ∈ V i) (xj : x ∈ V j) (k) :
      localDifference (P k) (w i) (w j) x := by
    have near : ∀ᶠ y in 𝓝 x, y ∈ V i ∩ V j := inter_mem ((ho i).mem_nhds xi) ((ho j).mem_nhds xj)
    cases k with
    | none =>
      by_cases e : x ∈ S
      · filter_upwards [near,agree i j x (sub i xi) (sub j xj) e] with y hy he
        intro s
        rw [hw i y ⟨hy.1,s⟩,hw j y ⟨hy.2,s⟩,hw i x ⟨xi,e⟩,hw j x ⟨xj,e⟩]
        exact he s
      filter_upwards [cl.isOpen_compl.mem_nhds e] with y hy
      exact fun s => (hy s).elim
    | some k =>
      by_cases e : x ∈ D k
      · filter_upwards [near] with y hy
        intro s
        rw [hw' i k y ⟨hy.1,s⟩,hw' j k y ⟨hy.2,s⟩,hw' i k x ⟨xi,e⟩,hw' j k x ⟨xj,e⟩]
        abel
      filter_upwards [(hd k).isOpen_compl.mem_nhds e] with y hy
      exact fun s => (hy s).elim
  obtain ⟨g,hg⟩ := finite_difference_descent P cover V ho hi w a
  refine ⟨g,?_⟩
  intro i s
  filter_upwards [hg i i (hi i),(ho i).mem_nhds (hi i)] with y hy hv
  intro sy
  rw [hy,hw i y ⟨hv,sy⟩,hw i i ⟨hi i,s⟩]

end SteklovLean.Realization.Finite.BridgeScale
