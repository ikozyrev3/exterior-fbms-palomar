module

public import Mathlib.Topology.Homotopy.Lifting
public import SteklovLean.Realization.Finite.ArticleCylinderPeriods
public import SteklovLean.Realization.Finite.ArticleCylinderRetraction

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

/-! One period suffices on each embedded attaching circle. -/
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
    (F : ∀ {x y : X}, Path x y → G)
    (add : ∀ {x y z : X} (p : Path x y) (q : Path y z), F (p.trans q) = F p + F q)
    (hom : ∀ {x y : X} (p q : Path x y), p.Homotopic q → F p = F q)

omit [AddCommGroup G] in
theorem pathValue_congr {x y z w : X} (p : Path x y) (r : Path z w)
    (e : ∀ t, p t = r t) : F p = F r := by
  obtain rfl : x = z := by simpa using e 0
  obtain rfl : y = w := by simpa using e 1
  exact congrArg F (Path.ext (funext e))

include add hom in
theorem real_primitive (u : C(ℝ,X)) :
    ∃ f : ℝ → G, ∀ {x y : ℝ} (p : Path x y), F (p.map u.continuous) = f y - f x := by
  let r (x : ℝ) := PathConnectedSpace.somePath 0 x
  refine ⟨fun x => F ((r x).map u.continuous),?_⟩
  intro x y p
  have e := hom _ _ ((SimplyConnectedSpace.paths_homotopic ((r x).trans p) (r y)).map u)
  rw [Path.map_trans,add] at e
  exact eq_sub_of_add_eq' e

include add hom in
theorem circle_period {u : Real.Angle → X} (hu : IsEmbedding u) :
    ∃ c : G, ∀ {H : Type} [AddCommGroup H] (q : G →+ H), q c = 0 →
      ∃ f, pathPrimitive (fun p => q (F p)) f (range u) := by
  let L := 2 * Real.pi
  let v : C(ℝ,X) := ⟨fun a => u a,hu.continuous.comp Real.Angle.continuous_coe⟩
  obtain ⟨f,hf⟩ := real_primitive F add hom v
  refine ⟨f L - f 0,?_⟩
  intro H _ q hq
  have per : Function.Periodic (q ∘ f) L := by
    intro a
    let p := PathConnectedSpace.somePath 0 a
    let t : ℝ → ℝ := fun x => x + L
    have ht : Continuous t := continuous_id.add continuous_const
    have e := pathValue_congr F ((p.map ht).map v.continuous) (p.map v.continuous)
      (fun s => congrArg u (AddCircle.coe_add_period L (p s)))
    rw [hf,hf] at e
    change f (a + L) - f (0 + L) = f a - f 0 at e
    rw [zero_add] at e
    rw [map_sub] at hq
    have eq := congrArg q e
    rw [map_sub,map_sub,sub_eq_zero.mp hq] at eq
    exact sub_left_inj.mp eq
  have desc (a : ℝ) : q (f (Real.Angle.toReal a)) = q (f a) := by
    have zero : (((Real.Angle.toReal a - a : ℝ) : AddCircle L)) = 0 := by
      rw [AddCircle.coe_sub,sub_eq_zero]
      exact Real.Angle.coe_toReal _
    obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff L).mp zero
    have eq : a + n • L = Real.Angle.toReal a := by rw [hn]; abel
    exact eq ▸ per.zsmul n a
  let e := hu.toHomeomorph
  classical
  let g (x : X) := if h : x ∈ range u then q (f (e.symm ⟨x,h⟩).toReal) else 0
  refine ⟨g,?_⟩
  intro x y p hp
  let s : C(unitInterval,Real.Angle) :=
    ⟨fun t => e.symm ⟨p t,hp t⟩,e.symm.continuous.comp (p.continuous.subtype_mk _)⟩
  have cov : IsCoveringMap ((↑) : ℝ → Real.Angle) := AddCircle.isCoveringMap_coe L
  let r := cov.liftPath s (s 0).toReal (Real.Angle.coe_toReal _).symm
  have lift : ((↑) : ℝ → Real.Angle) ∘ r = s := cov.liftPath_lifts _ _ _
  let l : Path (r 0) (r 1) := { toContinuousMap := r, source' := rfl, target' := rfl }
  have eq (t) : p t = v (r t) := by
    have h : (r t : Real.Angle) = s t := congrFun lift t
    change p t = u (r t)
    rw [h]
    exact (congrArg Subtype.val (e.apply_symm_apply ⟨p t,hp t⟩)).symm
  have val (t) : g (p t) = q (f (r t)) := by
    simp only [g,dite_eq_left (hp t)]
    change q (f (s t).toReal) = _
    rw [← congrFun lift t,Function.comp_apply,desc]
  change q (F p) = g y - g x
  rw [pathValue_congr F p (l.map v.continuous) eq,hf,map_sub,← val,← val,p.target,p.source]

include add hom in
theorem cylinder_periods {K : Type} (B : K → fullCylinder → X) (hb : ∀ i, IsEmbedding (B i)) :
    ∃ c : K → G, let q := QuotientAddGroup.mk' (AddSubgroup.closure (range c));
      ∀ i, ∃ f, pathPrimitive (fun p => q (F p)) f (range (B i)) := by
  let v : Real.Angle → fullCylinder := fun z => (0,z)
  have hv : IsEmbedding v := by
    have hc : Continuous v := continuous_const.prodMk continuous_id
    exact (show Function.LeftInverse Prod.snd v from fun _ => rfl).isEmbedding continuous_snd hc
  choose c hc using fun i => circle_period F add hom ((hb i).comp hv)
  let q := QuotientAddGroup.mk' (AddSubgroup.closure (range c))
  refine ⟨c,?_⟩
  intro _ i
  have h : q (c i) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure (mem_range_self i))
  obtain ⟨f,hf⟩ := hc i q h
  exact primitive_fullCylinder (fun p => q (F p)) (fun p s => by rw [add,map_add])
    (fun p s e => congrArg q (hom p s e)) hf (hb i) 0 (fun z => ⟨z,rfl⟩)

def detectedByRims {K : Type} (S : Set X) (R : K → Set X) :=
  ∀ {H : Type} [AddCommGroup H] (A : ∀ {x y : X}, Path x y → H),
    (∀ {x y z : X} (p : Path x y) (q : Path y z), A (p.trans q) = A p + A q) →
    (∀ {x y : X} (p q : Path x y), p.Homotopic q → A p = A q) →
    (∀ i, ∃ f, pathPrimitive A f (R i)) → ∃ f, pathPrimitive A f S

theorem detectedByRims.common {K : Type} {S T : Set X} (B : K → fullCylinder → X)
    (hb : ∀ i, IsEmbedding (B i))
    (hs : detectedByRims S (fun i => range fun z => B i (0,z)))
    (ht : detectedByRims T (fun i => range fun z => B i (1,z)))
    (ha : ∀ {x y z : X} (p : Path x y) (q : Path y z), F (p.trans q) = F p + F q)
    (hh : ∀ {x y : X} (p q : Path x y), p.Homotopic q → F p = F q) :
    ∃ c : K → G, let q := QuotientAddGroup.mk' (AddSubgroup.closure (range c));
      (∃ f, pathPrimitive (fun p => q (F p)) f S) ∧
      (∃ g, pathPrimitive (fun p => q (F p)) g T) ∧
      ∀ i, ∃ u, pathPrimitive (fun p => q (F p)) u (range (B i)) := by
  obtain ⟨c,hc⟩ := cylinder_periods F ha hh B hb
  let q := QuotientAddGroup.mk' (AddSubgroup.closure (range c))
  have rim (t : Icc (0:ℝ) 1) (i : K) :
      ∃ f, pathPrimitive (fun p => q (F p)) f (range fun z => B i (t,z)) := by
    obtain ⟨f,hf⟩ := hc i
    refine ⟨f,?_⟩
    intro x y p hp
    apply hf
    intro s
    obtain ⟨z,hz⟩ := hp s
    exact ⟨(t,z),hz⟩
  exact ⟨c,hs (fun p => q (F p)) (fun p s => by rw [ha,map_add])
    (fun p s e => congrArg q (hh p s e)) (rim 0),
    ht (fun p => q (F p)) (fun p s => by rw [ha,map_add])
    (fun p s e => congrArg q (hh p s e)) (rim 1),hc⟩

theorem bandLadder.meridian_rank_le [ChartedSpace (ℝ × ℝ) X] [CompactSpace X] {K : Type} [Finite K]
    {b : ℕ} [NeZero b] {S T : Set X} {R D : ZMod b → Set X} (C : K → fullCylinder → X)
    (h : bandLadder S T R D) (contact : twoContacts (cappedBandPart S T R D) (fun i => range (C i)))
    (pieces : ∀ i, let P := Sum.elim (cappedBandPart S T R D) (fun i => range (C i)) i;
                   IsClosed P ∧ LocallyPathConnectedSpace P)
    (cov : ∀ x, ∃ i, x ∈ Sum.elim (cappedBandPart S T R D) (fun i => range (C i)) i)
    (bands : ∀ i, ContractibleSpace (R i)) (disks : ∀ i, ContractibleSpace (D i))
    (hb : ∀ i, IsEmbedding (C i))
    (hs : detectedByRims S (fun i => range fun z => C i (0,z)))
    (ht : detectedByRims T (fun i => range fun z => C i (1,z))) :
    firstRationalRank X ≤ ↑(2 * Nat.card K) := by
  refine h.rank_le contact pieces cov bands disks ?_
  intro H _ A ha hh
  exact detectedByRims.common A C hb hs ht ha hh

end SteklovLean.Realization.Finite.BridgeScale
