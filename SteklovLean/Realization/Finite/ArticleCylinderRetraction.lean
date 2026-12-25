module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import SteklovLean.Realization.Finite.ArticleClosedPrimitive
public import SteklovLean.Realization.Finite.ArticleForcedFullCylinder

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

/-! Primitives on the full bridge from either attaching circle. -/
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

include add hom in
theorem primitive_deformation {S T : Set X} {f : X → G}
    (hf : pathPrimitive F f S) (r : C(↥T,X)) (hr : ∀ x, r x ∈ S)
    (H : (⟨Subtype.val,continuous_subtype_val⟩ : C(↥T,X)).Homotopy r) :
    ∃ g, pathPrimitive F g T := by
  classical
  let g (x : X) := if h : x ∈ T then f (r ⟨x,h⟩) - F (H.evalAt ⟨x,h⟩) else 0
  refine ⟨g,?_⟩
  intro x y p hp
  have hx : x ∈ T := p.source ▸ hp 0
  have hy : y ∈ T := p.target ▸ hp 1
  let a : ↥T := ⟨x,hx⟩
  let b : ↥T := ⟨y,hy⟩
  let l : Path a b :=
    { toFun := fun t => ⟨p t,hp t⟩
      continuous_toFun := p.continuous.subtype_mk _
      source' := Subtype.ext p.source
      target' := Subtype.ext p.target }
  have e := hom _ _ (Path.Homotopic.map_trans_evalAt H l)
  have ep : F (l.map r.continuous) = f (r b) - f (r a) := hf _ (fun t => hr (l t))
  rw [add,add,ep] at e
  change F p + F (H.evalAt b) = _ at e
  simp only [g,dite_eq_left hx,dite_eq_left hy]
  change F p = f (r b) - F (H.evalAt b) - (f (r a) - F (H.evalAt a))
  rw [eq_sub_iff_add_eq.mpr e]
  abel

include add hom in
theorem primitive_fullCylinder {S : Set X} {f : X → G}
    (hf : pathPrimitive F f S) {B : fullCylinder → X} (hb : IsEmbedding B)
    (t : Icc (0:ℝ) 1) (edge : ∀ z, B (t,z) ∈ S) :
    ∃ g, pathPrimitive F g (range B) := by
  let e := hb.toHomeomorph
  let r : C(↥(range B),X) := ⟨fun x => B (t,(e.symm x).2),hb.continuous.comp (continuous_const.prodMk e.symm.continuous.snd)⟩
  refine primitive_deformation F add hom hf r (fun x => edge _) ?_
  let m (s u : Icc (0:ℝ) 1) : Icc (0:ℝ) 1 :=
    ⟨(1-s.val)*u.val+s.val*t.val,by
      constructor
      · exact add_nonneg (mul_nonneg (sub_nonneg.mpr s.property.2) u.property.1)
          (mul_nonneg s.property.1 t.property.1)
      nlinarith [mul_le_mul_of_nonneg_left u.property.2 (sub_nonneg.mpr s.property.2),
        mul_le_mul_of_nonneg_left t.property.2 s.property.1]⟩
  have cm : Continuous (Function.uncurry m) := by unfold Function.uncurry m; fun_prop
  exact {
    toFun := fun p => B (m p.1 (e.symm p.2).1,(e.symm p.2).2)
    continuous_toFun := hb.continuous.comp ((cm.comp
      (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd).fst)).prodMk
      (e.symm.continuous.comp continuous_snd).snd)
    map_zero_left := fun x => by
      have eq (u) : m 0 u = u := by ext; simp [m]
      simp only [eq,Prod.mk.eta]
      exact congrArg Subtype.val (e.apply_symm_apply x)
    map_one_left := fun x => by
      have eq (u) : m 1 u = t := by ext; simp [m]
      simp only [eq]
      rfl }

variable {K : Type} {B : K → Set X}

end SteklovLean.Realization.Finite.BridgeScale
