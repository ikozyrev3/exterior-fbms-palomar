module

public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import SteklovLean.Realization.Finite.CapPathCover

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Topology Convexity CategoryTheory
open scoped Simplicial unitInterval
namespace SteklovLean.Realization.Finite.CartesianCap
universe u
variable {X : TopCat.{u}} {G : Type*} [AddCommGroup G]
local notation "S" => TopCat.toSSet.obj X
local notation "L" => StdSimplex.homeomorphI

def edge (p : C(I,X)) : S _⦋1⦌ :=
  (X.toSSetObjEquiv _).symm (p.comp ⟨L,(L).continuous⟩)

/-- Two affine projections from the standard triangle to the interval. -/
def proj (f : Fin 3 → Fin 2) : C(StdSimplex ℝ (Fin 3),I) :=
  ⟨fun z => L (z.map f),(L).continuous.comp (StdSimplex.continuous_map (R := ℝ) f)⟩

theorem proj_face (f : Fin 3 → Fin 2) (i : Fin 3)
    (z : StdSimplex ℝ (Fin 2)) :
    proj f (z.map i.succAbove) = L (z.map (f ∘ i.succAbove)) := by
  simp only [proj,ContinuousMap.coe_mk,StdSimplex.map_map,Function.comp_def]

theorem triangle (F : S _⦋1⦌ → G)
    (rel : ∀ tri : S _⦋2⦌, F ((S).δ 0 tri) - F ((S).δ 1 tri) + F ((S).δ 2 tri) = 0)
    (H : C(I × I,X)) :
    F (edge (X := X) ⟨fun t => H (t,1),by fun_prop⟩) -
    F (edge (X := X) ⟨fun t => H (t,t),by fun_prop⟩) +
    F (edge (X := X) ⟨fun t => H (0,t),by fun_prop⟩) = 0 := by
  let a : Fin 3 → Fin 2 := ![0,0,1]
  let b : Fin 3 → Fin 2 := ![0,1,1]
  let tri : S _⦋2⦌ := (X.toSSetObjEquiv _).symm (H.comp ((proj a).prodMk (proj b)))
  have face (i : Fin 3) (z : StdSimplex ℝ (Fin 2)) :
      X.toSSetObjEquiv _ ((S).δ i tri) z =
        H (L (z.map (a ∘ i.succAbove)), L (z.map (b ∘ i.succAbove))) := by
    rw [TopCat.toSSetObjEquiv_δ_apply]
    simp only [tri,Equiv.apply_symm_apply,ContinuousMap.comp_apply]
    change H (proj a (z.map i.succAbove),proj b (z.map i.succAbove)) = _
    rw [proj_face,proj_face]
  have a0 : a ∘ (0 : Fin 3).succAbove = id := by funext i; fin_cases i <;> rfl
  have b0 : b ∘ (0 : Fin 3).succAbove = fun _ => 1 := by funext i; fin_cases i <;> rfl
  have a1 : a ∘ (1 : Fin 3).succAbove = id := by funext i; fin_cases i <;> rfl
  have b1 : b ∘ (1 : Fin 3).succAbove = id := by funext i; fin_cases i <;> rfl
  have a2 : a ∘ (2 : Fin 3).succAbove = fun _ => 0 := by funext i; fin_cases i <;> rfl
  have b2 : b ∘ (2 : Fin 3).succAbove = id := by funext i; fin_cases i <;> rfl
  convert rel tri using 3 <;> congr 1 <;> apply (X.toSSetObjEquiv _).injective <;>
    ext z <;> simp only [edge,Equiv.apply_symm_apply,ContinuousMap.comp_apply,
      ContinuousMap.coe_mk,face,a0,b0,a1,b1,a2,b2,
      StdSimplex.map_id,StdSimplex.map_const,StdSimplex.homeomorphI_single_zero,
      StdSimplex.homeomorphI_single_one]

variable (F : (TopCat.toSSet.obj X) _⦋1⦌ → G)
  (rel : ∀ tri : (TopCat.toSSet.obj X) _⦋2⦌, F (((TopCat.toSSet.obj X)).δ 0 tri) - F (((TopCat.toSSet.obj X)).δ 1 tri) + F (((TopCat.toSSet.obj X)).δ 2 tri) = 0)
include rel

theorem constant_zero (x : X) : F (edge (X := X) (ContinuousMap.const I x)) = 0 := by
  have h := triangle F rel (ContinuousMap.const (I × I) x)
  change F (edge (X := X) (ContinuousMap.const I x)) - F (edge (X := X) (ContinuousMap.const I x)) +
    F (edge (X := X) (ContinuousMap.const I x)) = 0 at h
  simpa using h

theorem edge_hom {x y : X} (p q : Path x y) (h : p.Homotopic q) :
    F (edge (X := X) p.toContinuousMap) = F (edge (X := X) q.toContinuousMap) := by
  obtain ⟨H⟩ := h
  have a := triangle F rel ⟨fun z => H z,by fun_prop⟩
  have b := triangle F rel ⟨fun z => H z.swap,by fun_prop⟩
  let d : C(I,X) := ⟨fun t => H (t,t),by fun_prop⟩
  have eq (g k : C(I,X)) (he : ∀ t, g t = k t) : F (edge (X := X) g) = F (edge (X := X) k) :=
    congrArg _ (congrArg _ (ContinuousMap.ext he))
  change F (edge (X := X) ⟨fun t => H (t,1),by fun_prop⟩) - F (edge (X := X) d) + F (edge (X := X) ⟨fun t => H (0,t),by fun_prop⟩) = 0 at a
  change F (edge (X := X) ⟨fun t => H (1,t),by fun_prop⟩) - F (edge (X := X) d) + F (edge (X := X) ⟨fun t => H (t,0),by fun_prop⟩) = 0 at b
  rw [eq _ (ContinuousMap.const I y) (fun t => H.target t),constant_zero F rel,
    eq ⟨fun t => H (0,t),by fun_prop⟩ p.toContinuousMap (fun t => H.apply_zero t)] at a
  rw [eq _ q.toContinuousMap (fun t => H.apply_one t),
    eq ⟨fun t => H (t,0),by fun_prop⟩ (ContinuousMap.const I x) (fun t => H.source t),constant_zero F rel] at b
  change 0 - F (edge (X := X) d) + F (edge (X := X) p.toContinuousMap) = 0 at a
  change F (edge (X := X) q.toContinuousMap) - F (edge (X := X) d) + 0 = 0 at b
  exact (neg_add_eq_zero.mp (by simpa using a)).symm.trans
    (sub_eq_zero.mp (by simpa using b)).symm

theorem edge_add {x y z : X} (p : Path x y) (q : Path y z) :
    F (edge (X := X) (p.trans q).toContinuousMap) =
      F (edge (X := X) p.toContinuousMap) + F (edge (X := X) q.toContinuousMap) := by
  let m : I × I → I := fun t => ⟨(t.1.val + t.2.val)/2,by
    constructor <;> linarith [t.1.property.1,t.1.property.2,t.2.property.1,t.2.property.2]⟩
  have cm : Continuous m := by unfold m; fun_prop
  let H : C(I × I,X) := ⟨fun t => (p.trans q) (m t),(p.trans q).continuous.comp cm⟩
  have h := triangle F rel H
  have left : (⟨fun t => H (0,t),by fun_prop⟩ : C(I,X)) = p.toContinuousMap := by
    ext t
    change (p.trans q) (m (0,t)) = p t
    rw [Path.trans_apply,dite_eq_left (by simp [m]; linarith [t.property.2])]
    apply congrArg p
    ext; simp [m]; ring
  have right : (⟨fun t => H (t,1),by fun_prop⟩ : C(I,X)) = q.toContinuousMap := by
    ext t
    change (p.trans q) (m (t,1)) = q t
    rw [Path.trans_apply]
    split
    · next ht =>
        have tz : t = 0 := by
          ext
          change (t.val + 1)/2 ≤ 1/2 at ht
          change t.val = 0
          linarith [t.property.1]
        subst t
        rw [q.source]
        refine Eq.trans ?_ p.target
        apply congrArg p
        ext; simp [m]
    · apply congrArg q
      ext; simp [m]; ring
  have diag : (⟨fun t => H (t,t),by fun_prop⟩ : C(I,X)) = (p.trans q).toContinuousMap := by
    ext t
    exact congrArg (p.trans q) (show m (t,t) = t by ext; simp [m])
  rw [left,right,diag] at h
  exact sub_eq_zero.mp (neg_eq_zero.mp (by convert h using 1; abel))


/-- Modulo a finitely generated subgroup, a singular cocycle on the
surface is a coboundary on every singular edge. -/
theorem finite_edge_defect [ChartedSpace (ℝ × ℝ) X] [SecondCountableTopology X]
    [CompactSpace X] [T2Space X] [PathConnectedSpace X] :
    ∃ s : Set G, s.Finite ∧ ∃ f : X → G, ∀ a : S _⦋1⦌,
      F a - (f (X.toSSetObjEquiv _ a ((L).symm 1)) -
        f (X.toSSetObjEquiv _ a ((L).symm 0))) ∈ AddSubgroup.closure s := by
  classical
  let o := Classical.arbitrary X
  let r (x : X) := PathConnectedSpace.somePath o x
  let V {x y : X} (p : Path x y) := F (edge (X := X) p.toContinuousMap)
  obtain ⟨s,fin,per⟩ := finite_periods (X := X) (fun p => V p) (edge_add F rel) (edge_hom F rel)
  refine ⟨s,fin,fun x => V (r x),?_⟩
  intro a
  let g := X.toSSetObjEquiv _ a
  let x := g ((L).symm 0)
  let y := g ((L).symm 1)
  let p : Path x y := { toFun := fun t => g ((L).symm t),
                         continuous_toFun := g.continuous.comp (L).symm.continuous,
                         source' := rfl,
                         target' := rfl }
  have eq : edge (X := X) p.toContinuousMap = a := by
    apply (X.toSSetObjEquiv _).injective
    ext z
    rw [edge,Equiv.apply_symm_apply]
    change g ((L).symm (L z)) = g z
    rw [Homeomorph.symm_apply_apply]
  have h := (AddSubgroup.closure s).sub_mem
    (per o (((r x).trans p).trans (r y).symm)) (per o ((r y).trans (r y).symm))
  unfold V at h
  rw [edge_add F rel,edge_add F rel,edge_add F rel,eq] at h
  change F a - (V (r y) - V (r x)) ∈ _
  unfold V
  convert h using 1
  abel

end SteklovLean.Realization.Finite.CartesianCap


