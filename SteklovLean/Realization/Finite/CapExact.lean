module

public import SteklovLean.Realization.Finite.CapPeriods

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set CategoryTheory CategoryTheory.Limits Convexity
open scoped Simplicial unitInterval
namespace SteklovLean.Realization.Finite.CartesianCap
universe u

variable (X : TopCat.{u}) {A : ModuleCat.{u} ℚ}
local notation "S" => TopCat.toSSet.obj X
local notation "K" => chains X
local notation "L" => StdSimplex.homeomorphI

theorem pathValue_edge (F : ∀ {x y : X}, Path x y → (rationals ⟶ A))
    {x y : X} (p : Path x y) : pathValue X F (edge (X := X) p.toContinuousMap) = F p := by
  let q := (X.toSSetObjEquiv _ (edge (X := X) p.toContinuousMap)).comp
    ⟨(L).symm,(L).symm.continuous⟩
  have e : q = p.toContinuousMap := by
    ext t
    simp [q,edge]
  change F (x := q 0) (y := q 1) ⟨q,rfl,rfl⟩ = _
  rw [e]
  cases p with
  | mk a h k => cases h; cases k; rfl

theorem parallel_boundary {x y : X} (p q : Path x y) :
    ((S).ιChainComplex (R := rationals) (edge (X := X) p.toContinuousMap) -
      (S).ιChainComplex (edge (X := X) q.toContinuousMap)) ≫ (K).d 1 0 = 0 := by
  have e (i : Fin 2) :
      (S).δ i (edge (X := X) p.toContinuousMap) =
        (S).δ i (edge (X := X) q.toContinuousMap) := by
    apply (X.toSSetObjEquiv _).injective
    ext z
    have hz : z = .single 0 := Subsingleton.elim _ _
    rw [hz,TopCat.toSSetObjEquiv_δ_apply,TopCat.toSSetObjEquiv_δ_apply]
    fin_cases i <;> simp [edge]
  rw [Preadditive.sub_comp,(S).ιChainComplex_d rationals (n := 0),
    (S).ιChainComplex_d rationals (n := 0)]
  simp only [e,sub_self]

theorem exact_periods [PathConnectedSpace X]
    (F : ∀ {x y : X}, Path x y → (rationals ⟶ A))
    (add : ∀ {x y z : X} (p : Path x y) (q : Path y z), F (p.trans q) = F p + F q)
    (P : (K).X 1 ⟶ A) (hp : ∀ a : S _⦋1⦌, (S).ιChainComplex a ≫ P = pathValue X F a)
    (l : (K).homology 1 ⟶ A) (hl : (K).homologyπ 1 ≫ l = (K).iCycles 1 ≫ P) :
    l = 0 ↔ ∃ f : X → (rationals ⟶ A), ∀ {x y : X} (p : Path x y), F p = f y - f x := by
  constructor
  · intro h
    rw [h,comp_zero] at hl
    have eq {x y : X} (p q : Path x y) : F p = F q := by
      have hz := congrArg (fun g => (K).liftCycles _ _ (by simp) (parallel_boundary X p q) ≫ g)
        hl.symm
      rw [← Category.assoc,(K).liftCycles_i,Preadditive.sub_comp,hp,hp,
        pathValue_edge,pathValue_edge,comp_zero] at hz
      exact sub_eq_zero.mp hz
    let o := Classical.arbitrary X
    let r (x : X) := PathConnectedSpace.somePath o x
    refine ⟨fun x => F (r x),?_⟩
    intro x y p
    change F p = F (r y) - F (r x)
    rw [← eq ((r x).trans p) (r y),add]
    abel
  · rintro ⟨f,hf⟩
    let d : (K).X 0 ⟶ A := Sigma.desc (fun v : S _⦋0⦌ => f (vertex X v))
    have hv (v : S _⦋0⦌) : (S).ιChainComplex v ≫ d = f (vertex X v) := Sigma.ι_comp_desc _ _
    have he : P = (K).d 1 0 ≫ d := by
      apply SSet.chainComplex_hom_ext
      intro a
      rw [hp,← Category.assoc,(S).ιChainComplex_d rationals (n := 0)]
      simp [pathValue,hf,Fin.sum_univ_succ,Preadditive.add_comp,Preadditive.neg_comp,hv,
        sub_eq_add_neg,vertex]
    rw [← cancel_epi ((K).homologyπ 1),hl,he,← Category.assoc,
      HomologicalComplex.iCycles_d,zero_comp,comp_zero]

/-- Every linear map on rational first homology is realized by an additive
homotopy invariant of paths, by extending the projection from cycles. -/
theorem realize_periods (l : (K).homology 1 ⟶ A) :
    ∃ F : ∀ {x y : X}, Path x y → (rationals ⟶ A),
      (∀ {x y z : X} (p : Path x y) (q : Path y z), F (p.trans q) = F p + F q) ∧
      (∀ {x y : X} (p q : Path x y), p.Homotopic q → F p = F q) ∧
      ∃ P : (K).X 1 ⟶ A, (∀ a : S _⦋1⦌, (S).ιChainComplex a ≫ P = pathValue X F a) ∧
        (K).homologyπ 1 ≫ l = (K).iCycles 1 ≫ P := by
  obtain ⟨P,hP,hz⟩ := extend_cycles (chains X)
  let V : S _⦋1⦌ → (rationals ⟶ (K).homology 1) := fun a => (S).ιChainComplex a ≫ P
  have rel := edge_relation X P hz
  refine ⟨fun p => V (edge (X := X) p.toContinuousMap) ≫ l,?_,?_,P ≫ l,?_,?_⟩
  · intro x y z p q
    simp only [edge_add V rel p q,Preadditive.add_comp]
  · intro x y p q h
    simp only [edge_hom V rel p q h]
  · intro a
    let g := X.toSSetObjEquiv _ a
    let p := g.comp ⟨(L).symm,(L).symm.continuous⟩
    have e : edge (X := X) p = a := by
      apply (X.toSSetObjEquiv _).injective
      ext z
      simp [edge,p,g]
    change _ = V (edge (X := X) p) ≫ l
    rw [e,← Category.assoc]
  · rw [← Category.assoc,hP]

end SteklovLean.Realization.Finite.CartesianCap


