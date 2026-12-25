module

public import SteklovLean.Realization.Finite.CapFiniteHomology

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set CategoryTheory CategoryTheory.Limits Convexity
open scoped Simplicial unitInterval
namespace SteklovLean.Realization.Finite.CartesianCap
universe u

theorem simplex_contractible (M : Type*) [Finite M] (o : M) :
    ContractibleSpace (StdSimplex ℝ M) := by
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine ⟨.single o,⟨{
    toFun := fun z => convexCombPair (R := ℝ)
      (unitInterval.symm z.1) z.1 (unitInterval.nonneg _) (unitInterval.nonneg _)
      (by simp) z.2 (.single o)
    continuous_toFun := ?_
    map_zero_left := by intro x; simp
    map_one_left := by intro x; simp }⟩⟩
  rw [(StdSimplex.isEmbedding_toFun_comp_weights _ _).continuous_iff]
  unfold Function.comp
  refine continuous_pi (fun i => ?_)
  simp only [unitInterval.coe_symm_eq, StdSimplex.weights_convexCombPair, Finsupp.coe_add,
    Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h := (StdSimplex.isEmbedding_toFun_comp_weights ℝ M).continuous
  exact ((continuous_const.sub continuous_fst.subtype_val).mul
    ((continuous_apply i).comp (h.comp continuous_snd))).add
      (continuous_fst.subtype_val.mul continuous_const)

local notation "L" => StdSimplex.homeomorphI
local notation "T" => StdSimplex ℝ (Fin 3)

def side (i : Fin 3) : Path ((.single (i.succAbove 0)) : T) (.single (i.succAbove 1)) where
  toFun t := ((L).symm t).map i.succAbove
  continuous_toFun := (StdSimplex.continuous_map (R := ℝ) i.succAbove).comp (L).symm.continuous
  source' := by simp
  target' := by simp

variable (X : TopCat.{u}) {G : Type*} [AddCommGroup G]
local notation "S" => TopCat.toSSet.obj X

def pathValue (F : ∀ {x y : X}, Path x y → G) (a : S _⦋1⦌) : G :=
  let p := (X.toSSetObjEquiv _ a).comp ⟨(L).symm,(L).symm.continuous⟩
  F (x := p 0) (y := p 1) ⟨p,rfl,rfl⟩

theorem path_relation (F : ∀ {x y : X}, Path x y → G)
    (add : ∀ {x y z : X} (p : Path x y) (q : Path y z), F (p.trans q) = F p + F q)
    (hom : ∀ {x y : X} (p q : Path x y), p.Homotopic q → F p = F q)
    (t : S _⦋2⦌) :
    pathValue X F ((S).δ 0 t) - pathValue X F ((S).δ 1 t) +
      pathValue X F ((S).δ 2 t) = 0 := by
  let f := X.toSSetObjEquiv _ t
  have eq (i : Fin 3) : pathValue X F ((S).δ i t) = F ((side i).map f.continuous) := by
    let p := (X.toSSetObjEquiv _ ((S).δ i t)).comp ⟨(L).symm,(L).symm.continuous⟩
    have e : p = ((side i).map f.continuous).toContinuousMap := by
      ext z
      exact TopCat.toSSetObjEquiv_δ_apply t i _
    change F (x := p 0) (y := p 1) ⟨p,rfl,rfl⟩ = _
    rw [e]
    have eta {x y : X} (q : Path x y) :
        F (x := q 0) (y := q 1) ⟨q.toContinuousMap,rfl,rfl⟩ = F q := by
      cases q with
      | mk a h k => cases h; cases k; rfl
    exact eta _
  let := simplex_contractible (Fin 3) 0
  have h := (SimplyConnectedSpace.paths_homotopic ((side 2).trans (side 0)) (side 1)).map f
  rw [Path.map_trans] at h
  rw [eq,eq,eq,← hom _ _ h,add]
  abel

local notation "K" => chains X

theorem period_descent {A : ModuleCat.{u} ℚ}
    (F : ∀ {x y : X}, Path x y → (rationals ⟶ A))
    (add : ∀ {x y z : X} (p : Path x y) (q : Path y z), F (p.trans q) = F p + F q)
    (hom : ∀ {x y : X} (p q : Path x y), p.Homotopic q → F p = F q) :
    ∃ P : (K).X 1 ⟶ A, (∀ a : S _⦋1⦌, (S).ιChainComplex a ≫ P = pathValue X F a) ∧
      ∃! l : (K).homology 1 ⟶ A, (K).homologyπ 1 ≫ l = (K).iCycles 1 ≫ P := by
  let P : (K).X 1 ⟶ A := Sigma.desc (pathValue X F)
  have hp (a : S _⦋1⦌) : (S).ιChainComplex a ≫ P = pathValue X F a := Sigma.ι_comp_desc _ _
  have zero : (K).d 2 1 ≫ P = 0 := by
    apply SSet.chainComplex_hom_ext
    intro t
    rw [← Category.assoc,(S).ιChainComplex_d rationals (n := 1)]
    simpa [Fin.sum_univ_succ,Preadditive.add_comp,Preadditive.neg_comp,hp,
      sub_eq_add_neg,add_assoc] using path_relation X F add hom t
  obtain ⟨l,hl⟩ := CokernelCofork.IsColimit.desc' ((K).homologyIsCokernel 2 1 (by simp))
    ((K).iCycles 1 ≫ P) (by rw [← Category.assoc,(K).toCycles_i,zero])
  change (K).homologyπ 1 ≫ l = _ at hl
  exact ⟨P,hp,l,hl,fun m hm => (cancel_epi ((K).homologyπ 1)).mp (hm.trans hl.symm)⟩

end SteklovLean.Realization.Finite.CartesianCap


