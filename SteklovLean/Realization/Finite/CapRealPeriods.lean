module

public import SteklovLean.Realization.Finite.CapExact

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set CategoryTheory CategoryTheory.Limits Convexity
open scoped Simplicial unitInterval
namespace SteklovLean.Realization.Finite.CartesianCap
universe u

variable (X : TopCat.{u})
local notation "K" => chains X
local notation "S" => TopCat.toSSet.obj X
abbrev firstModule : ModuleCat.{u} ℚ := (K).homology 1
local notation "H" => firstModule X

theorem real_dual_rank [Module.Finite ℚ (H)] :
    Module.Finite ℝ ((H) →ₗ[ℚ] ℝ) ∧
    (Module.finrank ℝ ((H) →ₗ[ℚ] ℝ) : Cardinal.{u}) = firstRationalRank X := by
  let e : (Fin (Module.finrank ℚ (H)) → ℝ) ≃ₗ[ℝ] ((H) →ₗ[ℚ] ℝ) :=
    (Module.finBasis ℚ (H)).constr ℝ
  refine ⟨Module.Finite.of_surjective e.toLinearMap e.surjective,?_⟩
  rw [← e.finrank_eq,Module.finrank_pi,Fintype.card_fin,Module.finrank_eq_rank]
  rfl

abbrev liftedReal : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℝ)

def realEdge : ℝ →+ (rationals.{u} ⟶ liftedReal.{u}) where
  toFun x := ModuleCat.ofHom
    ((ULift.moduleEquiv (R := ℚ) (M := ℝ)).symm.toLinearMap.comp
      ((LinearMap.id (R := ℚ) (M := ℚ)).smulRight x |>.comp ULift.moduleEquiv.toLinearMap))
  map_zero' := by ext z; simp
  map_add' := by intros; ext z; simp [smul_add]


theorem realEdge_eval (f : rationals.{u} ⟶ liftedReal.{u}) :
    realEdge (f (ULift.up (1 : ℚ))).down = f := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  have h : z = z.down • (ULift.up (1:ℚ) : ULift.{u} ℚ) := by
    apply ULift.ext
    change z.down = z.down * 1
    rw [mul_one]
  rw [h,map_smul,map_smul]
  congr 1
  apply ULift.ext
  change (1:ℚ) • (f (ULift.up (1 : ℚ))).down = (f (ULift.up (1 : ℚ))).down
  rw [one_smul]

def realClass (l : (H) →ₗ[ℚ] ℝ) : (H) ⟶ liftedReal.{u} :=
  ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap.comp l)

/-- Real periods are read on the unit rational coefficient of each singular edge. -/
def Represents (F : ∀ {x y : X}, Path x y → ℝ) (l : (H) →ₗ[ℚ] ℝ) : Prop :=
  ∃ P : (K).X 1 ⟶ liftedReal.{u},
    (∀ a : S _⦋1⦌, (S).ιChainComplex a ≫ P = pathValue X (fun p => realEdge (F p)) a) ∧
    (K).homologyπ 1 ≫ realClass X l = (K).iCycles 1 ≫ P

theorem real_periods (l : (H) →ₗ[ℚ] ℝ) :
    ∃ F : ∀ {x y : X}, Path x y → ℝ,
      (∀ {x y z : X} (p : Path x y) (q : Path y z), F (p.trans q) = F p + F q) ∧
      (∀ {x y : X} (p q : Path x y), p.Homotopic q → F p = F q) ∧ Represents X F l := by
  obtain ⟨G,add,hom,P,hp,hl⟩ := realize_periods X (realClass X l)
  refine ⟨fun p => (G p (ULift.up (1:ℚ))).down,?_,?_,P,?_,hl⟩
  · intro x y z p q
    dsimp only
    rw [add]
    rfl
  · intro x y p q h
    dsimp only
    rw [hom p q h]
  · intro a
    rw [hp]
    exact (realEdge_eval _).symm

theorem real_exact [PathConnectedSpace X] (F : ∀ {x y : X}, Path x y → ℝ)
    (add : ∀ {x y z : X} (p : Path x y) (q : Path y z), F (p.trans q) = F p + F q)
    (l : (H) →ₗ[ℚ] ℝ) (rep : Represents X F l) :
    l = 0 ↔ ∃ f : X → ℝ, ∀ {x y : X} (p : Path x y), F p = f y - f x := by
  obtain ⟨P,hp,hl⟩ := rep
  have e := exact_periods X (fun p => realEdge (F p))
    (by intro x y z p q; simp only [add,map_add]) P hp (realClass X l) hl
  constructor
  · intro h
    subst l
    obtain ⟨f,hf⟩ := e.mp (by rfl)
    refine ⟨fun x => (f x (ULift.up (1 : ℚ))).down,?_⟩
    intro x y p
    have g := congrArg (fun v : rationals.{u} ⟶ liftedReal.{u} =>
      (v (ULift.up (1:ℚ))).down) (hf p)
    change (1:ℚ) • F p = _ at g
    rw [one_smul] at g
    exact g
  · rintro ⟨f,hf⟩
    have h := e.mpr ⟨fun x => realEdge (f x),by intro x y p; simp only [hf,map_sub]⟩
    apply LinearMap.ext
    intro x
    exact congrArg ULift.down (ConcreteCategory.congr_hom h x)

theorem real_descent (F : ∀ {x y : X}, Path x y → ℝ)
    (add : ∀ {x y z : X} (p : Path x y) (q : Path y z), F (p.trans q) = F p + F q)
    (hom : ∀ {x y : X} (p q : Path x y), p.Homotopic q → F p = F q) :
    ∃! l : (H) →ₗ[ℚ] ℝ, Represents X F l := by
  obtain ⟨P,hp,l,hl,hu⟩ := period_descent (A := liftedReal.{u}) X
    (fun p => realEdge (F p)) (by intro x y z p q; simp only [add,map_add])
    (by intro x y p q h; simp only [hom p q h])
  refine ⟨ULift.moduleEquiv.toLinearMap.comp l.hom,⟨P,hp,hl⟩,?_⟩
  rintro m ⟨Q,hq,hm⟩
  have eq : Q = P := by
    apply SSet.chainComplex_hom_ext
    intro a
    rw [hp,hq]
  subst Q
  have h := hu _ hm
  apply LinearMap.ext
  intro x
  exact congrArg ULift.down (ConcreteCategory.congr_hom h x)

end SteklovLean.Realization.Finite.CartesianCap


