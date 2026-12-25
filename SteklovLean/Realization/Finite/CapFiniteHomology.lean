module

public import SteklovLean.Realization.Finite.ArticleTypeRank
public import SteklovLean.Realization.Finite.CapSingularEdges

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.PhysicalBoundaryCapPushout
end SteklovLean.PhysicalBoundaryCapPushout

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set CategoryTheory CategoryTheory.Limits Convexity
open scoped Simplicial
namespace SteklovLean.Realization.Finite.CartesianCap
universe u

abbrev rationals : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)

theorem extend_cycles (K : ChainComplex (ModuleCat.{u} ℚ) ℕ) :
    ∃ P : K.X 1 ⟶ K.homology 1,
      K.iCycles 1 ≫ P = K.homologyπ 1 ∧ K.d 2 1 ≫ P = 0 := by
  obtain ⟨r,hr⟩ := (K.iCycles 1).hom.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr ((ModuleCat.mono_iff_injective _).mp inferInstance))
  have h : K.iCycles 1 ≫ ModuleCat.ofHom r = 𝟙 _ := by
    ext x
    exact LinearMap.congr_fun hr x
  refine ⟨ModuleCat.ofHom r ≫ K.homologyπ 1,by rw [← Category.assoc,h,Category.id_comp],?_⟩
  rw [← K.toCycles_i 2 1,Category.assoc,← Category.assoc (K.iCycles 1),h,
    Category.id_comp,K.toCycles_comp_homologyπ]

variable (X : TopCat.{u})
local notation "S" => (TopCat.toSSet.obj X)
abbrev chains := SSet.chainComplex (TopCat.toSSet.obj X) rationals.{u}
local notation "K" => chains X

theorem edge_relation (P : (K).X 1 ⟶ (K).homology 1) (zero : (K).d 2 1 ≫ P = 0)
    (t : S _⦋2⦌) :
    (S).ιChainComplex ((S).δ 0 t) ≫ P - (S).ιChainComplex ((S).δ 1 t) ≫ P +
      (S).ιChainComplex ((S).δ 2 t) ≫ P = 0 := by
  have h := congrArg (fun f => f ≫ P) ((S).ιChainComplex_d rationals (n := 1) t)
  dsimp only at h
  rw [Category.assoc,zero,comp_zero] at h
  simp [Fin.sum_univ_succ,Preadditive.add_comp,Preadditive.neg_comp] at h
  simpa [sub_eq_add_neg,add_assoc] using h.symm

def vertex (v : S _⦋0⦌) : X := X.toSSetObjEquiv _ v (.single 0)

theorem endpoint_boundary (f : X → (rationals ⟶ (K).homology 1)) :
    ∃ d : (K).X 0 ⟶ (K).homology 1, ∀ a : S _⦋1⦌,
      (S).ιChainComplex a ≫ (K).d 1 0 ≫ d =
        f (X.toSSetObjEquiv _ a (StdSimplex.homeomorphI.symm 1)) -
        f (X.toSSetObjEquiv _ a (StdSimplex.homeomorphI.symm 0)) := by
  let d : (K).X 0 ⟶ (K).homology 1 := Sigma.desc (fun v : S _⦋0⦌ => f (vertex X v))
  have hv (v : S _⦋0⦌) : (S).ιChainComplex v ≫ d = f (vertex X v) :=
    Sigma.ι_comp_desc _ _
  refine ⟨d,?_⟩
  intro a
  rw [← Category.assoc,(S).ιChainComplex_d rationals (n := 0)]
  simp [Fin.sum_univ_succ,Preadditive.add_comp,Preadditive.neg_comp,hv,sub_eq_add_neg]
  simp [vertex]

theorem finite_homology [ChartedSpace (ℝ × ℝ) X] [SecondCountableTopology X]
    [CompactSpace X] [T2Space X] [PathConnectedSpace X] :
    Module.Finite ℚ ((K).homology 1) := by
  classical
  obtain ⟨P,hP,hzero⟩ := extend_cycles (chains X)
  let F : S _⦋1⦌ → (rationals ⟶ (K).homology 1) := fun a => (S).ιChainComplex a ≫ P
  obtain ⟨s,fin,f,defect⟩ := finite_edge_defect (X := X) F (edge_relation X P hzero)
  obtain ⟨d,hd⟩ := endpoint_boundary X f
  let A := (K).homology 1
  let B := P - (K).d 1 0 ≫ d
  have hb (a : S _⦋1⦌) : (S).ιChainComplex a ≫ B ∈ AddSubgroup.closure s := by
    unfold B
    rw [Preadditive.comp_sub,hd]
    exact defect a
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
    let l := (S).ιChainComplex a ≫ B
    have h : l (ULift.up (1:ℚ)) ∈ W := mem (hb a)
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change W.mkQ (l z) = 0
    have he : z = z.down • (ULift.up (1:ℚ) : ULift.{u} ℚ) := by
      apply ULift.ext
      change z.down = z.down * 1
      rw [mul_one]
    rw [he,map_smul,map_smul,show W.mkQ (l (ULift.up (1:ℚ))) = 0 from
      (Submodule.Quotient.mk_eq_zero W).mpr h,smul_zero]
  have hb' : (K).iCycles 1 ≫ B = (K).homologyπ 1 := by
    unfold B
    rw [Preadditive.comp_sub,hP,← Category.assoc,
      HomologicalComplex.iCycles_d,zero_comp,sub_zero]
  have hπ : π = 0 := by
    rw [← cancel_epi ((K).homologyπ 1),← hb',Category.assoc,killed,comp_zero,comp_zero]
  have top : W = ⊤ := by
    apply top_unique
    intro x _
    exact (Submodule.Quotient.mk_eq_zero W).mp (ConcreteCategory.congr_hom hπ x)
  exact Module.Finite.of_fg_top (show (⊤ : Submodule ℚ A).FG by
    rw [← top]
    exact Submodule.fg_span (fin.image ev))


open scoped Cardinal Manifold ContDiff
open Manifold Bundle PhysicalBoundaryCapPushout

theorem surface_rank_lt_aleph0 (Y : Type u) [TopologicalSpace Y]
    [ChartedSpace (ℝ × ℝ) Y] [SecondCountableTopology Y] [CompactSpace Y]
    [T2Space Y] [ConnectedSpace Y] : firstRationalRank Y < ℵ₀ := by
  let : LocallyPathConnectedSpace Y := ChartedSpace.locallyPathConnectedSpace (ℝ × ℝ) Y
  let : PathConnectedSpace Y := PathConnectedSpace.of_locallyPathConnectedSpace
  change Module.rank ℚ ((chains (TopCat.of Y)).homology 1) < ℵ₀
  exact Module.rank_lt_aleph0_iff.mpr (finite_homology (TopCat.of Y))

variable {N : Type u} [TopologicalSpace N] {b : ℕ}


end SteklovLean.Realization.Finite.CartesianCap

namespace SteklovLean.Realization.Finite
open Manifold Bundle
open scoped Manifold ContDiff
universe w uM uJ
variable {M : Type uM} {N N' : Type w}
  [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace N']
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [ChartedSpace (EuclideanHalfSpace 2) N]
  [ChartedSpace (EuclideanHalfSpace 2) N']
  [IsManifold (𝓡∂ 2) ∞ M] [IsManifold (𝓡∂ 2) ∞ N]
  [IsManifold (𝓡∂ 2) ∞ N']
  {ℓ k : ℕ} {J : Type uJ} {J' : Type*}
  {g : ContMDiffRiemannianMetric (𝓡∂ 2) 1 (EuclideanSpace ℝ (Fin 2))
    (fun p : M => TangentSpace (𝓡∂ 2) p)}
  {g' : ContMDiffRiemannianMetric (𝓡∂ 2) 1 (EuclideanSpace ℝ (Fin 2))
    (fun p : M => TangentSpace (𝓡∂ 2) p)}
  (A : FiniteConformalCompactification M N J ℓ g)


end SteklovLean.Realization.Finite


