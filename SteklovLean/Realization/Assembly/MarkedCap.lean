module

public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.Analysis.InnerProductSpace.TwoDim
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.Subpath
public import SteklovLean.Realization.Analytic.Statement.Challenge
public import SteklovLean.Realization.Finite.ArticleTypeRank

@[expose] public section

/-! # The disk capping of the model statement

The capping of the compactification theory and the capping of the model statement are homeomorphic, so the genus is the same. -/

noncomputable section
set_option autoImplicit false
open Set Topology Function CategoryTheory
namespace SteklovLean.Realization.Assembly
open SteklovLean.Realization.Finite
open RealizationChallenge (UnitCircle ClosedUnitDisk circleToDisk)

/-- The two models of the plane. -/
def planeIso : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr

def circleIso : UnitCircle ≃ₜ Circle where
  toFun z := ⟨planeIso.symm z.1,mem_sphere_zero_iff_norm.mpr (by rw [planeIso.symm.norm_map]; exact mem_sphere_zero_iff_norm.mp z.2)⟩
  invFun z := ⟨planeIso (z : ℂ),mem_sphere_zero_iff_norm.mpr (by rw [planeIso.norm_map]; exact Circle.norm_coe z)⟩
  left_inv z := Subtype.ext (planeIso.apply_symm_apply _)
  right_inv z := Subtype.ext (planeIso.symm_apply_apply _)
  continuous_toFun := (planeIso.symm.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (planeIso.continuous.comp continuous_subtype_val).subtype_mk _

def diskIso : ClosedUnitDisk ≃ₜ BoundaryCapDisk where
  toFun z := ⟨planeIso.symm z.1,mem_closedBall_zero_iff.mpr (by rw [planeIso.symm.norm_map]; exact mem_closedBall_zero_iff.mp z.2)⟩
  invFun z := ⟨planeIso z.1,mem_closedBall_zero_iff.mpr (by rw [planeIso.norm_map]; exact mem_closedBall_zero_iff.mp z.2)⟩
  left_inv z := Subtype.ext (planeIso.apply_symm_apply _)
  right_inv z := Subtype.ext (planeIso.symm_apply_apply _)
  continuous_toFun := (planeIso.symm.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (planeIso.continuous.comp continuous_subtype_val).subtype_mk _

theorem diskIso_circle (w : UnitCircle) : diskIso (circleToDisk w) = capDiskBoundary (circleIso w) := rfl

variable {N : Type} [TopologicalSpace N] [CompactSpace N] [ConnectedSpace N] [T2Space N] {ℓ b : ℕ} {D : Set N}

/-- The marked compactification of the model statement, from the circles and the punctures. -/
def markedData (B : BoundaryCircleParametrization N b D) (q : Fin ℓ → N) (hq : Injective q) (off : ∀ i, q i ∉ D) :
    RealizationChallenge.MarkedCompactificationData N ℓ b where
  boundary := D
  boundaryParam i z := B.map (i,circleIso z)
  boundaryParam_continuous i := B.continuous.comp (continuous_const.prodMk circleIso.continuous)
  boundaryParam_injective i z w h := circleIso.injective (Prod.ext_iff.mp (B.injective h)).2
  boundaryParam_disjoint i j ne := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨z,rfl⟩ ⟨w,h⟩
    exact ne (Prod.ext_iff.mp (B.injective h)).1.symm
  boundary_eq := by
    refine B.range_eq.symm.trans ?_
    ext x
    simp only [mem_range,mem_iUnion]
    constructor
    · rintro ⟨⟨i,z⟩,rfl⟩
      exact ⟨i,circleIso.symm z,by rw [circleIso.apply_symm_apply]⟩
    · rintro ⟨i,z,rfl⟩
      exact ⟨_,rfl⟩
  puncture := q
  puncture_injective := hq
  puncture_not_boundary := off

/-- The two cappings are homeomorphic. -/
def capHomeomorph (B : BoundaryCircleParametrization N b D) (q : Fin ℓ → N) (hq : Injective q) (off : ∀ i, q i ∉ D) :
    RealizationChallenge.MarkedCompactificationData.CappedSpace (markedData B q hq off) ≃ₜ FiniteBoundaryCap B := by
  let e : N ⊕ (Fin b × ClosedUnitDisk) ≃ₜ N ⊕ (Fin b × BoundaryCapDisk) :=
    (Homeomorph.refl N).sumCongr ((Homeomorph.refl (Fin b)).prodCongr diskIso)
  have step (x : N) (i : Fin b) (z : ClosedUnitDisk) : (∃ w : UnitCircle, x = B.map (i,circleIso w) ∧ z = circleToDisk w) ↔
      ∃ c : Fin b × Circle, B.map c = x ∧ finiteCapBoundary b c = (i,diskIso z) := by
    constructor
    · rintro ⟨w,rfl,rfl⟩
      exact ⟨(i,circleIso w),rfl,rfl⟩
    · rintro ⟨⟨j,c⟩,rfl,h⟩
      obtain ⟨rfl,h⟩ := Prod.ext_iff.mp h
      refine ⟨circleIso.symm c,by rw [circleIso.apply_symm_apply]; rfl,diskIso.injective ?_⟩
      rw [diskIso_circle,circleIso.apply_symm_apply]
      exact h.symm
  refine Homeomorph.mk (Quotient.congr e.toEquiv ?_) ?_ ?_
  · rintro (x | ⟨i,z⟩) (y | ⟨j,w⟩)
    · change (Sum.inl x = Sum.inl y ∨ False ∨ False) ↔ x = y
      simp
    · change (Sum.inl x = Sum.inr (j,w) ∨ _ ∨ False) ↔ _
      exact ⟨fun h => (step x j w).mp ((h.resolve_left (by simp)).resolve_right id),fun h => .inr (.inl ((step x j w).mpr h))⟩
    · change (Sum.inr (i,z) = Sum.inl y ∨ False ∨ _) ↔ _
      exact ⟨fun h => (step y i z).mp ((h.resolve_left (by simp)).resolve_left id),fun h => .inr (.inr ((step y i z).mpr h))⟩
    · change (Sum.inr (i,z) = Sum.inr (j,w) ∨ False ∨ False) ↔ (i,diskIso z) = (j,diskIso w)
      simp
  · exact continuous_quot_lift _ (continuous_quot_mk.comp e.continuous)
  · exact continuous_quot_lift _ (continuous_quot_mk.comp e.symm.continuous)

/-- **The genus.** -/
theorem marked_genus (B : BoundaryCircleParametrization N b D) (q : Fin ℓ → N) (hq : Injective q) (off : ∀ i, q i ∉ D) {γ : ℕ}
    (h : CappedGenus B γ) : (markedData B q hq off).HasCappedHomologicalGenus γ := by
  refine (RealizationChallenge.homologicalGenus_homeomorph (capHomeomorph B q hq off) γ).mpr ?_
  let i : ModuleCat.of ℚ ℚ ≅ ModuleCat.of ℚ (ULift.{0} ℚ) := (ULift.moduleEquiv (R := ℚ) (M := ℚ)).symm.toModuleIso
  let k := (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) 1).mapIso i).app
    (TopCat.of (FiniteBoundaryCap B))).toLinearEquiv
  have r : Module.rank ℚ (RealizationChallenge.FirstHomology (FiniteBoundaryCap B)) = Module.rank ℚ (Fin (2*γ) → ℚ) := by
    rw [rank_fin_fun]
    exact k.rank_eq.trans h
  exact nonempty_linearEquiv_of_rank_eq r


end SteklovLean.Realization.Assembly
