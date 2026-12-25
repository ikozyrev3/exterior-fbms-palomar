module

public import SteklovLean.Realization.Finite.AttachedInterior
public import SteklovLean.Realization.Finite.FiniteBoundaryCapping

@[expose] public section

/-! Literal open unit disks as open regions of the actual finite cap. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
namespace SteklovLean.Realization.Finite

theorem finiteCapBoundary_mem_range_iff (b : ℕ) (p : Fin b × BoundaryCapDisk) :
    p ∈ range (finiteCapBoundary b) ↔ ‖(p.2 : ℂ)‖ = 1 := by
  constructor
  · rintro ⟨⟨i, θ⟩, rfl⟩
    exact Circle.norm_coe θ
  · intro h
    let θ : Circle := ⟨(p.2 : ℂ), by
      change (p.2 : ℂ) ∈ Metric.sphere (0 : ℂ) 1
      simpa only [Metric.mem_sphere, dist_zero_right] using h⟩
    exact ⟨(p.1, θ), Prod.ext rfl (Subtype.ext rfl)⟩

theorem finiteCapBoundary_not_mem_range_iff (b : ℕ) (p : Fin b × BoundaryCapDisk) :
    p ∉ range (finiteCapBoundary b) ↔ ‖(p.2 : ℂ)‖ < 1 := by
  rw [finiteCapBoundary_mem_range_iff]
  have hp : ‖(p.2 : ℂ)‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using p.2.2
  constructor
  · intro h
    by_contra hn
    exact h (le_antisymm hp (le_of_not_gt hn))
  · intro h he
    exact h.ne he

/-- The complement of all boundary circles in the literal disk family is
exactly a finite family of ordinary open unit disks, with its usual topology. -/
def finiteCapOpenDiskCoordinates (b : ℕ) :
    (Fin b × ↥(Metric.ball (0 : ℂ) 1)) ≃ₜ ↥((range (finiteCapBoundary b))ᶜ) where
  toFun p := ⟨(p.1, ⟨(p.2 : ℂ), by
    exact Metric.ball_subset_closedBall p.2.2⟩),
    (finiteCapBoundary_not_mem_range_iff b _).mpr (by
      simpa only [Metric.mem_ball, dist_zero_right] using p.2.2)⟩
  invFun p := (p.1.1, ⟨(p.1.2 : ℂ), by
    simpa only [Metric.mem_ball, dist_zero_right] using
      (finiteCapBoundary_not_mem_range_iff b p.1).mp p.2⟩)
  left_inv p := rfl
  right_inv p := by apply Subtype.ext; rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable {N : Type*} [TopologicalSpace N] {b : ℕ} {D : Set N}
  (A : BoundaryCircleParametrization N b D)

/-- Literal open disks map into the actual quotient, without a separation
or compactness assumption on N. -/
def finiteCapOpenDisks (p : Fin b × ↥(Metric.ball (0 : ℂ) 1)) : FiniteBoundaryCap A :=
  finiteCapDisk A p.1 ⟨(p.2 : ℂ), Metric.ball_subset_closedBall p.2.2⟩

theorem finiteCapOpenDisks_isOpenEmbedding : IsOpenEmbedding (finiteCapOpenDisks A) := by
  have hclosed : IsClosed (range (finiteCapBoundary b)) :=
    (isCompact_range (finiteCapBoundary_continuous b)).isClosed
  exact (BoundaryAttachment.attachedInterior_isOpenEmbedding A.map (finiteCapBoundary b)
    A.injective (finiteCapBoundary_injective b) hclosed).comp
      (finiteCapOpenDiskCoordinates b).isOpenEmbedding

/-- An explicit homeomorphism from the usual open disk family onto exactly
the complement of the entire original surface in the finite cap. -/
def finiteCapOpenDisksHomeomorph : (Fin b × ↥(Metric.ball (0 : ℂ) 1)) ≃ₜ
    ↥((range (finiteCapOriginal A))ᶜ) :=
  (finiteCapOpenDiskCoordinates b).trans
    (BoundaryAttachment.attachedInteriorHomeomorph A.map (finiteCapBoundary b)
      A.injective (finiteCapBoundary_injective b)
      (isCompact_range (finiteCapBoundary_continuous b)).isClosed)

@[simp] theorem finiteCapOpenDisksHomeomorph_val (p : Fin b × ↥(Metric.ball (0 : ℂ) 1)) :
    (finiteCapOpenDisksHomeomorph A p : FiniteBoundaryCap A) = finiteCapOpenDisks A p := rfl

/-- All added disk interiors, and only those, lie outside the original piece. -/
theorem finiteCapOpenDisks_range : range (finiteCapOpenDisks A) =
    (range (finiteCapOriginal A))ᶜ := by
  ext q
  constructor
  · rintro ⟨p, rfl⟩
    exact (finiteCapOpenDisksHomeomorph A p).2
  · intro hq
    obtain ⟨p, hp⟩ := (finiteCapOpenDisksHomeomorph A).surjective ⟨q, hq⟩
    exact ⟨p, congrArg Subtype.val hp⟩

/-- Each individual disk interior is an open region, not merely an
embedding of the union of all disks. -/
theorem finiteCapOpenDisk_isOpenEmbedding (i : Fin b) :
    IsOpenEmbedding (fun z : ↥(Metric.ball (0 : ℂ) 1) => finiteCapOpenDisks A (i, z)) := by
  have hj : IsOpenEmbedding (fun z : ↥(Metric.ball (0 : ℂ) 1) => (i, z)) := by
    apply IsOpenEmbedding.of_continuous_injective_isOpenMap
    · exact continuous_const.prodMk continuous_id
    · intro x y h; exact congrArg Prod.snd h
    · intro U hU
      have he : (fun z : ↥(Metric.ball (0 : ℂ) 1) => (i, z)) '' U = {i} ×ˢ U := by
        ext p
        constructor
        · rintro ⟨z, hz, rfl⟩; exact ⟨rfl, hz⟩
        · rintro ⟨hp, hz⟩
          exact ⟨p.2, hz, Prod.ext hp.symm rfl⟩
      rw [he]
      exact (isOpen_discrete ({i} : Set (Fin b))).prod hU
  exact (finiteCapOpenDisks_isOpenEmbedding A).comp hj

end SteklovLean.Realization.Finite


