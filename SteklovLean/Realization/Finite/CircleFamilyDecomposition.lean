module

public import SteklovLean.Realization.Finite.FiniteCircleDiskExtension

@[expose] public section

/-! A homeomorphism of finite circle families permutes their connected
components. This decomposition yields disk extensions without extra data. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
namespace SteklovLean.Realization.Finite
variable {b b' : ℕ}

def circleFamilyLabel (H : (Fin b × Circle) ≃ₜ (Fin b' × Circle)) (i : Fin b) : Fin b' :=
  (H (i, 1)).1

theorem circleFamilyLabel_apply (H : (Fin b × Circle) ≃ₜ (Fin b' × Circle))
    (i : Fin b) (θ : Circle) : (H (i, θ)).1 = circleFamilyLabel H i := by
  have hc : Continuous (fun θ : Circle => (H (i, θ)).1) :=
    continuous_fst.comp (H.continuous.comp (continuous_const.prodMk continuous_id))
  exact (isPreconnected_range hc).subsingleton ⟨θ, rfl⟩ ⟨1, rfl⟩

theorem circleFamilyLabel_inverse (H : (Fin b × Circle) ≃ₜ (Fin b' × Circle)) (i : Fin b) :
    circleFamilyLabel H.symm (circleFamilyLabel H i) = i := by
  have h := circleFamilyLabel_apply H.symm (H (i, 1)).1 (H (i, 1)).2
  simpa only [circleFamilyLabel, Prod.eta, H.symm_apply_apply] using h.symm

/-- The permutation of component labels is derived from connectedness. -/
def circleFamilyIndexEquiv (H : (Fin b × Circle) ≃ₜ (Fin b' × Circle)) : Fin b ≃ Fin b' where
  toFun := circleFamilyLabel H
  invFun := circleFamilyLabel H.symm
  left_inv := circleFamilyLabel_inverse H
  right_inv := circleFamilyLabel_inverse H.symm

/-- Restriction to each circle is a homeomorphism with an explicit inverse
obtained by restricting H.symm to the derived target component. -/
def circleFamilyComponent (H : (Fin b × Circle) ≃ₜ (Fin b' × Circle)) (i : Fin b) :
    Circle ≃ₜ Circle where
  toFun θ := (H (i, θ)).2
  invFun φ := (H.symm (circleFamilyLabel H i, φ)).2
  left_inv θ := by
    rw [← circleFamilyLabel_apply H i θ]
    exact congrArg Prod.snd (H.symm_apply_apply (i, θ))
  right_inv φ := by
    have hi : (H.symm (circleFamilyLabel H i, φ)).1 = i :=
      (circleFamilyLabel_apply H.symm _ φ).trans (circleFamilyLabel_inverse H i)
    change (H (i, (H.symm (circleFamilyLabel H i, φ)).2)).2 = φ
    have hp : (i, (H.symm (circleFamilyLabel H i, φ)).2) =
        H.symm (circleFamilyLabel H i, φ) := Prod.ext hi.symm rfl
    rw [hp]
    exact congrArg Prod.snd (H.apply_symm_apply (circleFamilyLabel H i, φ))
  continuous_toFun := continuous_snd.comp (H.continuous.comp (continuous_const.prodMk continuous_id))
  continuous_invFun := continuous_snd.comp (H.symm.continuous.comp (continuous_const.prodMk continuous_id))

theorem circleFamily_decomposition (H : (Fin b × Circle) ≃ₜ (Fin b' × Circle))
    (p : Fin b × Circle) :
    finiteCircleParameterEquiv (circleFamilyIndexEquiv H) (circleFamilyComponent H) p = H p :=
  Prod.ext (circleFamilyLabel_apply H p.1 p.2).symm rfl

/-- EVERY homeomorphism of finite circle families extends to the corresponding
literal disk families. Neither a component permutation nor an extension
is a premise. -/
def circleFamilyDiskExtension (H : (Fin b × Circle) ≃ₜ (Fin b' × Circle)) :
    (Fin b × BoundaryCapDisk) ≃ₜ (Fin b' × BoundaryCapDisk) :=
  finiteCircleDiskExtension (circleFamilyIndexEquiv H) (circleFamilyComponent H)

@[simp] theorem circleFamilyDiskExtension_boundary
    (H : (Fin b × Circle) ≃ₜ (Fin b' × Circle)) (p : Fin b × Circle) :
    circleFamilyDiskExtension H (finiteCapBoundary b p) = finiteCapBoundary b' (H p) := by
  change finiteCircleDiskExtension _ _ (finiteCapBoundary b p) = _
  rw [finiteCircleDiskExtension_boundary, circleFamily_decomposition]

variable {N : Type*} [TopologicalSpace N] [T2Space N] {D : Set N}
  (A : BoundaryCircleParametrization N b D)
  (A' : BoundaryCircleParametrization N b' D)


end SteklovLean.Realization.Finite


