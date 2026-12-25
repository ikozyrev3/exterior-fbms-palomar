module

public import SteklovLean.Realization.Finite.InjectiveBoundaryAttachment

@[expose] public section

/-! Transport the actual attachment under compatible homeomorphisms of all
three carriers. No classification or target topology is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
namespace SteklovLean.Realization.Finite.BoundaryAttachment
variable {B X Y B' X' Y' : Type*}
  (f : B → X) (g : B → Y) (hf : Function.Injective f) (hg : Function.Injective g)
  (f' : B' → X') (g' : B' → Y') (hf' : Function.Injective f') (hg' : Function.Injective g')

/-- Exact equivalence of attachments under compatible equivalences of the
boundary and both pieces, retaining the maps on each original piece. -/
def transportEquiv (eB : B ≃ B') (eX : X ≃ X') (eY : Y ≃ Y')
    (hX : ∀ b, eX (f b) = f' (eB b)) (hY : ∀ b, eY (g b) = g' (eB b)) :
    Space f g hf hg ≃ Space f' g' hf' hg' := by
  let u := lift f g hf hg
    (fun x => original f' g' hf' hg' (eX x))
    (fun y => attached f' g' hf' hg' (eY y))
    (fun b => by rw [hX b, hY b]; exact glue f' g' hf' hg' (eB b))
  have hXi (b : B') : eX.symm (f' b) = f (eB.symm b) := by
    apply eX.injective
    simpa using (hX (eB.symm b)).symm
  have hYi (b : B') : eY.symm (g' b) = g (eB.symm b) := by
    apply eY.injective
    simpa using (hY (eB.symm b)).symm
  let v := lift f' g' hf' hg'
    (fun x => original f g hf hg (eX.symm x))
    (fun y => attached f g hf hg (eY.symm y))
    (fun b => by rw [hXi b, hYi b]; exact glue f g hf hg (eB.symm b))
  exact {
    toFun := u
    invFun := v
    left_inv := by
      intro p
      induction p using Quotient.inductionOn with
      | h p => cases p with
        | inl x => change original f g hf hg (eX.symm (eX x)) = original f g hf hg x; rw [eX.symm_apply_apply]
        | inr y => change attached f g hf hg (eY.symm (eY y)) = attached f g hf hg y; rw [eY.symm_apply_apply]
    right_inv := by
      intro p
      induction p using Quotient.inductionOn with
      | h p => cases p with
        | inl x => change original f' g' hf' hg' (eX (eX.symm x)) = original f' g' hf' hg' x; rw [eX.apply_symm_apply]
        | inr y => change attached f' g' hf' hg' (eY (eY.symm y)) = attached f' g' hf' hg' y; rw [eY.apply_symm_apply] }

@[simp] theorem transportEquiv_original (eB : B ≃ B') (eX : X ≃ X') (eY : Y ≃ Y')
    (hX : ∀ b, eX (f b) = f' (eB b)) (hY : ∀ b, eY (g b) = g' (eB b)) (x : X) :
    transportEquiv f g hf hg f' g' hf' hg' eB eX eY hX hY (original f g hf hg x) =
      original f' g' hf' hg' (eX x) := rfl

@[simp] theorem transportEquiv_attached (eB : B ≃ B') (eX : X ≃ X') (eY : Y ≃ Y')
    (hX : ∀ b, eX (f b) = f' (eB b)) (hY : ∀ b, eY (g b) = g' (eB b)) (y : Y) :
    transportEquiv f g hf hg f' g' hf' hg' eB eX eY hX hY (attached f g hf hg y) =
      attached f' g' hf' hg' (eY y) := rfl

/-- Compatible homeomorphisms induce a homeomorphism of the quotient
attachments with their existing quotient topologies. -/
def transportHomeomorph [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace X'] [TopologicalSpace Y']
    (eB : B ≃ B') (eX : X ≃ₜ X') (eY : Y ≃ₜ Y')
    (hX : ∀ b, eX (f b) = f' (eB b)) (hY : ∀ b, eY (g b) = g' (eB b)) :
    Space f g hf hg ≃ₜ Space f' g' hf' hg' where
  toEquiv := transportEquiv f g hf hg f' g' hf' hg' eB eX.toEquiv eY.toEquiv hX hY
  continuous_toFun := by
    apply isQuotientMap_quotient_mk'.continuous_iff.mpr
    exact ((original_continuous f' g' hf' hg').comp eX.continuous).sumElim
      ((attached_continuous f' g' hf' hg').comp eY.continuous)
  continuous_invFun := by
    apply isQuotientMap_quotient_mk'.continuous_iff.mpr
    exact ((original_continuous f g hf hg).comp eX.symm.continuous).sumElim
      ((attached_continuous f g hf hg).comp eY.symm.continuous)

/-- On the original carrier the induced homeomorphism is exactly eX. -/
@[simp] theorem transportHomeomorph_original [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace X'] [TopologicalSpace Y']
    (eB : B ≃ B') (eX : X ≃ₜ X') (eY : Y ≃ₜ Y')
    (hX : ∀ b, eX (f b) = f' (eB b)) (hY : ∀ b, eY (g b) = g' (eB b)) (x : X) :
    transportHomeomorph f g hf hg f' g' hf' hg' eB eX eY hX hY (original f g hf hg x) =
      original f' g' hf' hg' (eX x) := rfl

/-- On the attached carrier the induced homeomorphism is exactly eY. -/
@[simp] theorem transportHomeomorph_attached [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace X'] [TopologicalSpace Y']
    (eB : B ≃ B') (eX : X ≃ₜ X') (eY : Y ≃ₜ Y')
    (hX : ∀ b, eX (f b) = f' (eB b)) (hY : ∀ b, eY (g b) = g' (eB b)) (y : Y) :
    transportHomeomorph f g hf hg f' g' hf' hg' eB eX eY hX hY (attached f g hf hg y) =
      attached f' g' hf' hg' (eY y) := rfl

end SteklovLean.Realization.Finite.BoundaryAttachment


