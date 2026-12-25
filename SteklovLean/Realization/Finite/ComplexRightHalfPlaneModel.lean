module

public import SteklovLean.Realization.Finite.AnnulusBorderedAtlas

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.FinitePunctureValueGluing
end SteklovLean.FinitePunctureValueGluing

@[expose] public section

/-! A native real manifold-with-boundary model for the complex half-plane
used by the actual bordered atlas. No topology or surface atlas is replaced. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Filter Topology Manifold
open scoped ContDiff Manifold
namespace SteklovLean.Realization.Finite
local notation "Model2" => EuclideanSpace ℝ (Fin 2)

/-- Normal coordinate first, tangential coordinate second. -/
def rightHalfPlaneAmbient : Model2 ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

theorem rightHalfPlaneAmbient_apply (v : Model2) :
    rightHalfPlaneAmbient v = (v 0 : ℂ) + (v 1 : ℂ) * Complex.I := by
  exact Complex.orthonormalBasisOneI_repr_symm_apply v

theorem rightHalfPlaneAmbient_re (v : Model2) : (rightHalfPlaneAmbient v).re = v 0 := by
  simp [rightHalfPlaneAmbient_apply]


/-- Literal homeomorphism of the two half-space models. -/
def halfSpaceRightHalfPlaneHomeomorph : EuclideanHalfSpace 2 ≃ₜ ComplexRightHalfPlane where
  toFun v := ⟨rightHalfPlaneAmbient v.1, by simpa [rightHalfPlaneAmbient_re] using v.2⟩
  invFun z := ⟨rightHalfPlaneAmbient.symm z, by
    rw [← rightHalfPlaneAmbient_re]
    simpa only [LinearIsometryEquiv.apply_symm_apply] using z.2⟩
  left_inv v := Subtype.ext (rightHalfPlaneAmbient.symm_apply_apply v.1)
  right_inv z := Subtype.ext (rightHalfPlaneAmbient.apply_symm_apply z.1)
  continuous_toFun := (rightHalfPlaneAmbient.continuous.comp continuous_subtype_val).subtype_mk
    (fun v => by simpa [rightHalfPlaneAmbient_re] using v.2)
  continuous_invFun := (rightHalfPlaneAmbient.symm.continuous.comp continuous_subtype_val).subtype_mk
    (fun z => by rw [← rightHalfPlaneAmbient_re]; simpa using z.2)

/-- The right half-plane is modeled on precisely the same real tangent
space and the same convex half-space range as the existing surface. -/
def complexRightHalfPlaneModel : ModelWithCorners ℝ Model2 ComplexRightHalfPlane := by
  let e := halfSpaceRightHalfPlaneHomeomorph.symm.toPartialEquiv.trans (𝓡∂ 2).toPartialEquiv
  have hs : e.source = Set.univ := by
    simp [e, PartialEquiv.trans_source, ModelWithCorners.source_eq]
  have ht : e.target = (𝓡∂ 2).target := by
    simp [e, PartialEquiv.trans_target]
  apply ModelWithCorners.ofConvexRange e hs
  · rw [ht, ← ModelWithCorners.range_eq_target]
    exact (𝓡∂ 2).convex_range
  · exact (𝓡∂ 2).continuous.comp halfSpaceRightHalfPlaneHomeomorph.symm.continuous
  · exact halfSpaceRightHalfPlaneHomeomorph.continuous.comp (𝓡∂ 2).continuous_symm
  · rw [ht, ← ModelWithCorners.range_eq_target]
    exact (𝓡∂ 2).nonempty_interior


open FraserSargentProperEmbedding (HalfCylinder)
open FinitePunctureValueGluing


end SteklovLean.Realization.Finite


