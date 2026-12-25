module

public import SteklovLean.Realization.Finite.ActualFieldNeumann

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite
open FraserSargentProperEmbedding (HalfCylinder)

/-- Change from the centred native pole chart to a common absolute angle. -/
theorem interiorPolePullback_absolute {c t θ : ℝ} (p : InteriorCylinderPole c)
    (ht : Real.artanh c ≤ t) :
    interiorCylinderPolePullback c p t (θ - Real.Angle.toReal (p.1.2 : Real.Angle)) =
      interiorCylinderPoleFieldExtension c p (⟨t, ht⟩, (θ : AddCircle (2*Real.pi))) := by
  have he : ((Real.Angle.toReal (p.1.2 : Real.Angle)) : AddCircle (2*Real.pi)) = p.1.2 :=
    Real.Angle.coe_toReal _
  rw [interiorCylinderPolePullback, dite_eq_left ht, AddCircle.coe_sub, he]
  congr 2
  abel

theorem boundaryPolePullback_absolute {c t θ : ℝ} (v : AddCircle (2*Real.pi))
    (ht : Real.artanh c ≤ t) :
    boundaryCylinderPolePullback c v t (θ - Real.Angle.toReal (v : Real.Angle)) =
      boundaryCylinderPoleFieldExtension c v (⟨t, ht⟩, (θ : AddCircle (2*Real.pi))) := by
  have he : (Real.Angle.toReal (v : Real.Angle) : AddCircle (2*Real.pi)) = v :=
    Real.Angle.coe_toReal _
  rw [boundaryCylinderPolePullback, dite_eq_left ht, AddCircle.coe_sub, he]
  congr 2
  abel

/-- The literal finite native field evaluated at an absolute angle. -/
def articleNativeFiniteField {c : ℝ} {I J : Type*} [Fintype I] [Fintype J]
    (p : I → InteriorCylinderPole c) (v : J → AddCircle (2*Real.pi))
    (w : I → ℝ) (z : J → ℝ) (b : ℝ) (q : HalfCylinder (Real.artanh c)) : ℝ :=
  b * upsilon c q.1 + (∑ i, w i * interiorCylinderPoleFieldExtension c (p i) q) +
    ∑ j, z j * boundaryCylinderPoleFieldExtension c (v j) q

/-- The actual finite native field has the one-sided Robin derivative at
every boundary point distinct from its boundary sources. -/
theorem articleNativeFiniteField_robin {c θ : ℝ} {I J : Type*}
    [Fintype I] [Fintype J] (hc : (1/2 : ℝ) ≤ c) (hc1 : c < 1)
    (hd : criticality c ≠ 0) (p : I → InteriorCylinderPole c)
    (v : J → AddCircle (2*Real.pi)) (w : I → ℝ) (z : J → ℝ) (b : ℝ)
    (hsep : ∀ j, (θ : AddCircle (2*Real.pi)) ≠ v j) :
    HasDerivWithinAt
      (fun t => if ht : Real.artanh c ≤ t then
        articleNativeFiniteField p v w z b (⟨t, ht⟩, (θ : AddCircle (2*Real.pi))) else 0)
      (c * articleNativeFiniteField p v w z b
        (boundaryCylinderPoint c (θ : AddCircle (2*Real.pi))))
      (Ici (Real.artanh c)) (Real.artanh c) := by
  classical
  let α := fun j => Real.Angle.toReal (v j : Real.Angle)
  let β := fun i => Real.Angle.toReal ((p i).1.2 : Real.Angle)
  have hφ (j : J) : Complex.exp (((θ - α j : ℝ) : ℂ)*Complex.I) ≠ 1 := by
    apply angle_coe_ne_zero_implies_phase_ne_one
    have he : (α j : AddCircle (2*Real.pi)) = v j := Real.Angle.coe_toReal _
    change (((θ - α j : ℝ) : AddCircle (2*Real.pi))) ≠ 0
    rw [AddCircle.coe_sub, he]
    exact sub_ne_zero.mpr (hsep j)
  have hh := finitePolePullbacks_hasDerivWithinAt_robin hc hc1 hd p v α β w z b θ hφ
  have he (t : ℝ) (ht : Real.artanh c ≤ t) :
      (b * upsilon c t + (∑ i, w i * interiorCylinderPolePullback c (p i) t (θ-β i)) +
        ∑ j, z j * boundaryCylinderPolePullback c (v j) t (θ-α j)) =
      articleNativeFiniteField p v w z b (⟨t,ht⟩, (θ : AddCircle (2*Real.pi))) := by
    unfold articleNativeFiniteField
    simp only [β, α, interiorPolePullback_absolute _ ht, boundaryPolePullback_absolute _ ht]
  have he' : (fun t => if ht : Real.artanh c ≤ t then
        articleNativeFiniteField p v w z b (⟨t, ht⟩, (θ : AddCircle (2*Real.pi))) else 0) =ᶠ[𝓝[≥] (Real.artanh c)]
      (fun t => b * upsilon c t + (∑ i, w i * interiorCylinderPolePullback c (p i) t (θ-β i)) +
        ∑ j, z j * boundaryCylinderPolePullback c (v j) t (θ-α j)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [dite_eq_left (show Real.artanh c ≤ t from ht)]
    exact (he t ht).symm
  have h0 := he (Real.artanh c) le_rfl
  rw [h0] at hh
  exact hh.congr_of_eventuallyEq_of_mem he' (self_mem_Ici)


end SteklovLean.Realization.Finite


