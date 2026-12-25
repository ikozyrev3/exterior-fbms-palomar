module

public import SteklovLean.Realization.Analytic.PhysicalCylinderLogWeight

@[expose] public section

/-! EVERY genuine quotient observation has a canonical physical lift,
with its actual displacement controlled explicitly. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Holder Set
local instance localInstance_20d3f86b_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem exists_physicalCentreCylinderProjection_canonical {k : ℝ} (hk : 0<k)
    (base : ℝ×ℝ) (p : ℝ×AddCircle (2*Real.pi)) :
    ∃ x : ℂ, physicalCentreCylinderProjection k base x=p ∧
      |x.im|≤Real.pi*k ∧ ‖x‖≤k*(|p.1-base.1|+Real.pi) := by
  let a := AddCircle.equivIoc (2*Real.pi) (-Real.pi) (p.2-(base.2 : AddCircle (2*Real.pi)))
  have ha : |a.val|≤Real.pi := by
    apply abs_le.mpr
    have hb := a.property
    change -Real.pi<a.val ∧ a.val≤-Real.pi+2*Real.pi at hb
    constructor <;> linarith
  have he : (a.val : AddCircle (2*Real.pi))=p.2-(base.2 : AddCircle (2*Real.pi)) :=
    AddCircle.coe_equivIoc (p := 2*Real.pi) (a := -Real.pi) (y := p.2-(base.2 : AddCircle (2*Real.pi)))
  let x : ℂ := ⟨k*(p.1-base.1),k*a.val⟩
  have hc (u : ℝ) : k*u/k=u := by field_simp
  refine ⟨x,?_,?_,?_⟩
  · apply Prod.ext
    · change base.1+k*(p.1-base.1)/k=p.1
      rw [hc,add_sub_cancel]
    · change ((base.2+k*a.val/k : ℝ) : AddCircle (2*Real.pi))=p.2
      rw [hc,AddCircle.coe_add,he]
      abel
  · change |k*a.val|≤Real.pi*k
    rw [abs_mul,abs_of_pos hk]
    exact (mul_le_mul_of_nonneg_left ha hk.le).trans_eq (mul_comm k Real.pi)
  · calc
      _ ≤ |x.re|+|x.im| := Complex.norm_le_abs_re_add_abs_im x
      _ = k*|p.1-base.1|+k*|a.val| := by
        change |k*(p.1-base.1)|+|k*a.val|=_
        simp only [abs_mul,abs_of_pos hk]
      _ ≤ k*|p.1-base.1|+k*Real.pi := add_le_add (le_refl _) (mul_le_mul_of_nonneg_left ha hk.le)
      _ = _ := by ring

end Steklov.Realization.Analytic
