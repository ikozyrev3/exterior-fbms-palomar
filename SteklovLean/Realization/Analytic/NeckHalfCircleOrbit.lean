module

public import SteklovLean.Realization.Analytic.NeckHalfCircleFold

@[expose] public section

/-! The half-angle interval and its angular reflection cover the actual quotient circle. -/
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Set
local instance localInstance_42767c38_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

theorem exists_halfAngle_or_reflection (θ : AddCircle (2*Real.pi)) :
    ∃ x : NeckHalfAngle, (x.val : AddCircle (2*Real.pi)) = θ ∨
      (Real.pi : AddCircle (2*Real.pi))-(x.val : AddCircle (2*Real.pi)) = θ := by
  obtain ⟨x,hx,rfl⟩ := by
    simpa only [mem_image] using AddCircle.coe_image_Ico_eq (2*Real.pi) (-(Real.pi/2)) ▸ mem_univ θ
  by_cases h : x ≤ Real.pi/2
  · exact ⟨⟨x,hx.1,h⟩,Or.inl rfl⟩
  · have hy : Real.pi-x ∈ Icc (-(Real.pi/2)) (Real.pi/2) := by
      constructor <;> linarith [hx.2]
    refine ⟨⟨Real.pi-x,hy⟩,Or.inr ?_⟩
    rw [← AddCircle.coe_sub,show Real.pi-(Real.pi-x) = x by ring]

theorem circle_eq_of_half_values_and_reflection (F G : C(AddCircle (2*Real.pi),ℝ))
    (hF : ∀ θ, F ((Real.pi : AddCircle (2*Real.pi))-θ) = F θ)
    (hG : ∀ θ, G ((Real.pi : AddCircle (2*Real.pi))-θ) = G θ)
    (h : ∀ x : NeckHalfAngle, F (x.val : AddCircle (2*Real.pi)) = G (x.val : AddCircle (2*Real.pi))) : F = G := by
  ext θ
  obtain ⟨x,hx|hx⟩ := exists_halfAngle_or_reflection θ
  · rw [← hx]; exact h x
  · rw [← hx,hF,hG]; exact h x

end Steklov.Realization.Analytic.Neck
