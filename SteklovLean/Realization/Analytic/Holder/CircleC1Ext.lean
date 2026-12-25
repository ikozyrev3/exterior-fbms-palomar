module

public import SteklovLean.Realization.Analytic.Holder.CircleC1Jet

@[expose] public section

/-! # Compatible circle C¹,alpha jets are determined by their actual values -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder

theorem circleC1Jet_ext_value {α : ℝ≥0} (f g : CircleC1Jet α)
    (h : ∀ θ : AddCircle (2 * Real.pi), values f.val.1 θ = values g.val.1 θ) : f = g := by
  apply Subtype.ext
  apply Prod.ext
  · exact source_ext h
  · apply source_ext
    intro θ
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective θ
    have he : (fun x : ℝ => values f.val.1 (x : AddCircle (2 * Real.pi))) =
        (fun x : ℝ => values g.val.1 (x : AddCircle (2 * Real.pi))) := funext fun x => h _
    have hf := circleC1Jet_hasDerivAt f t
    rw [he] at hf
    exact hf.unique (circleC1Jet_hasDerivAt g t)

end Steklov.Realization.Analytic.Holder
