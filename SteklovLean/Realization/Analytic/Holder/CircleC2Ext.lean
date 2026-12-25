module

public import SteklovLean.Realization.Analytic.Holder.CircleC2Jet

@[expose] public section

/-! # Genuine compatible circle C²,alpha jets are determined by actual values -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder

theorem circleC2Jet_ext_value {α : ℝ≥0} (f g : CircleC2Jet α)
    (h : ∀ θ : AddCircle (2 * Real.pi), f.val.1 θ = g.val.1 θ) : f = g := by
  have h0 : f.val.1 = g.val.1 := ContinuousMap.ext h
  have h1 : f.val.2.1 = g.val.2.1 := by
    apply ContinuousMap.ext
    intro θ
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective θ
    have hf := (circleC2Jet_first_hasDerivAt f t).deriv
    have hg := (circleC2Jet_first_hasDerivAt g t).deriv
    rw [h0] at hf
    exact hf.symm.trans hg
  have h2 : f.val.2.2 = g.val.2.2 := by
    apply source_ext
    intro θ
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective θ
    have hf := (circleC2Jet_second_hasDerivAt f t).deriv
    have hg := (circleC2Jet_second_hasDerivAt g t).deriv
    rw [h1] at hf
    exact hf.symm.trans hg
  apply Subtype.ext
  exact Prod.ext h0 (Prod.ext h1 h2)

end Steklov.Realization.Analytic.Holder
