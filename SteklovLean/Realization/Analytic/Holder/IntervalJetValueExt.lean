module

public import SteklovLean.Realization.Analytic.Holder.IntervalC1Jet

@[expose] public section

/-! Compatible closed interval jets are determined by their values on a
nondegenerate interval, including both endpoints. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
open Set

theorem intervalC1Jet_ext_value {a b : ℝ} {hab : a≤b} {α : ℝ≥0} (h : a<b)
    (f g : IntervalC1Jet hab α) (hv : ∀ t, f.val.1 t=g.val.1 t) : f=g := by
  have h0 : f.val.1=g.val.1 := DFunLike.ext _ _ hv
  have h1 : f.val.2=g.val.2 := by
    apply source_ext
    intro t
    have hf := (intervalC1Jet_hasDerivWithinAt f t).derivWithin (uniqueDiffOn_Icc h t.val t.property)
    have hg := (intervalC1Jet_hasDerivWithinAt g t).derivWithin (uniqueDiffOn_Icc h t.val t.property)
    unfold intervalC1JetFunction at hf hg
    rw [h0] at hf
    exact hf.symm.trans hg
  exact Subtype.ext (Prod.ext h0 h1)

theorem intervalJet_ext_value {a b : ℝ} {hab : a≤b} {α : ℝ≥0} (h : a<b)
    (f g : IntervalJet hab α) (hv : ∀ t, f.val.1 t=g.val.1 t) : f=g := by
  have h0 : f.val.1=g.val.1 := DFunLike.ext _ _ hv
  have h1 : f.val.2.1=g.val.2.1 := by
    apply DFunLike.ext
    intro t
    have hf := (intervalJet_hasDerivWithinAt f t).derivWithin (uniqueDiffOn_Icc h t.val t.property)
    have hg := (intervalJet_hasDerivWithinAt g t).derivWithin (uniqueDiffOn_Icc h t.val t.property)
    unfold jetFunction at hf hg
    rw [h0] at hf
    exact hf.symm.trans hg
  have h2 : f.val.2.2=g.val.2.2 := by
    apply source_ext
    intro t
    have hf := (intervalJet_first_hasDerivWithinAt f t).derivWithin (uniqueDiffOn_Icc h t.val t.property)
    have hg := (intervalJet_first_hasDerivWithinAt g t).derivWithin (uniqueDiffOn_Icc h t.val t.property)
    unfold jetFirst at hf hg
    rw [h1] at hf
    exact hf.symm.trans hg
  exact Subtype.ext (Prod.ext h0 (Prod.ext h1 h2))

end Steklov.Realization.Analytic.Holder
