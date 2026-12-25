module

public import SteklovLean.Realization.Analytic.Holder.CircleC2Jet
public import SteklovLean.Realization.Analytic.NeckContinuousMoments

@[expose] public section

/-! # The actual closed higher-mode C²,alpha boundary carrier -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder

/-- Vanishing actual angular moments of orders zero and one. -/
def circleHigherC2Submodule (α : ℝ≥0) : Submodule ℝ (CircleC2Jet α) where
  carrier := {f | ∀ (sine : Bool) (n : Fin 2), angularMoment (2 * Real.pi) f.val.1 sine (n.val : ℤ) = 0}
  zero_mem' := by
    intro sine n
    change Steklov.Realization.Analytic.Neck.continuousAngularMomentCLM sine (n.val : ℤ) 0 = 0
    exact map_zero _
  add_mem' := by
    intro f g hf hg sine n
    change Steklov.Realization.Analytic.Neck.continuousAngularMomentCLM sine (n.val : ℤ) (f.val.1+g.val.1) = 0
    rw [map_add]
    change angularMoment (2 * Real.pi) f.val.1 sine (n.val : ℤ) +
      angularMoment (2 * Real.pi) g.val.1 sine (n.val : ℤ) = 0
    rw [hf sine n,hg sine n,add_zero]
  smul_mem' := by
    intro c f hf sine n
    change Steklov.Realization.Analytic.Neck.continuousAngularMomentCLM sine (n.val : ℤ) (c • f.val.1) = 0
    rw [map_smul]
    change c * angularMoment (2 * Real.pi) f.val.1 sine (n.val : ℤ) = 0
    rw [hf sine n,mul_zero]

abbrev CircleHigherC2Jet (α : ℝ≥0) := circleHigherC2Submodule α


end Steklov.Realization.Analytic.Holder
