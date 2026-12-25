module

public import SteklovLean.Realization.Analytic.Holder.CircleC1Jet
public import SteklovLean.Realization.Analytic.Holder.CircleC2Jet
public import SteklovLean.Realization.Analytic.NeckDirichletErrorUniform

@[expose] public section

/-! # The genuine higher boundary error between complete compatible carriers
This constructs the map and its quantitative bound. Linearity/operator
assembly and the infinite homogeneous interior identification remain separate.
-/
open scoped NNReal
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder

def higherDirichletErrorJetMap {S : ℝ} (hS : 1 ≤ S) (α : ℝ≥0) (hα : (α : ℝ) ≤ 1)
    (right : Bool) (f g : CircleC2Jet α) : CircleC1Jet α :=
  ⟨higherDirichletErrorC1All S f.val.1 g.val.1 right α hα,
    (mem_circleC1JetSubmodule_iff_derivative _).mpr
      (higherDirichletErrorC1All_hasDerivAt hS hα f.val.1 f.val.2.1 g.val.1 g.val.2.1 f.val.2.2 g.val.2.2
        (circleC2Jet_first_hasDerivAt f) (circleC2Jet_second_hasDerivAt f)
        (circleC2Jet_first_hasDerivAt g) (circleC2Jet_second_hasDerivAt g) right)⟩

theorem higherDirichletErrorJetMap_norm_bound {S : ℝ} (hS : 1 ≤ S) (α : ℝ≥0) (hα : (α : ℝ) ≤ 1)
    (right : Bool) (f g : CircleC2Jet α) :
    ‖higherDirichletErrorJetMap hS α hα right f g‖ ≤
      dirichletHigherUniformConstant * Real.exp (-2 * S) * (‖f‖ + ‖g‖) := by
  have h := higherDirichletErrorC1All_uniform_bound hS hα f.val.1 f.val.2.1 g.val.1 g.val.2.1 f.val.2.2 g.val.2.2
    (circleC2Jet_first_hasDerivAt f) (circleC2Jet_second_hasDerivAt f)
    (circleC2Jet_first_hasDerivAt g) (circleC2Jet_second_hasDerivAt g) right
  apply h.trans
  exact mul_le_mul_of_nonneg_left
    (add_le_add (circleC2Jet_second_norm_le f) (circleC2Jet_second_norm_le g))
    (mul_nonneg dirichletHigherUniformConstant_pos.le (Real.exp_pos _).le)


end Steklov.Realization.Analytic.Neck
