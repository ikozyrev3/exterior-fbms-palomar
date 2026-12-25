module

public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

@[expose] public section

/-! A linear relation between two normed spaces, which is single-valued and bounded in both directions, is the graph of a continuous linear
equivalence. This is used for the reference problem, where heights and data are related by equations and traces. -/
noncomputable section
namespace Steklov.Realization.Analytic
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **The equivalence defined by a relation.** Every `x` has exactly one partner `y`, `‖y‖ ≤ a ‖x‖`, and every `y` has exactly one partner `x`,
`‖x‖ ≤ b ‖y‖`. -/
theorem exists_equiv_of_graph (L : Submodule ℝ (X × Y)) {a b : ℝ} (hX : ∀ x, ∃ y, (x, y) ∈ L ∧ ‖y‖ ≤ a * ‖x‖) (hX0 : ∀ y, ((0 : X), y) ∈ L → y = 0)
    (hY : ∀ y, ∃ x, (x, y) ∈ L ∧ ‖x‖ ≤ b * ‖y‖) (hY0 : ∀ x, (x, (0 : Y)) ∈ L → x = 0) :
    ∃ e : X ≃L[ℝ] Y, (∀ x y, (x, y) ∈ L ↔ e x = y) ∧ (∀ x, ‖e x‖ ≤ a * ‖x‖) ∧ ∀ y, ‖e.symm y‖ ≤ b * ‖y‖ := by
  have uX {x y y'} (h : (x, y) ∈ L) (h' : (x, y') ∈ L) : y = y' := by
    have h1 := L.sub_mem h h'
    rw [Prod.mk_sub_mk, sub_self] at h1
    exact sub_eq_zero.mp (hX0 _ h1)
  have uY {x x' y} (h : (x, y) ∈ L) (h' : (x', y) ∈ L) : x = x' := by
    have h1 := L.sub_mem h h'
    rw [Prod.mk_sub_mk, sub_self] at h1
    exact sub_eq_zero.mp (hY0 _ h1)
  choose f hf hfb using hX
  choose g hg hgb using hY
  let e : X ≃ₗ[ℝ] Y :=
    { toFun := f
      map_add' := fun x x' => uX (hf (x + x')) (L.add_mem (hf x) (hf x'))
      map_smul' := fun c x => uX (hf (c • x)) (L.smul_mem c (hf x))
      invFun := g
      left_inv := fun x => uY (hg (f x)) (hf x)
      right_inv := fun y => uX (hf (g y)) (hg y) }
  exact ⟨e.toContinuousLinearEquivOfBounds a b hfb hgb, fun x y => ⟨fun h => uX (hf x) h, fun h => h ▸ hf x⟩, hfb, hgb⟩


end Steklov.Realization.Analytic
