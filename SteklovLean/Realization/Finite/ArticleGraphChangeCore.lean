module

public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-! # First-order cancellation for changing graph coordinates

For a graph with slope `g`, the source's normal displacement has horizontal
component `-v*g/(1+|g|^2)` and vertical component `v/(1+|g|^2)`. Re-expressing
it over the shifted horizontal coordinate adds back exactly the slope term.
This module proves that actual first-order cancellation; it does not assert
the quadratic scaled Holder estimate of Lemma `lem:graphchange`. -/

noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace
namespace SteklovLean.Realization.Finite

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The source first variation of a vertical graph under normal displacement,
written in its actual horizontal and vertical coordinates. -/
def articleGraphChangeFirstVariation (g : Plane) (v : ℝ) : Plane × ℝ :=
  (-(v / (1 + ‖g‖ ^ 2)) • g, v / (1 + ‖g‖ ^ 2))

/-- The first-order vertical discrepancy vanishes exactly after composing
with the graph's horizontal coordinate change. The slope `g` and the normal
factor `1+‖g‖²` are the genuine graph quantities, not independent error
parameters. -/
theorem articleGraphChange_firstOrder_vertical_cancellation (g : Plane) (v : ℝ) :
    (articleGraphChangeFirstVariation g v).2 -
        inner ℝ g (articleGraphChangeFirstVariation g v).1 - v = 0 := by
  have hd : 0 < 1 + ‖g‖ ^ 2 := by positivity
  have hinner : inner ℝ g (-(v / (1 + ‖g‖ ^ 2)) • g) =
      -(v / (1 + ‖g‖ ^ 2)) * ‖g‖ ^ 2 := by
    simp [real_inner_smul_right, inner_neg_right]
  change v / (1 + ‖g‖ ^ 2) -
      inner ℝ g (-(v / (1 + ‖g‖ ^ 2)) • g) - v = 0
  rw [hinner]
  field_simp [ne_of_gt hd]
  <;> ring


end SteklovLean.Realization.Finite


