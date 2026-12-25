module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.LinearAlgebra.CrossProduct
public import SteklovLean.Realization.Finite.ExteriorTarget

@[expose] public section

/-! The actual half-centre recentering preserves the Neumann condition of a
vertical graph along a regular edge arc, after reparametrizing the actual
surface by its new horizontal coordinates. -/

noncomputable section
open scoped ContDiff RealInnerProductSpace Topology
namespace SteklovLean.Realization.Finite

/-- Product coordinates on the actual recentered ambient chart. -/
def articleHalfRecenteringProductCoordinatesCLM :
    ExteriorAmbient →L[ℝ] ((ℝ × ℝ) × ℝ) :=
  { toLinearMap :=
      { toFun := fun X => ((X 0, X 1), X 2)
        map_add' := by intro X Y; ext <;> simp
        map_smul' := by intro a X; ext <;> simp }
    cont := by fun_prop }


end SteklovLean.Realization.Finite


