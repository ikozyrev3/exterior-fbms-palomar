module

public import SteklovLean.Realization.Analytic.FilledDoublingGlobalJacobiFormula
public import SteklovLean.Realization.Analytic.SheetCutoffGreen

@[expose] public section

/-! Green's formula with a cutoff for the conjugated Jacobi operator of the sheet. The weight is `Ω⁻²`. -/

noncomputable section
open scoped Topology ContDiff
open Set Filter
namespace Steklov.Realization.Analytic

/-- The weight `Ω⁻²` which puts the conjugated Jacobi operator in divergence form. -/
def sheetWeight (d t : ℝ) : ℝ := Real.exp (2 * filledDoublingGlobalLogWeight d t)

theorem sheetWeight_pos (d t : ℝ) : 0 < sheetWeight d t := Real.exp_pos _

theorem sheetWeight_hasDerivAt {d : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) (t : ℝ) :
    HasDerivAt (sheetWeight d) (sheetWeight d t * filledDoublingGlobalDrift d t) t :=
  (((contDiff_filledDoublingGlobalLogWeight hd0 hd).differentiable (by simp) t).hasDerivAt.const_mul 2).exp

theorem jacobi_eq_cylinderOp {d : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) {u : ℝ × ℝ → ℝ} (p : ℝ × ℝ)
    (hu : ContDiffAt ℝ 2 u p) : cylinderOp (filledDoublingGlobalDrift d) (filledDoublingGlobalPotential d) u p =
      (filledDoublingScale d p.1) ^ 2 * filledDoublingNativeGlobalConjugatedJacobi hd0 hd u p :=
  (filledDoublingNativeGlobalConjugatedJacobi_formula hd0 hd p hu).symm


end Steklov.Realization.Analytic
