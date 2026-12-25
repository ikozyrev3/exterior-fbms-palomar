module

public import SteklovLean.Realization.Analytic.HolePoissonCartesianC2
public import SteklovLean.Realization.Analytic.HolePoissonClosedPolarRegularity
public import SteklovLean.Realization.Analytic.PolarCartesianClosedC2

@[expose] public section

/-! The actual Cartesian exterior Poisson seed is jointly C2 through the
closed cut, including half-cut corners, in the genuine exterior domain. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_23b098af_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem contDiffWithinAt_holeCartesianPoissonValue_closed {R r : ℝ} (hR : 0<R) (hr : R≤r)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α) (θ : ℝ) :
    ContDiffWithinAt ℝ 2 (holeCartesianPoissonValue R f.val.1)
      {z : ℝ×ℝ | R≤‖Complex.equivRealProdCLM.symm z‖} (realPolarPoint r θ) :=
  contDiffWithinAt_polarScalarCartesian_closed hR hr θ _
    (contDiffOn_holeExteriorPoissonPolar_closed hR hα hα1 f)

theorem contDiffWithinAt_holeCartesianFixedCutoffValue_closed {R r : ℝ} (hR : 0<R) (hr : R≤r)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α) (θ : ℝ) :
    ContDiffWithinAt ℝ 2 (holeCartesianFixedCutoffValue R f.val.1)
      {z : ℝ×ℝ | R≤‖Complex.equivRealProdCLM.symm z‖} (realPolarPoint r θ) :=
  contDiffWithinAt_polarScalarCartesian_closed hR hr θ _
    (contDiffOn_holeFixedCutoffPolar_closed hR hα hα1 f)

end Steklov.Realization.Analytic
