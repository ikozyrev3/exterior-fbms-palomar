module

public import SteklovLean.Realization.Analytic.HolePoissonPolarC2
public import SteklovLean.Realization.Analytic.PolarCartesianC2

@[expose] public section

/-! The actual exterior Poisson seed and fixed-cutoff Cartesian scalars,
with local C2 regularity derived rather than assumed outside the cut. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck
local instance localInstance_f8a6faa5_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def holeCartesianPoissonValue (R : ℝ) (f : C(AddCircle (2*Real.pi),ℝ)) : (ℝ × ℝ) → ℝ :=
  polarScalarCartesian (fun r θ => holeExteriorPoissonValue R f r θ)

def holeCartesianFixedCutoffValue (R : ℝ) (f : C(AddCircle (2*Real.pi),ℝ)) : (ℝ × ℝ) → ℝ :=
  polarScalarCartesian (holeFixedCutoffValue R f)

theorem holeCartesianPoissonValue_polar (R : ℝ) (f : C(AddCircle (2*Real.pi),ℝ))
    {r : ℝ} (hr : 0<r) (θ : ℝ) :
    holeCartesianPoissonValue R f (realPolarPoint r θ)=
      holeExteriorPoissonValue R f r (θ : AddCircle (2*Real.pi)) :=
  polarScalarCartesian_polar _ hr θ

theorem holeCartesianFixedCutoffValue_polar (R : ℝ) (f : C(AddCircle (2*Real.pi),ℝ))
    {r : ℝ} (hr : 0<r) (θ : ℝ) :
    holeCartesianFixedCutoffValue R f (realPolarPoint r θ)=
      holeFixedCutoffValue R f r (θ : AddCircle (2*Real.pi)) :=
  polarScalarCartesian_polar _ hr θ

theorem contDiffAt_holeCartesianPoissonValue {R r : ℝ} (hR : 0<R) (hr : R<r)
    {α : ℝ≥0} (f : CircleC2Jet α) (θ : ℝ) :
    ContDiffAt ℝ 2 (holeCartesianPoissonValue R f.val.1) (realPolarPoint r θ) :=
  contDiffAt_polarScalarCartesian _ (hR.trans hr) θ (contDiffAt_holeExteriorPoissonPolar hR f hr)

theorem contDiffAt_holeCartesianFixedCutoffValue {R r : ℝ} (hR : 0<R) (hr : R<r)
    {α : ℝ≥0} (f : CircleC2Jet α) (θ : ℝ) :
    ContDiffAt ℝ 2 (holeCartesianFixedCutoffValue R f.val.1) (realPolarPoint r θ) :=
  contDiffAt_polarScalarCartesian _ (hR.trans hr) θ (contDiffAt_holeFixedCutoffPolar hR f hr)

end Steklov.Realization.Analytic
