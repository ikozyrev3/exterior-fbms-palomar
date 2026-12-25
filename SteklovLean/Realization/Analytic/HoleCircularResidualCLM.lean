module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import SteklovLean.Realization.Analytic.Holder.SourceProductCLM
public import SteklovLean.Realization.Analytic.HoleFullCutoffResidual

@[expose] public section

/-! The actual circular cutoff/drift/potential residual is a bounded
linear map of complete C2 circle data, including the radius-R boundary. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_21bb1150_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def holeExteriorPoissonCLM {R r : ℝ} (hR : 0<R) (hr : R≤r) (α : ℝ≥0) :
    Source (AddCircle (2*Real.pi)) α →L[ℝ] Source (AddCircle (2*Real.pi)) α :=
  if h : r=R then ContinuousLinearMap.id ℝ _ else
    circlePoissonSourceCLM (div_nonneg hR.le (hR.trans_le hr).le)
      ((div_lt_one (hR.trans_le hr)).mpr (lt_of_le_of_ne hr (Ne.symm h))) α

theorem holeExteriorPoissonCLM_apply {R r : ℝ} (hR : 0<R) (hr : R≤r) {α : ℝ≥0}
    (f : Source (AddCircle (2*Real.pi)) α) :
    holeExteriorPoissonCLM hR hr α f=holeExteriorPoissonSource hR hr f := by
  unfold holeExteriorPoissonCLM holeExteriorPoissonSource
  split_ifs <;> rfl

def holeFullCutoffResidualCLM {R r : ℝ} (hR : 0<R) (hr : R≤r)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (br bθ V : Source (AddCircle (2*Real.pi)) α) :
    CircleC2Jet α →L[ℝ] Source (AddCircle (2*Real.pi)) α :=
  let P := holeExteriorPoissonCLM hR hr α
  let Z := P.comp (circleC2ValueHolderCLM hα1.le)
  let N := (-1/r) • P.comp (poissonNormalValueHolderCLM hα hα1)
  let A := P.comp (circleC2FirstHolderCLM hα1.le)
  let χ0 := filledRadialCutoffDerivative 0 r
  let χ1 := filledRadialCutoffDerivative 1 r
  let χ2 := filledRadialCutoffDerivative 2 r
  ((χ2+χ1/r) • Z+(2*χ1) • N)+
    χ0 • ((sourceProductCLM br).comp N+(1/r) • (sourceProductCLM bθ).comp A+
      (sourceProductCLM V).comp Z)+χ1 • (sourceProductCLM br).comp Z

theorem holeFullCutoffResidualCLM_apply {R r : ℝ} (hR : 0<R) (hr : R≤r)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (br bθ V : Source (AddCircle (2*Real.pi)) α) (f : CircleC2Jet α) :
    holeFullCutoffResidualCLM hR hr hα hα1 br bθ V f=
      holeFullCutoffResidualSource hR hr hα hα1 f br bθ V := by
  apply source_ext
  intro θ
  simp only [holeFullCutoffResidualCLM,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply,holeExteriorPoissonCLM_apply]
  rfl

theorem holeFullCutoffResidualSource_add {R r : ℝ} (hR : 0<R) (hr : R≤r)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (br bθ V : Source (AddCircle (2*Real.pi)) α) (f g : CircleC2Jet α) :
    holeFullCutoffResidualSource hR hr hα hα1 (f+g) br bθ V=
      holeFullCutoffResidualSource hR hr hα hα1 f br bθ V+
      holeFullCutoffResidualSource hR hr hα hα1 g br bθ V := by
  simpa only [holeFullCutoffResidualCLM_apply] using
    (holeFullCutoffResidualCLM hR hr hα hα1 br bθ V).map_add f g

theorem holeFullCutoffResidualSource_smul {R r : ℝ} (hR : 0<R) (hr : R≤r)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (br bθ V : Source (AddCircle (2*Real.pi)) α) (s : ℝ) (f : CircleC2Jet α) :
    holeFullCutoffResidualSource hR hr hα hα1 (s • f) br bθ V=
      s • holeFullCutoffResidualSource hR hr hα hα1 f br bθ V := by
  simpa only [holeFullCutoffResidualCLM_apply] using
    (holeFullCutoffResidualCLM hR hr hα hα1 br bθ V).map_smul s f

end Steklov.Realization.Analytic
