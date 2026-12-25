module

public import SteklovLean.Realization.Analytic.FilledNativeHalfCutErrorJets
public import SteklovLean.Realization.Analytic.FilledReflectedNativePhysicalBound
public import SteklovLean.Realization.Analytic.HoleBoundaryTraceSmallness

@[expose] public section

/-! Actual compatible HALF C2/C1 error bound from the SAME solved source,
with local original-data radius gain. No global correction norm replaces
that local estimate. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory
local instance localInstance_6dbea26f_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem filledHalfCutErrorJets_bound_from_source {d δ R : ℝ} {α : ℝ≥0}
    (hd0 : FilledPole d) (hd : d≤1/2) (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (hδ : 0<δ) (hδ1 : δ<1) (t : Ici (filledDoublingA d))
    (hcentre : t.val=filledDoublingA d) (θ0 : ℝ) (hR : 0<R) (hR1 : R≤1)
    {L : ℝ} (htrunc : t.val≤filledDoublingT d+L) (f : CircleC2Jet α)
    (q : Source ℂ α) (hint : Integrable (fun z : ℂ => |values q z|) volume)
    (hqn : sourceScaledHolderNorm R q≤(holeResidualSharpCompactConstant α/R)*‖f‖)
    (hqabs : ∀ z : ℂ, |values q z|≤(holeResidualSharpCompactConstant α/R)*‖f‖)
    (hzero : ∀ z : ℂ, 4≤‖z‖ → values q z=0)
    (hzeroS : ∀ z∈filledDoublingComplexEndDomain d (filledDoublingScale d t.val) (t.val,θ0),
      2≤‖z‖ → values q z=0)
    (hmass : (∫ z in filledDoublingComplexEndDomain d (filledDoublingScale d t.val) (t.val,θ0),
      |values q z| ∂volume)≤Real.pi*holeResidualSharpCompactConstant α*R*‖f‖+
        (2+|Real.log R|/Real.log 2)*(4*Real.pi*holeGlobalMetricResidualConstant α*R*‖f‖))
    (G : FilledCylinderSource (filledDoublingA d) α) (C : ℝ)
    (U : FilledC2HolderJet (filledDoublingA d) α)
    (hG : ∀ p, values G p=Real.exp (δ*p.1.val)*filledNativeToCylinderFactor d p.1.val*
      filledPhysicalPeriodizedForcing t θ0 q p)
    (hP : ∀ p, filledWeightedEndJacobi δ C U p=filledNativeToCylinderFactor d p.1.val*
      filledPhysicalPeriodizedForcing t θ0 q p)
    (hRobin : ∀ θ, filledWeightedEndRobin (filledDoublingC d) δ C U θ=0)
    (hN : |C|+‖U‖≤filledCylinderCompleteC2Constant α δ*(1+|d|⁻¹)*
      (‖values G‖+(nnHolderNorm α (values G) : ℝ))) :
    let hk := filledDoublingScale_pos hd0.le hd t.property
    let hklo := le_trans (filledDoublingC_lower hd) (filledDoublingScale_lower hd0.le hd t.property)
    ‖filledNativeHalfCutValueErrorJet hd0.le hd hα hα1.le hδ.le hδ1.le C U hRobin hk hklo hR.le hR1 θ0‖+
      ‖filledNativeHalfCutNormalErrorJet hd0.le hd hα hα1.le hδ.le hδ1.le C U hRobin hk hklo hR.le hR1 θ0‖≤
      holeBoundaryTraceErrorBound α δ L d t.val R ‖f‖ ∧
    ‖filledNativeBoundaryCircleValueJet hd0.le hd hα hα1.le hδ.le hδ1.le C U hRobin hk hklo hR.le hR1 θ0‖+
      ‖filledNativeBoundaryCircleNormalJet hd0.le hd hα hα1.le hδ.le hδ1.le C U hRobin hk hklo hR.le hR1 θ0‖≤
      holeBoundaryTraceErrorBound α δ L d t.val R ‖f‖ := by
  let Z := filledBoundaryCirclePatch d (filledDoublingScale d t.val) θ0
  have hb := filledPeriodizedCorrection_reflected_native_physical_patch_bound hd0 hd hδ hδ1 hα hα1 t hcentre θ0 q hint
    hR (holeResidualSharpCompactConstant_nonneg hα) (norm_nonneg f) hqabs hzero hzeroS hmass
    G hG U (fun p _ => hP p) hRobin htrunc hR1 hqn hN Z (fun z hz => hz)
  let A := holeResidualCorrectionValueBound α d t.val R ‖f‖
  let J := (filledCorrectionPolynomialConstant α δ L*(1/|d|)^41)*holeResidualSharpCompactConstant α*R*‖f‖
  have hJ : 0≤J := by
    dsimp only [J]
    positivity [filledCorrectionPolynomialConstant_nonneg α hδ hδ1 L,holeResidualSharpCompactConstant_nonneg hα]
  have he := hb.trans_eq (show _=512*(25*max A 0+130*(8*filledOmegaC2JetBound)*J) by
    dsimp only [A,J]
    unfold holeResidualCorrectionValueBound
    ring)
  have hp := (he.trans (reflected_native_patch_scalar_domination A hJ)).trans_eq (show _=
      holeReflectedNativeCorrectionPatchBound α δ L d t.val R ‖f‖ by
    dsimp only [A,J]
    unfold holeReflectedNativeCorrectionPatchBound holeNativeCorrectionPatchBound holeCorrectionPatchBound
    ring)
  have hscaled := mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ)≤320)
  constructor
  · exact (filledNativeHalfCutErrorJets_pair_norm_le hd0.le hd hα hα1.le hδ.le hδ1.le C U hRobin
      (filledDoublingScale_pos hd0.le hd t.property)
      (le_trans (filledDoublingC_lower hd) (filledDoublingScale_lower hd0.le hd t.property)) hR.le hR1 θ0).trans hscaled
  · exact (filledNativeBoundaryCircleJets_pair_norm_le hd0.le hd hα hα1.le hδ.le hδ1.le C U hRobin
      (filledDoublingScale_pos hd0.le hd t.property)
      (le_trans (filledDoublingC_lower hd) (filledDoublingScale_lower hd0.le hd t.property)) hR.le hR1 θ0).trans hscaled

end Steklov.Realization.Analytic
