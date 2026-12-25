module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import SteklovLean.Realization.Analytic.HalfBoundaryExteriorResidualCLM

@[expose] public section

/-! Genuine bounded linear boundary-data-to-global-residual map. Its
canonical choice retains the entire actual sharp-source specification. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory
local instance localInstance_d1e2cbf8_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩
section
variable {d R : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) (t : Ici (filledDoublingA d)) (θ0 : ℝ)
    (hcentre : t.val=filledDoublingA d) (hR : 0<R) (hR1 : R≤1)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)

def halfBoundaryResidualCLM : CircleMeanZeroC2Jet α →L[ℝ] Source ℂ α :=
  (halfExteriorSourceExtensionCLM hR α).comp
    (halfBoundaryExteriorResidualCLM hd0 hd t θ0 hcentre hR hR1 hα hα1)

local notation "Q" => halfBoundaryResidualCLM hd0 hd t θ0 hcentre hR hR1 hα hα1

def halfBoundaryResidualSourceSpec (f : CircleMeanZeroC2Jet α) (q : Source ℂ α) : Prop :=
    let S := filledDoublingComplexEndDomain d (filledDoublingScale d t.val) (t.val,θ0)
    (∀ s : Icc R 1, ∀ x : {z : ℂ // z∈S ∧ s.val≤‖z‖ ∧ ‖z‖≤2*s.val},
      values q x.val=values (holeGlobalUnnormalizedResidualSource hd0 hd t hR s.property.1 s.property.2 hα hα1
        f.val (circleMeanZeroC2Jet_integral_zero f)) (holeAnnularEndInclusion S (hR.trans_le s.property.1) x)) ∧
    (∀ z∈S, R<‖z‖ → values q z=holeGlobalResidualPointValue hd0 hd t θ0 R f.val z) ∧
    (∀ z∈S, 2≤‖z‖ → values q z=0) ∧
    (∀ z : ℂ, 4≤‖z‖ → values q z=0) ∧
    HasCompactSupport (fun z : ℂ => values q z) ∧
    sourceScaledHolderNorm R q≤(holeResidualSharpCompactConstant α/R)*‖f‖ ∧
    (∀ z : ℂ, |values q z|≤(holeResidualSharpCompactConstant α/R)*‖f‖) ∧
    (∀ s : Icc R 1, sourceScaledHolderNorm s.val (s.val^2 • sourceRestriction
      {z : ℂ | z∈S ∧ s.val≤‖z‖ ∧ ‖z‖≤2*s.val} q)≤holeGlobalMetricResidualConstant α*R*‖f‖) ∧
    (∀ z : ℂ, 2≤‖z‖ → values q z=0)

local notation "PS" => halfBoundaryResidualSourceSpec hd0 hd t θ0 hR hα hα1

theorem halfBoundaryResidualCLM_spec (f : CircleMeanZeroC2Jet α) : PS f (Q f) := by
  obtain ⟨e,hen,hq⟩ := exists_holeResidualSharpCompactSource_half_linear_extension hd0 hd t θ0 hcentre hR hR1
    hα hα1 f.val (circleMeanZeroC2Jet_integral_zero f)
  have he : e=halfBoundaryExteriorResidual hd0 hd t θ0 hcentre hR hR1 hα hα1 f := by
    apply halfExteriorResidual_readings_unique hd0 hd t θ0 hcentre hR hR1 hα hα1 f
    · exact ⟨hq.1,hq.2.2.2.2.2.2.2.2⟩
    · exact (halfBoundaryExteriorResidual_spec hd0 hd t θ0 hcentre hR hR1 hα hα1 f).1
  have hqe : Q f=halfExteriorSourceExtensionCLM hR α e := by
    change halfExteriorSourceExtensionCLM hR α
      (halfBoundaryExteriorResidual hd0 hd t θ0 hcentre hR hR1 hα hα1 f)=_
    rw [← he]
  have hOld : PS f (halfExteriorSourceExtensionCLM hR α e) := by
    unfold halfBoundaryResidualSourceSpec
    exact hq
  exact Eq.mp (congrArg (PS f) hqe.symm) hOld


end
end Steklov.Realization.Analytic
