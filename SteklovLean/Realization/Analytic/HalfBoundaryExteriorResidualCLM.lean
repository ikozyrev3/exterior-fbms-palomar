module

public import SteklovLean.Realization.Analytic.HalfExteriorResidualReadings
public import SteklovLean.Realization.Analytic.HoleAnnularResidualLinearity

@[expose] public section

/-! Canonical exterior residual as a bounded linear map of actual complete
mean-zero C2 data. Choice is made only after geometric existence; exact
annular readings and the outer cutoff prove uniqueness and linearity. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory
local instance localInstance_fc9b1f05_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩
section
variable {d R : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) (t : Ici (filledDoublingA d)) (θ0 : ℝ)
    (hcentre : t.val=filledDoublingA d) (hR : 0<R) (hR1 : R≤1)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
local notation "P" => halfExteriorResidualReadings hd0 hd t θ0 hR hα hα1
local notation "E" => halfExteriorSourceExtensionCLM hR α

theorem halfExteriorResidualReadings_add (f g : CircleMeanZeroC2Jet α)
    (e1 e2 : Source (halfClosedExterior R) α) (h1 : P f e1) (h2 : P g e2) : P (f+g) (e1+e2) := by
  constructor
  · intro s x
    have hlin := congrArg (fun q : Source (HolePhysicalAnnulus s.val) α =>
      values q (holeAnnularEndInclusion _ (hR.trans_le s.property.1) x))
      (holeGlobalUnnormalizedResidualSource_add hd0 hd t hR s.property.1 s.property.2 hα hα1 f.val g.val
        (circleMeanZeroC2Jet_integral_zero f) (circleMeanZeroC2Jet_integral_zero g)
        (circleMeanZeroC2Jet_integral_zero (f+g)))
    calc
      _ = values (E e1) x.val+values (E e2) x.val := by rw [(E).map_add]; rfl
      _ = _ := congrArg₂ (fun a b : ℝ => a+b) (h1.1 s x) (h2.1 s x)
      _ = _ := hlin.symm
  · intro z hz
    calc
      _ = values (E e1) z+values (E e2) z := by rw [(E).map_add]; rfl
      _ = 0+0 := congrArg₂ (fun a b : ℝ => a+b) (h1.2 z hz) (h2.2 z hz)
      _ = 0 := by ring

theorem halfExteriorResidualReadings_smul (a : ℝ) (f : CircleMeanZeroC2Jet α)
    (e : Source (halfClosedExterior R) α) (he : P f e) : P (a • f) (a • e) := by
  constructor
  · intro s x
    have hlin := congrArg (fun q : Source (HolePhysicalAnnulus s.val) α =>
      values q (holeAnnularEndInclusion _ (hR.trans_le s.property.1) x))
      (holeGlobalUnnormalizedResidualSource_smul hd0 hd t hR s.property.1 s.property.2 hα hα1 a f.val
        (circleMeanZeroC2Jet_integral_zero f) (circleMeanZeroC2Jet_integral_zero (a • f)))
    calc
      _ = a*values (E e) x.val := by rw [(E).map_smul]; rfl
      _ = _ := congrArg (fun v : ℝ => a*v) (he.1 s x)
      _ = _ := hlin.symm
  · intro z hz
    calc
      _ = a*values (E e) z := by rw [(E).map_smul]; rfl
      _ = a*0 := congrArg (fun v : ℝ => a*v) (he.2 z hz)
      _ = 0 := by ring

def halfBoundaryExteriorResidual (f : CircleMeanZeroC2Jet α) : Source (halfClosedExterior R) α :=
  (exists_halfExteriorResidual_readings_bound hd0 hd t θ0 hcentre hR hR1 hα hα1 f).choose

local notation "S" => halfBoundaryExteriorResidual hd0 hd t θ0 hcentre hR hR1 hα hα1

theorem halfBoundaryExteriorResidual_spec (f : CircleMeanZeroC2Jet α) :
    P f (S f) ∧ sourceScaledHolderNorm R (S f)≤5*(holeGlobalMetricResidualConstant α*R/R^2*‖f‖) :=
  (exists_halfExteriorResidual_readings_bound hd0 hd t θ0 hcentre hR hR1 hα hα1 f).choose_spec

theorem halfBoundaryExteriorResidual_add (f g : CircleMeanZeroC2Jet α) : S (f+g)=S f+S g := by
  apply halfExteriorResidual_readings_unique hd0 hd t θ0 hcentre hR hR1 hα hα1 (f+g)
  · exact (halfBoundaryExteriorResidual_spec hd0 hd t θ0 hcentre hR hR1 hα hα1 (f+g)).1
  · exact halfExteriorResidualReadings_add hd0 hd t θ0 hR hα hα1 f g (S f) (S g)
      (halfBoundaryExteriorResidual_spec hd0 hd t θ0 hcentre hR hR1 hα hα1 f).1
      (halfBoundaryExteriorResidual_spec hd0 hd t θ0 hcentre hR hR1 hα hα1 g).1

theorem halfBoundaryExteriorResidual_smul (a : ℝ) (f : CircleMeanZeroC2Jet α) : S (a • f)=a • S f := by
  apply halfExteriorResidual_readings_unique hd0 hd t θ0 hcentre hR hR1 hα hα1 (a • f)
  · exact (halfBoundaryExteriorResidual_spec hd0 hd t θ0 hcentre hR hR1 hα hα1 (a • f)).1
  · exact halfExteriorResidualReadings_smul hd0 hd t θ0 hR hα hα1 a f (S f)
      (halfBoundaryExteriorResidual_spec hd0 hd t θ0 hcentre hR hR1 hα hα1 f).1

theorem halfBoundaryExteriorResidual_norm_le (f : CircleMeanZeroC2Jet α) :
    ‖S f‖≤((5*(holeGlobalMetricResidualConstant α*R/R^2))/R^(α : ℝ))*‖f‖ := by
  have h := norm_source_le_of_scaled_bound hR le_rfl hR1 (S f)
    (halfBoundaryExteriorResidual_spec hd0 hd t θ0 hcentre hR hR1 hα hα1 f).2
  exact h.trans_eq (by ring)

def halfBoundaryExteriorResidualLinearMap : CircleMeanZeroC2Jet α →ₗ[ℝ] Source (halfClosedExterior R) α where
  toFun := S
  map_add' := halfBoundaryExteriorResidual_add hd0 hd t θ0 hcentre hR hR1 hα hα1
  map_smul' := halfBoundaryExteriorResidual_smul hd0 hd t θ0 hcentre hR hR1 hα hα1

def halfBoundaryExteriorResidualCLM : CircleMeanZeroC2Jet α →L[ℝ] Source (halfClosedExterior R) α :=
  (halfBoundaryExteriorResidualLinearMap hd0 hd t θ0 hcentre hR hR1 hα hα1).mkContinuous
    ((5*(holeGlobalMetricResidualConstant α*R/R^2))/R^(α : ℝ))
    (halfBoundaryExteriorResidual_norm_le hd0 hd t θ0 hcentre hR hR1 hα hα1)


end
end Steklov.Realization.Analytic
