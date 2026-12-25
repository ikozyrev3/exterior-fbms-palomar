module

public import SteklovLean.Realization.Analytic.HalfBoundaryCorrectionCLM
public import SteklovLean.Realization.Analytic.NativeCorrectionLinearMap
public import SteklovLean.Realization.Analytic.PeriodizedSeedLinearMap

@[expose] public section

/-! The canonical actual half-boundary lift is linear. Its point evaluations
are continuous in the data. This is not a uniform geometric height estimate. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_fe0ca3fb_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩
section
variable {d δ R : ℝ} {α : ℝ≥0} (hd0 : FilledPole d) (hd : d≤1/2)
    (t : Ici (filledDoublingA d)) (θ0 : ℝ) (hcentre : t.val=filledDoublingA d)
    (hR : 0<R) (hR1 : R≤1) (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (hδ : 0<δ) (hδ1 : δ<1)

local notation "Z" => halfBoundaryCorrectionCLM hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1

def halfBoundaryLiftEvalCLM (p : FilledCylinder (filledDoublingA d)) :
    CircleMeanZeroC2Jet α →L[ℝ] ℝ :=
  (filledPhysicalQuotientSeedEvalCLM hd0.le hd t θ0 R p).comp (circleMeanZeroC2Submodule α).subtypeL-
    (filledNativeQuotientCorrectionEvalCLM hd hα1.le hδ.le hδ1.le p).comp (Z)

def halfBoundaryLiftLinearMap : CircleMeanZeroC2Jet α →ₗ[ℝ]
    (FilledCylinder (filledDoublingA d)→ℝ) where
  toFun f p := halfBoundaryLiftEvalCLM hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 p f
  map_add' f g := by funext p; exact map_add _ f g
  map_smul' c f := by funext p; exact map_smul _ c f


def halfBoundaryLiftValue (f : CircleMeanZeroC2Jet α) : (ℝ×ℝ)→ℝ :=
  filledPeriodizedHomogeneousSeed hd hα1.le hδ.le hδ1.le t θ0 R f.val (Z f).1 (Z f).2

theorem halfBoundaryLiftLinearMap_real (f : CircleMeanZeroC2Jet α)
    (s : Ici (filledDoublingA d)) (θ : ℝ) :
    halfBoundaryLiftLinearMap hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f
      (s,(θ : AddCircle (2*Real.pi)))=
    halfBoundaryLiftValue hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f (s.val,θ) :=
  filledHomogeneousQuotient_real hd0.le hd hα1.le hδ.le hδ1.le t s θ0 R θ f.val (Z f).1 (Z f).2

theorem halfBoundaryLiftValue_homogeneous (f : CircleMeanZeroC2Jet α)
    (s : Ici (filledDoublingA d)) (θ : ℝ) (hs : filledDoublingA d<s.val)
    (hout : ∀ n : ℤ, R<‖(⟨filledDoublingScale d t.val*(s.val-t.val),
      filledDoublingScale d t.val*(θ-θ0)⟩ : ℂ)+
      (((n : ℝ)*(2*Real.pi*filledDoublingScale d t.val) : ℝ) : ℂ)*Complex.I‖) :
    ContDiffAt ℝ 2 (halfBoundaryLiftValue hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f) (s.val,θ) ∧
    filledDoublingNativeGlobalConjugatedJacobi hd0.le hd
      (halfBoundaryLiftValue hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f) (s.val,θ)=0 := by
  let q := halfBoundaryCompactResidualCLM hd0 hd t θ0 hcentre hR hR1 hα hα1 f
  have hnative : ∀ z∈filledDoublingComplexEndDomain d (filledDoublingScale d t.val) (t.val,θ0),
      R<‖z‖ → values q.val z=holeGlobalResidualPointValue hd0.le hd t θ0 R f.val z :=
    (halfBoundaryResidualCLM_spec hd0.le hd t θ0 hcentre hR hR1 hα hα1 f).2.1
  obtain ⟨hseed,hJseed⟩ := filledPhysicalPeriodizedSeed_native_residual hd0.le hd t s θ0 θ hR
    f.val q.val q.property hnative hout
  have hC := contDiffAt_filledNativeOmegaCorrection hd0.le hd hα1.le hδ.le hδ1.le
    (Z f).1 (Z f).2 (s.val,θ) hs
  have hP := (halfBoundaryCorrectionCLM_spec hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f).1
  have hJ := filledNativeOmegaCorrection_native hd0.le hd hα1.le hδ.le hδ1.le
    (Z f).1 (Z f).2 (filledPhysicalPeriodizedForcing t θ0 q.val) hP (s.val,θ) hs
  have hr : halfLineRetraction (filledDoublingA d) s.val=s := Subtype.ext (halfLineRetraction_eq s.property)
  rw [hr] at hJ
  exact ⟨hseed.sub hC,nativeGlobalJacobi_sub_homogeneous hd0.le hd (s.val,θ)
    hseed hC (hJseed.trans hJ.symm)⟩

def halfDataLiftLinearMap : HalfMeanZeroC2Jet α →ₗ[ℝ]
    (FilledCylinder (filledDoublingA d)→ℝ) :=
  (halfBoundaryLiftLinearMap hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1).comp
    (halfMeanZeroC2ExtensionCLM α).toLinearMap

end
end Steklov.Realization.Analytic
