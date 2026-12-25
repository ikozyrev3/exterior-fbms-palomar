module

public import SteklovLean.Realization.Analytic.FilledCylinderFlatAngularHessian
public import SteklovLean.Realization.Analytic.FilledCylinderFlatCorrectionHessian
public import SteklovLean.Realization.Analytic.FilledCylinderFlatMixedHessianSource

@[expose] public section

/-! Actual flat/correction Hessian sums on the closed quotient end, with
uniform original-source norm bounds. Derivative identities are proved
separately from the construction of these genuine Holder carriers. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck
local instance localInstance_a12322aa_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

def filledCylinderInclusion (a : ℝ) : C(FilledCylinder a,GlobalAngularCylinder) :=
  ⟨fun p => (p.1.val,p.2),(continuous_subtype_val.comp continuous_fst).prodMk continuous_snd⟩

theorem lipschitzWith_filledCylinderInclusion (a : ℝ) : LipschitzWith 1 (filledCylinderInclusion a) := by
  apply LipschitzWith.of_dist_le_mul
  intro p z
  simp only [filledCylinderInclusion,ContinuousMap.coe_mk,Prod.dist_eq,Subtype.dist_eq,NNReal.coe_one,one_mul]
  exact le_rfl

section
variable {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α)

def filledCylinderHigherRadialHessianSource : FilledCylinderSource a α :=
  nonexpandingSourcePullback (filledCylinderInclusion a) (lipschitzWith_filledCylinderInclusion a)
    (filledCylinderFlatRadialHessianSource hα hα1 hc hd ha hδ hδ1 f)+
      filledCylinderFlatCorrectionRadialHessianSource hα hα1 hc hd ha hδ hδ1 f

def filledCylinderHigherAngularHessianSource : FilledCylinderSource a α :=
  nonexpandingSourcePullback (filledCylinderInclusion a) (lipschitzWith_filledCylinderInclusion a)
    (filledCylinderFlatAngularHessianSource hα hα1 hc hd ha hδ hδ1 f)+
      filledCylinderFlatCorrectionAngularHessianSource hα hα1 hc hd ha hδ hδ1 f

def filledCylinderHigherMixedHessianSource : FilledCylinderSource a α :=
  nonexpandingSourcePullback (filledCylinderInclusion a) (lipschitzWith_filledCylinderInclusion a)
    (filledCylinderFlatMixedHessianSource hα hα1 hc hd ha hδ hδ1 f)+
      filledCylinderFlatCorrectionMixedHessianSource hα hα1 hc hd ha hδ hδ1 f


end
end Steklov.Realization.Analytic
