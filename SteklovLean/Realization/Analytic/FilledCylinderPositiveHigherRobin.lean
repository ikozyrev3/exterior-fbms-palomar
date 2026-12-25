module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import SteklovLean.Realization.Analytic.FilledCylinderPositiveModeRobin
public import SteklovLean.Realization.Analytic.FilledCylinderPositiveRadialBoundary

@[expose] public section

/-! Genuine candidate regularity and equations for every c>0. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Set Holder Neck
local instance localInstance_0f77dca5_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem filledCylinderRadialDerivativeTerm_robin_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hc : 0<c) (hcritical : d=1-2*c^2) (hδ : 0≤δ) (hδ1 : δ≤1)
    (hw : zeroField a=c)
    (f : FilledCylinderSource a α) (n : ℕ) (θ : AddCircle (2*Real.pi)) :
    filledCylinderRadialDerivativeTerm hα c d δ f n (⟨a,by change a≤a; exact le_rfl⟩,θ)=
      (δ+c)*filledCylinderHigherWeightedTerm hα c d δ f n (⟨a,by change a≤a; exact le_rfl⟩,θ) := by
  unfold filledCylinderRadialDerivativeTerm filledCylinderHigherWeightedTerm
  dsimp only
  rw [filledCylinderWeightedModeDerivative_boundary_positive hα hc hcritical hδ hδ1 hw f false (n+2) (by omega),
    filledCylinderWeightedModeDerivative_boundary_positive hα hc hcritical hδ hδ1 hw f true (n+2) (by omega)]
  ring

theorem filledCylinderRadialDerivativeSum_robin_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hc : 0<c) (hcritical : d=1-2*c^2) (hδ : 0≤δ) (hδ1 : δ≤1)
    (hw : zeroField a=c)
    (f : FilledCylinderSource a α) (θ : AddCircle (2*Real.pi)) :
    filledCylinderRadialDerivativeSum hα c d δ f (⟨a,by change a≤a; exact le_rfl⟩,θ)=
      (δ+c)*filledCylinderHigherWeightedSum hα c d δ f (⟨a,by change a≤a; exact le_rfl⟩,θ) := by
  unfold filledCylinderRadialDerivativeSum filledCylinderHigherWeightedSum
  simp_rw [filledCylinderRadialDerivativeTerm_robin_positive hα hc hcritical hδ hδ1 hw f]
  rw [tsum_mul_left]

theorem hasDerivWithinAt_filledCylinderWeightedContinuation_robin_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hc : 0<c) (hcritical : d=1-2*c^2) (hδ : 0≤δ) (hδ1 : δ≤1)
    (hw : zeroField a=c)
    (f : FilledCylinderSource a α) (θ : AddCircle (2*Real.pi)) :
    HasDerivWithinAt (filledCylinderWeightedContinuation hα c d δ f θ)
      ((δ+c)*filledCylinderWeightedContinuation hα c d δ f θ a) (Ici a) a := by
  apply (hasDerivWithinAt_filledCylinderWeightedContinuation_boundary_positive hα hc hcritical hδ hδ1 f θ).congr_deriv
  have he : halfLineRetraction a a=(⟨a,by change a≤a; exact le_rfl⟩ : Ici a) := Subtype.ext (halfLineRetraction_eq le_rfl)
  simpa only [filledCylinderRadialContinuation,filledCylinderWeightedContinuation,he] using
    filledCylinderRadialDerivativeSum_robin_positive hα hc hcritical hδ hδ1 hw f θ

theorem hasDerivWithinAt_filledCylinderHigher_unweighted_robin_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hc : 0<c) (hcritical : d=1-2*c^2) (hδ : 0≤δ) (hδ1 : δ≤1)
    (hw : zeroField a=c)
    (f : FilledCylinderSource a α) (θ : AddCircle (2*Real.pi)) :
    HasDerivWithinAt (fun t => Real.exp (-δ*t)*filledCylinderWeightedContinuation hα c d δ f θ t)
      (c*(Real.exp (-δ*a)*filledCylinderWeightedContinuation hα c d δ f θ a)) (Ici a) a := by
  have he := ((Real.hasDerivAt_exp (-δ*a)).comp a ((hasDerivAt_id a).const_mul (-δ))).hasDerivWithinAt (s := Ici a)
  apply (he.mul (hasDerivWithinAt_filledCylinderWeightedContinuation_robin_positive hα hc hcritical hδ hδ1 hw f θ)).congr_deriv
  simp only [Function.comp_def]
  ring

end Steklov.Realization.Analytic
