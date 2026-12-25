module

public import SteklovLean.Realization.Analytic.FilledCylinderRadialBoundary

@[expose] public section

/-! Actual Robin condition of the summed higher Green solution at the lower
end. The weighted boundary coefficient is delta+c; undoing the weight gives c. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Set Holder Neck
local instance localInstance_d3481fe7_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem filledCylinderWeightedModeDerivative_boundary {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hc : 1/2≤c) (hd : d≤1/2) (hδ : 0≤δ) (hδ1 : δ≤1)
    (hw : zeroField a=c) (hcritical : d=1-2*c^2)
    (f : FilledCylinderSource a α) (sine : Bool) (n : ℕ) (hn : 2≤n) :
    filledCylinderWeightedModeDerivative hα c d δ f sine n a=
      (δ+c)*(Real.exp (δ*a)*filledCylinderHigherMode hα c d δ f sine n a) := by
  have hnr : 2≤(n : ℝ) := by exact_mod_cast hn
  have hR := (hasDerivWithinAt_filledHigherPotential_robin hnr hc hd hδ (by linarith)
    (show 0≤2*‖f‖ by positivity) hw hcritical (continuous_filledCylinderModeSource hα δ f sine n)
    (fun t _ => filledCylinderModeSource_decay hα δ f sine n t)).derivWithin (uniqueDiffWithinAt_Ici a)
  change derivWithin (filledCylinderHigherMode hα c d δ f sine n) (Ici a) a=
    c*filledCylinderHigherMode hα c d δ f sine n a at hR
  have hD := (hasDerivWithinAt_filledCylinderHigherMode hα hc hd hδ hδ1 f sine n hn le_rfl).derivWithin
    (uniqueDiffWithinAt_Ici a)
  have heq : filledCylinderHigherModeDerivative hα c d δ f sine n a=
      c*filledCylinderHigherMode hα c d δ f sine n a := by linarith only [hR,hD]
  unfold filledCylinderWeightedModeDerivative
  rw [heq]
  ring

theorem filledCylinderRadialDerivativeTerm_robin {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hc : 1/2≤c) (hd : d≤1/2) (hδ : 0≤δ) (hδ1 : δ≤1)
    (hw : zeroField a=c) (hcritical : d=1-2*c^2)
    (f : FilledCylinderSource a α) (n : ℕ) (θ : AddCircle (2*Real.pi)) :
    filledCylinderRadialDerivativeTerm hα c d δ f n (⟨a,by change a≤a; exact le_rfl⟩,θ)=
      (δ+c)*filledCylinderHigherWeightedTerm hα c d δ f n (⟨a,by change a≤a; exact le_rfl⟩,θ) := by
  unfold filledCylinderRadialDerivativeTerm filledCylinderHigherWeightedTerm
  dsimp only
  rw [filledCylinderWeightedModeDerivative_boundary hα hc hd hδ hδ1 hw hcritical f false (n+2) (by omega),
    filledCylinderWeightedModeDerivative_boundary hα hc hd hδ hδ1 hw hcritical f true (n+2) (by omega)]
  ring

theorem filledCylinderRadialDerivativeSum_robin {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hc : 1/2≤c) (hd : d≤1/2) (hδ : 0≤δ) (hδ1 : δ≤1)
    (hw : zeroField a=c) (hcritical : d=1-2*c^2)
    (f : FilledCylinderSource a α) (θ : AddCircle (2*Real.pi)) :
    filledCylinderRadialDerivativeSum hα c d δ f (⟨a,by change a≤a; exact le_rfl⟩,θ)=
      (δ+c)*filledCylinderHigherWeightedSum hα c d δ f (⟨a,by change a≤a; exact le_rfl⟩,θ) := by
  unfold filledCylinderRadialDerivativeSum filledCylinderHigherWeightedSum
  simp_rw [filledCylinderRadialDerivativeTerm_robin hα hc hd hδ hδ1 hw hcritical f]
  rw [tsum_mul_left]

theorem hasDerivWithinAt_filledCylinderWeightedContinuation_robin {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hc : 1/2≤c) (hd : d≤1/2) (hδ : 0≤δ) (hδ1 : δ≤1)
    (hw : zeroField a=c) (hcritical : d=1-2*c^2)
    (f : FilledCylinderSource a α) (θ : AddCircle (2*Real.pi)) :
    HasDerivWithinAt (filledCylinderWeightedContinuation hα c d δ f θ)
      ((δ+c)*filledCylinderWeightedContinuation hα c d δ f θ a) (Ici a) a := by
  apply (hasDerivWithinAt_filledCylinderWeightedContinuation_boundary hα hc hd hδ hδ1 f θ).congr_deriv
  have he : halfLineRetraction a a=(⟨a,by change a≤a; exact le_rfl⟩ : Ici a) := Subtype.ext (halfLineRetraction_eq le_rfl)
  simpa only [filledCylinderRadialContinuation,filledCylinderWeightedContinuation,he] using
    filledCylinderRadialDerivativeSum_robin hα hc hd hδ hδ1 hw hcritical f θ

theorem hasDerivWithinAt_filledCylinderHigher_unweighted_robin {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hc : 1/2≤c) (hd : d≤1/2) (hδ : 0≤δ) (hδ1 : δ≤1)
    (hw : zeroField a=c) (hcritical : d=1-2*c^2)
    (f : FilledCylinderSource a α) (θ : AddCircle (2*Real.pi)) :
    HasDerivWithinAt (fun t => Real.exp (-δ*t)*filledCylinderWeightedContinuation hα c d δ f θ t)
      (c*(Real.exp (-δ*a)*filledCylinderWeightedContinuation hα c d δ f θ a)) (Ici a) a := by
  have he := ((Real.hasDerivAt_exp (-δ*a)).comp a ((hasDerivAt_id a).const_mul (-δ))).hasDerivWithinAt (s := Ici a)
  apply (he.mul (hasDerivWithinAt_filledCylinderWeightedContinuation_robin hα hc hd hδ hδ1 hw hcritical f θ)).congr_deriv
  simp only [Function.comp_def]
  ring

end Steklov.Realization.Analytic
