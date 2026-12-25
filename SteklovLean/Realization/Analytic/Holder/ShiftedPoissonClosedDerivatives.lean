module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonClosedRadial

@[expose] public section

/-! Genuine one-sided radial derivatives after an arbitrary height shift. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
open Set
local instance localInstance_6ab5d093_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

theorem hasDerivWithinAt_logarithmicPoissonValue_closed {α : ℝ≥0} (f : CircleC2Jet α)
    (t : Ici (0 : ℝ)) (θ : AddCircle (2*Real.pi)) :
    HasDerivWithinAt (fun x => logarithmicPoissonValue f.val.1 x θ)
      (halfCylinderPoissonJetRadial f (t,θ)) (Ici (0 : ℝ)) t.val := by
  by_cases ht : t.val=0
  · have he : t=(⟨0,by simp⟩ : Ici (0 : ℝ)) := Subtype.ext ht
    rw [he]
    exact hasDerivWithinAt_logarithmicPoissonValue_boundary f θ
  · have htpos : 0<t.val := lt_of_le_of_ne t.property (Ne.symm ht)
    rw [halfCylinderPoissonJetRadial_eq f t htpos θ]
    exact (hasDerivAt_logarithmicPoissonValue f.val.1 htpos θ).hasDerivWithinAt

theorem hasDerivWithinAt_shiftedPoissonValue {α : ℝ≥0} (f : CircleC2Jet α)
    {a t : ℝ} (ht : a≤t) (θ : AddCircle (2*Real.pi)) :
    HasDerivWithinAt (fun x => logarithmicPoissonValue f.val.1 (x-a) θ)
      (halfCylinderPoissonJetRadial f ((⟨t-a,sub_nonneg.mpr ht⟩ : Ici (0 : ℝ)),θ)) (Ici a) t := by
  have h := (hasDerivWithinAt_logarithmicPoissonValue_closed f
    (⟨t-a,sub_nonneg.mpr ht⟩ : Ici (0 : ℝ)) θ).comp t
    ((hasDerivAt_id t).sub_const a).hasDerivWithinAt
    (by intro x hx; change 0≤x-a; exact sub_nonneg.mpr hx)
  simpa only [Function.comp_def,mul_one] using! h

theorem hasDerivAt_shiftedPoissonRadialPrimitive {α : ℝ≥0} (f : CircleC2Jet α)
    (a t : ℝ) (θ : AddCircle (2*Real.pi)) :
    HasDerivAt (fun x => poissonJetRadialPrimitive f (x-a) θ) (poissonJetSecondCurve f (t-a) θ) t := by
  let L : C(AddCircle (2*Real.pi),ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ θ
  have h := (L.hasFDerivAt.comp_hasDerivAt (t-a) (hasDerivAt_poissonJetRadialPrimitive f (t-a))).comp t
    ((hasDerivAt_id t).sub_const a)
  simpa only [Function.comp_def,mul_one] using! h

end Steklov.Realization.Analytic.Holder
