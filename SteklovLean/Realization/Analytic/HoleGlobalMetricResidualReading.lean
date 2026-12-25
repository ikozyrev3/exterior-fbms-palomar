module

public import SteklovLean.Realization.Analytic.HoleGlobalMetricNormalizedResidual

@[expose] public section

/-! Exact native value of the metric-normalized physical residual. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck MeasureTheory Set
local instance localInstance_a7a9ef83_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem holeGlobalMetricNormalizedResidualSource_native {d R s : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (t : Ici (filledDoublingA d)) (θ0 : ℝ) (hR : 0<R) (hs : R≤s) (hs1 : s≤1)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0)
    (x : Icc (1 : ℝ) 2) (θ : ℝ) (hp : R<s*x.val)
    (hend : filledDoublingA d≤holeDyadicProfileMap t.val (s/filledDoublingScale d t.val) (x,(θ : AddCircle (2*Real.pi)))) :
    values (holeGlobalMetricNormalizedResidualSource hd0 hd t hR hs hs1 hα hα1 f hf)
      (holePhysicalAnnulusHomeomorph (hR.trans_le hs) (x,(θ : AddCircle (2*Real.pi))))=
      s^2*filledDoublingNativeGlobalConjugatedJacobi hd0 hd
        (fun q => holeCartesianFixedCutoffValue R f.val.1
          (filledDoublingCentreCoordinates (filledDoublingScale d t.val) (t.val,θ0) q))
        (filledDoublingCentreCover (filledDoublingScale d t.val) (t.val,θ0) (realPolarPoint (s*x.val) θ)) := by
  rw [holeGlobalMetricNormalizedResidualSource,sourceProduct_values,holePhysicalSource_values,
    filledDoublingCentreInverseMetricSource_values,holeGlobalPhysicalCutoffResidualSource_native hd0 hd t θ0 hR hs hα hα1 f hf x θ hp hend]
  let p := filledDoublingCentreCover (filledDoublingScale d t.val) (t.val,θ0) (realPolarPoint (s*x.val) θ)
  have he : holeDyadicProfileMap t.val (s/filledDoublingScale d t.val) (x,(θ : AddCircle (2*Real.pi)))=p.1 := by
    change t.val+(s/filledDoublingScale d t.val)*(x.val*circleCosine (2*Real.pi) 1 (θ : AddCircle (2*Real.pi)))=
      t.val+(s*x.val*Real.cos θ)/filledDoublingScale d t.val
    rw [circleFirstCosine_real]
    ring
  rw [he]
  let j := filledDoublingNativeGlobalConjugatedJacobi hd0 hd
    (fun q => holeCartesianFixedCutoffValue R f.val.1
      (filledDoublingCentreCoordinates (filledDoublingScale d t.val) (t.val,θ0) q)) p
  change filledDoublingCentreInverseMetricProfile d t.val p.1*
    (s^2*((filledDoublingScale d p.1/filledDoublingScale d t.val)^2*j))=s^2*j
  calc
    _ = s^2*(filledDoublingCentreInverseMetricProfile d t.val p.1*
      (filledDoublingScale d p.1/filledDoublingScale d t.val)^2)*j := by ring
    _ = _ := by rw [filledDoublingCentreInverseMetricProfile_cancel hd0 hd]; ring

end Steklov.Realization.Analytic
