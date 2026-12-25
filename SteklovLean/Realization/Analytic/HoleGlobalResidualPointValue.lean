module

public import SteklovLean.Realization.Analytic.HoleGlobalMetricResidualReading
public import SteklovLean.Realization.Analytic.HolePhysicalAnnulusGeometry

@[expose] public section

/-! A single actual exterior residual value, independent of dyadic scale. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck MeasureTheory Set
local instance localInstance_019afaf1_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def holeGlobalResidualPointValue {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (t : Ici (filledDoublingA d)) (θ0 R : ℝ) {α : ℝ≥0} (f : CircleC2Jet α) (z : ℂ) : ℝ :=
  filledDoublingNativeGlobalConjugatedJacobi hd0 hd
    (fun p => holeCartesianFixedCutoffValue R f.val.1
      (filledDoublingCentreCoordinates (filledDoublingScale d t.val) (t.val,θ0) p))
    (filledDoublingCentreCover (filledDoublingScale d t.val) (t.val,θ0) (Complex.equivRealProdCLM z))

theorem holeGlobalMetricNormalizedResidualSource_point {d R s : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (t : Ici (filledDoublingA d)) (θ0 : ℝ) (hR : 0<R) (hs : R≤s) (hs1 : s≤1)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0) (z : HolePhysicalAnnulus s)
    (hp : R<‖z.val‖)
    (hend : filledDoublingA d≤(filledDoublingCentreCover (filledDoublingScale d t.val) (t.val,θ0)
      (Complex.equivRealProdCLM z.val)).1) :
    values (holeGlobalMetricNormalizedResidualSource hd0 hd t hR hs hs1 hα hα1 f hf) z=
      s^2*holeGlobalResidualPointValue hd0 hd t θ0 R f z.val := by
  obtain ⟨p,rfl⟩ := (holePhysicalAnnulusHomeomorph (hR.trans_le hs)).surjective z
  rcases p with ⟨x,φ⟩
  obtain ⟨θ,rfl⟩ := QuotientAddGroup.mk_surjective φ
  have hc : Complex.equivRealProdCLM
      (holePhysicalAnnulusHomeomorph (hR.trans_le hs) (x,(θ : AddCircle (2*Real.pi)))).val=
      realPolarPoint (s*x.val) θ := by
    change (s*x.val*circleCosine (2*Real.pi) 1 (θ : AddCircle (2*Real.pi)),
      s*x.val*circleSine (2*Real.pi) 1 (θ : AddCircle (2*Real.pi)))=realPolarPoint (s*x.val) θ
    rw [circleFirstCosine_real,circleFirstSine_real]
    rfl
  have hr : R<s*x.val := by
    change R<‖holePolarPoint s x.val (θ : AddCircle (2*Real.pi))‖ at hp
    rw [holePolarPoint_norm (hR.trans_le hs).le (by linarith [x.property.1])] at hp
    exact hp
  have he : filledDoublingA d≤holeDyadicProfileMap t.val (s/filledDoublingScale d t.val)
      (x,(θ : AddCircle (2*Real.pi))) := by
    rw [hc] at hend
    change filledDoublingA d≤t.val+(s*x.val*Real.cos θ)/filledDoublingScale d t.val at hend
    change filledDoublingA d≤t.val+(s/filledDoublingScale d t.val)*
      (x.val*circleCosine (2*Real.pi) 1 (θ : AddCircle (2*Real.pi)))
    rw [circleFirstCosine_real]
    convert hend using 1 <;> ring
  rw [holeGlobalMetricNormalizedResidualSource_native hd0 hd t θ0 hR hs hs1 hα hα1 f hf x θ hr he]
  unfold holeGlobalResidualPointValue
  rw [hc]

end Steklov.Realization.Analytic
