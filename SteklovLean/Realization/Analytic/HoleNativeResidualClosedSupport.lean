module

public import SteklovLean.Realization.Analytic.HoleResidualClosedSupport

@[expose] public section

/-! The actual native global conjugated residual vanishes outside the
closed cutoff ball, not merely an abstract extension of its values. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory
local instance localInstance_9578041a_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem holeGlobalResidualPointValue_zero_on_annulus {d R s : ℝ}
    (hd0 : FilledRange d) (hd : d≤1/2) (t : Ici (filledDoublingA d)) (θ0 : ℝ)
    (hR : 0<R) (hR1 : R≤1) (hs : R≤s)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (f : CircleC2Jet α) (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0)
    (z : HolePhysicalAnnulus s) (hz : 2≤‖z.val‖)
    (hend : filledDoublingA d≤(filledDoublingCentreCover (filledDoublingScale d t.val) (t.val,θ0)
      (Complex.equivRealProdCLM z.val)).1) :
    holeGlobalResidualPointValue hd0 hd t θ0 R f z.val=0 := by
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
  have hr : 2≤s*x.val := by
    change 2≤‖holePolarPoint s x.val (θ : AddCircle (2*Real.pi))‖ at hz
    rw [holePolarPoint_norm (hR.trans_le hs).le (by linarith [x.property.1])] at hz
    exact hz
  have he : filledDoublingA d≤holeDyadicProfileMap t.val (s/filledDoublingScale d t.val)
      (x,(θ : AddCircle (2*Real.pi))) := by
    rw [hc] at hend
    change filledDoublingA d≤t.val+(s*x.val*Real.cos θ)/filledDoublingScale d t.val at hend
    change filledDoublingA d≤t.val+(s/filledDoublingScale d t.val)*
      (x.val*circleCosine (2*Real.pi) 1 (θ : AddCircle (2*Real.pi)))
    rw [circleFirstCosine_real]
    convert hend using 1 <;> ring
  have hn := holePhysicalNormalizedFullCutoffResidualSource_global_native hd0 hd t θ0 hR hs
    hα hα1 f hf x θ (by linarith : R<s*x.val) he
  have hz0 := holePhysicalNormalizedFullCutoffResidualSource_zero_closed_exterior hR hs hα hα1 f hf
    (filledDoublingGlobalCentreRadialDriftSource hd0 hd t (hR.trans_le hs).le hα1.le)
    (filledDoublingGlobalCentreAngularDriftSource hd0 hd t (hR.trans_le hs).le hα1.le)
    (filledDoublingGlobalCentrePotentialSource hd0 hd t (hR.trans_le hs).le hα1.le)
    (holePhysicalAnnulusHomeomorph (hR.trans_le hs) (x,(θ : AddCircle (2*Real.pi)))) hz
  have hp0 := (mul_eq_zero.mp (hn.symm.trans hz0)).resolve_left (pow_ne_zero 2 (hR.trans_le hs).ne')
  unfold filledDoublingCentreNativeGlobalPhysicalOperator at hp0
  have hk := filledDoublingScale_pos hd0 hd t.property
  have hkpoint := filledDoublingScale_pos_all hd0 hd
    (filledDoublingCentreCover (filledDoublingScale d t.val) (t.val,θ0) (realPolarPoint (s*x.val) θ)).1
  have hn0 := (mul_eq_zero.mp hp0).resolve_left (pow_ne_zero 2 (div_pos hkpoint hk).ne')
  unfold holeGlobalResidualPointValue
  rw [hc]
  exact hn0

theorem holeGlobalResidualPointValue_zero_closed_exterior {d R : ℝ}
    (hd0 : FilledRange d) (hd : d≤1/2) (t : Ici (filledDoublingA d)) (θ0 : ℝ)
    (hR : 0<R) (hR1 : R≤1) {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (f : CircleC2Jet α) (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0)
    (z : ℂ) (hz : 2≤‖z‖)
    (hend : filledDoublingA d≤(filledDoublingCentreCover (filledDoublingScale d t.val) (t.val,θ0)
      (Complex.equivRealProdCLM z)).1) :
    holeGlobalResidualPointValue hd0 hd t θ0 R f z=0 := by
  have hs0 : 0<‖z‖ := by linarith
  let za : HolePhysicalAnnulus ‖z‖ := ⟨z,by
    change z∈Set.range (holePolarMap ‖z‖)
    rw [holePhysicalAnnulus_eq hs0]
    exact ⟨le_rfl,by linarith⟩⟩
  exact holeGlobalResidualPointValue_zero_on_annulus hd0 hd t θ0 hR hR1 (by linarith : R≤‖z‖)
    hα hα1 f hf za hz hend

end Steklov.Realization.Analytic
