module

public import SteklovLean.Realization.Analytic.FilledDoublingGlobalCentreNativePolarOperator
public import SteklovLean.Realization.Analytic.HolePhysicalFullCutoffResidual
public import SteklovLean.Realization.Analytic.HolePoissonCartesianC2
public import SteklovLean.Realization.Analytic.HolePolarOperatorGerm

@[expose] public section

/-! The actual Cartesian Poisson cutoff has the already bounded full physical
residual for the native global article-conjugated Jacobi operator on admissible end points. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck MeasureTheory Set
local instance localInstance_e53e2399_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem holePhysicalNormalizedFullCutoffResidualSource_global_native
    {d R s : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (t : Ici (filledDoublingA d)) (θ0 : ℝ) (hR : 0<R) (hs : R≤s)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0)
    (x : Icc (1 : ℝ) 2) (θ : ℝ) (hp : R<s*x.val)
    (hend : filledDoublingA d≤holeDyadicProfileMap t.val (s/filledDoublingScale d t.val) (x,(θ : AddCircle (2*Real.pi)))) :
    values (holePhysicalNormalizedFullCutoffResidualSource hR hs hα hα1 f hf
      (filledDoublingGlobalCentreRadialDriftSource hd0 hd t (hR.trans_le hs).le hα1.le)
      (filledDoublingGlobalCentreAngularDriftSource hd0 hd t (hR.trans_le hs).le hα1.le)
      (filledDoublingGlobalCentrePotentialSource hd0 hd t (hR.trans_le hs).le hα1.le))
      (holePhysicalAnnulusHomeomorph (hR.trans_le hs) (x,(θ : AddCircle (2*Real.pi))))=
      s^2*filledDoublingCentreNativeGlobalPhysicalOperator (k := filledDoublingScale d t.val)
        hd0 hd (t.val,θ0) (holeCartesianFixedCutoffValue R f.val.1)
        (realPolarPoint (s*x.val) θ) := by
  rw [holePhysicalNormalizedFullCutoffResidualSource_operator hR hs hα hα1 f hf _ _ _ x θ hp]
  rw [filledDoublingCentreNativeGlobalPhysicalOperator_polar hd0 hd t θ0 (hR.trans_le hs)
    hα1.le x θ (contDiffAt_holeCartesianFixedCutoffValue hR hp f θ) hend]
  unfold holeCartesianFixedCutoffValue
  rw [holePolarOperatorValue_reconstruction _ _ _ _ (hR.trans hp)]

end Steklov.Realization.Analytic
