module

public import SteklovLean.Realization.Analytic.FilledNativeOmegaCorrection
public import SteklovLean.Realization.Analytic.FilledPeriodizedSeedResidual

@[expose] public section

/-! The constructed seed minus the constructed filled correction is
actually homogeneous in the punctured interior. Trace estimates remain separate. -/
noncomputable section
open scoped NNReal BoundedContinuousFunction
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory

theorem nativeGlobalJacobi_sub_homogeneous {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    {u v : (ℝ×ℝ)→ℝ} (p : ℝ×ℝ) (hu : ContDiffAt ℝ 2 u p) (hv : ContDiffAt ℝ 2 v p)
    (he : filledDoublingNativeGlobalConjugatedJacobi hd0 hd u p=
      filledDoublingNativeGlobalConjugatedJacobi hd0 hd v p) :
    filledDoublingNativeGlobalConjugatedJacobi hd0 hd (fun x ↦ u x-v x) p=0 := by
  have hs := filledDoublingNativeGlobalConjugatedJacobi_add hd0 hd p (hu.sub hv) hv
  have hfun : (fun x ↦ (u x-v x)+v x)=u := by funext x; ring
  rw [hfun,he] at hs
  linarith

def filledPeriodizedHomogeneousSeed {d δ : ℝ} {α : ℝ≥0}
    (hd : d≤1/2) (hα1 : (α : ℝ)≤1) (hδ : 0≤δ) (hδ1 : δ≤1)
    (t0 : Ici (filledDoublingA d)) (θ0 R : ℝ) (f : CircleC2Jet α)
    (C : ℝ) (U : FilledC2HolderJet (filledDoublingA d) α) (p : ℝ×ℝ) : ℝ :=
  filledPhysicalPeriodizedSeed t0 θ0 R f p-filledNativeOmegaCorrection hd hα1 hδ hδ1 C U p


end Steklov.Realization.Analytic
