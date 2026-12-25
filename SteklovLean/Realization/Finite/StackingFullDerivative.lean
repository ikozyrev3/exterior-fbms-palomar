module

public import SteklovLean.Realization.Finite.StackingFullLimit

@[expose] public section

noncomputable section
open scoped ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- The actual geometric constant is smooth in every phase coordinate. -/
theorem stackingHeightLimitConstant_contDiffAt (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (rho : ℕ → ℝ)
    (x : StackingFinitePhases n m) (delta : ℝ) (hdelta : 0 < delta)
    (hsep : stackingPhaseMetricSeparated n m v x delta) :
    ContDiffAt ℝ ∞ (stackingHeightLimitConstant n m v rho) x := by
  have he : stackingHeightLimitConstant n m v rho =
      (fun z : StackingFinitePhases n m => stackingNormalizedHeightRows n m v rho (0,(z,0))) := by
    funext z
    rw [stackingNormalizedHeightRows_zero]
    simp only [map_zero,zero_add]
  rw [he]
  have hc : ContDiff ℝ ∞ (fun z : StackingFinitePhases n m =>
      ((0 : ℝ),(z,(0 : StackingHeightVariables n m)))) :=
    contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)
  exact (stackingNormalizedHeightRows_contDiffAt_of_metricSeparated n m v rho
    (0,(x,0)) delta hdelta hsep).comp x hc.contDiffAt

/-- Exact full derivative in all source phase/radial/zero-mean waist unknowns.
The mixed block is the derivative of the actual geometric constant. -/
theorem stackingFullMatchingMap_zero_hasFDerivAt (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle)
    (hv : v 0 = stackingFirstPolygon (n 0+1)) (q : ℝ)
    (f x : StackingFinitePhases n m) (Y : StackingHeightVariables n m)
    (delta : ℝ) (hdelta : 0 < delta) (hsep : stackingPhaseMetricSeparated n m v x delta)
    (e : StackingFinitePhases n m ≃L[ℝ] StackingFinitePhases n m)
    (he : HasFDerivAt (fun z => stackingFiniteRatioForce n m v (q,z))
      e.toContinuousLinearMap x) :
    HasFDerivAt (fun p : StackingFinitePhases n m × StackingHeightVariables n m =>
      stackingFullMatchingMap n m v q f (0,p))
      (stackingFullTriangularEquiv n m e
        (fderiv ℝ (stackingHeightLimitConstant n m v (fun r => q^(r-1))) x)).toContinuousLinearMap
      (x,Y) := by
  let B := fderiv ℝ (stackingHeightLimitConstant n m v (fun r => q^(r-1))) x
  have hB : HasFDerivAt (stackingHeightLimitConstant n m v (fun r => q^(r-1))) B x :=
    ((stackingHeightLimitConstant_contDiffAt n m v _ x delta hdelta hsep).differentiableAt
      (by simp)).hasFDerivAt
  have hfst : HasFDerivAt (fun p : StackingFinitePhases n m × StackingHeightVariables n m => p.1)
      (ContinuousLinearMap.fst ℝ (StackingFinitePhases n m) (StackingHeightVariables n m)) (x,Y) :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun p : StackingFinitePhases n m × StackingHeightVariables n m => p.2)
      (ContinuousLinearMap.snd ℝ (StackingFinitePhases n m) (StackingHeightVariables n m)) (x,Y) :=
    hasFDerivAt_snd
  have hf := (he.sub_const (stackingFiniteScaledForcing n m (q,f))).comp (x,Y) hfst
  have hh := ((stackingFiniteHeightEquiv n m).toContinuousLinearMap.hasFDerivAt.comp (x,Y)
    hsnd).add (hB.comp (x,Y) hfst)
  have h := hf.prodMk hh
  have heq : (fun p : StackingFinitePhases n m × StackingHeightVariables n m =>
      stackingFullMatchingMap n m v q f (0,p)) =
      (fun p => (stackingFiniteRatioForce n m v (q,p.1)-stackingFiniteScaledForcing n m (q,f),
        stackingFiniteHeightEquiv n m p.2 + stackingHeightLimitConstant n m v (fun r => q^(r-1)) p.1)) := by
    funext p
    exact stackingFullMatchingMap_zero_parameter n m v hv q f p.1 p.2
  rw [heq]
  convert! h using 1


end SteklovLean.Realization.Finite
