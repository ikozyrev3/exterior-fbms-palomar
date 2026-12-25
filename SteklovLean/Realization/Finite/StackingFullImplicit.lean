module

public import SteklovLean.Realization.Finite.StackingWeightedForce

@[expose] public section

noncomputable section
open scoped ContDiff Topology
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Parameter ordering for Mathlib: external (d, original forces), then all unknowns. -/
def stackingFullImplicitMap (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (q : ℝ)
    (t : (ℝ × StackingFinitePhases n m) × (StackingFinitePhases n m × StackingHeightVariables n m)) :=
  stackingFullMatchingMap n m v q t.1.2 (t.1.1,t.2)

theorem stackingFullImplicitMap_contDiffAt (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (q : ℝ)
    (x : StackingFinitePhases n m) (Y : StackingHeightVariables n m)
    (delta : ℝ) (hdelta : 0 < delta) (hsep : stackingPhaseMetricSeparated n m v x delta) :
    ContDiffAt ℝ ∞ (stackingFullImplicitMap n m v q) ((0,0),(x,Y)) := by
  have hc : ContDiff ℝ ∞ (fun t : (ℝ × StackingFinitePhases n m) ×
      (StackingFinitePhases n m × StackingHeightVariables n m) => (t.1.2,(t.1.1,t.2))) := by
    fun_prop
  exact (stackingFullMatchingMap_joint_contDiffAt n m v q (0,(0,(x,Y)))
    delta hdelta hsep).comp ((0,0),(x,Y)) hc.contDiffAt

/-- Mathlib's actual IFT gives simultaneous phase and height solutions,
smooth jointly in d and ORIGINAL forces, through an actual nondegenerate zero. -/
theorem stackingFullMatchingMap_exists_implicit (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (q : ℝ)
    (x : StackingFinitePhases n m) (Y : StackingHeightVariables n m)
    (delta : ℝ) (hdelta : 0 < delta) (hsep : stackingPhaseMetricSeparated n m v x delta)
    (hzero : stackingFullMatchingMap n m v q 0 (0,(x,Y)) = 0)
    (E : (StackingFinitePhases n m × StackingHeightVariables n m) ≃L[ℝ]
      (StackingFinitePhases n m × ((i : Fin (m+1)) → Fin (n i.val+1) → ℝ)))
    (hE : HasFDerivAt (fun p => stackingFullMatchingMap n m v q 0 (0,p))
      E.toContinuousLinearMap (x,Y)) :
    ∃ psi : (ℝ × StackingFinitePhases n m) → (StackingFinitePhases n m × StackingHeightVariables n m),
      psi 0 = (x,Y) ∧ ContDiffAt ℝ ∞ psi 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ × StackingFinitePhases n m),
        stackingFullMatchingMap n m v q t.2 (t.1,psi t) = 0 := by
  let G := stackingFullImplicitMap n m v q
  let a : ℝ × StackingFinitePhases n m := 0
  let b := (x,Y)
  have cdf : ContDiffAt ℝ ∞ G (a,b) := stackingFullImplicitMap_contDiffAt n m v q x Y delta hdelta hsep
  have hd := (cdf.differentiableAt (by simp)).hasFDerivAt
  have hp : HasFDerivAt (fun p => G (a,p))
      ((fderiv ℝ G (a,b)).comp
        (ContinuousLinearMap.inr ℝ (ℝ × StackingFinitePhases n m)
          (StackingFinitePhases n m × StackingHeightVariables n m))) b := by
    have hin : HasFDerivAt (fun p : StackingFinitePhases n m × StackingHeightVariables n m => (a,p))
        (ContinuousLinearMap.inr ℝ (ℝ × StackingFinitePhases n m)
          (StackingFinitePhases n m × StackingHeightVariables n m)) b := by
      exact (hasFDerivAt_const a b).prodMk (hasFDerivAt_id b)
    exact hd.comp b hin
  have hEq := hp.unique hE
  have inv : ((fderiv ℝ G (a,b)).comp
      (ContinuousLinearMap.inr ℝ (ℝ × StackingFinitePhases n m)
        (StackingFinitePhases n m × StackingHeightVariables n m))).IsInvertible := by
    rw [hEq]
    exact ContinuousLinearMap.isInvertible_equiv
  let psi := cdf.implicitFunction (by simp) inv
  refine ⟨psi,cdf.implicitFunction_apply_self (by simp) inv,
    cdf.contDiffAt_implicitFunction (by simp) inv,?_⟩
  have hh := cdf.eventually_apply_implicitFunction (by simp) inv
  change ∀ᶠ t in 𝓝 (0 : ℝ × StackingFinitePhases n m),
    stackingFullMatchingMap n m v q t.2 (t.1,psi t) =
      stackingFullMatchingMap n m v q 0 (0,(x,Y)) at hh
  simpa only [hzero] using hh


end SteklovLean.Realization.Finite
