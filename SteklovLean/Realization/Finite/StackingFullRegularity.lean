module

public import SteklovLean.Realization.Finite.StackingFullImplicit

@[expose] public section

noncomputable section
open scoped ContDiff Topology
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Actual full-map smoothness at ANY separated physical chart point. -/
theorem stackingFullImplicitMap_contDiffAt_separated (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (q : ℝ)
    (t : (ℝ × StackingFinitePhases n m) × (StackingFinitePhases n m × StackingHeightVariables n m))
    (delta : ℝ) (hd : 0 < delta) (hsep : stackingPhaseMetricSeparated n m v t.2.1 delta) :
    ContDiffAt ℝ ∞ (stackingFullImplicitMap n m v q) t := by
  have hc : ContDiff ℝ ∞ (fun t : (ℝ × StackingFinitePhases n m) ×
      (StackingFinitePhases n m × StackingHeightVariables n m) => (t.1.2,(t.1.1,t.2))) := by
    fun_prop
  exact (stackingFullMatchingMap_joint_contDiffAt n m v q (t.1.2,(t.1.1,t.2))
    delta hd hsep).comp t hc.contDiffAt

/-- The actual FULL inverse derivative persists at nearby chart points. -/
theorem stackingFullImplicitMap_eventually_nondegenerate (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (q : ℝ)
    (x : StackingFinitePhases n m) (Y : StackingHeightVariables n m)
    (delta : ℝ) (hd : 0 < delta) (hsep : stackingPhaseMetricSeparated n m v x delta)
    (E : (StackingFinitePhases n m × StackingHeightVariables n m) ≃L[ℝ]
      (StackingFinitePhases n m × ((i : Fin (m+1)) → Fin (n i.val+1) → ℝ)))
    (hE : HasFDerivAt (fun p => stackingFullMatchingMap n m v q 0 (0,p)) E.toContinuousLinearMap (x,Y)) :
    ∀ᶠ t in 𝓝 ((0 : ℝ × StackingFinitePhases n m),(x,Y)),
      ∃ e : (StackingFinitePhases n m × StackingHeightVariables n m) ≃L[ℝ]
        (StackingFinitePhases n m × ((i : Fin (m+1)) → Fin (n i.val+1) → ℝ)),
        HasFDerivAt (fun p => stackingFullImplicitMap n m v q (t.1,p)) e.toContinuousLinearMap t.2 := by
  let G := stackingFullImplicitMap n m v q
  let b := ((0 : ℝ × StackingFinitePhases n m),(x,Y))
  let I := ContinuousLinearMap.inr ℝ (ℝ × StackingFinitePhases n m)
    (StackingFinitePhases n m × StackingHeightVariables n m)
  let D (t : (ℝ × StackingFinitePhases n m) × (StackingFinitePhases n m × StackingHeightVariables n m)) :=
    (fderiv ℝ G t).comp I
  have cdf : ContDiffAt ℝ ∞ G b := stackingFullImplicitMap_contDiffAt n m v q x Y delta hd hsep
  have hc : ContinuousAt D b := (cdf.continuousAt_fderiv (by simp)).clm_comp continuousAt_const
  have hp : HasFDerivAt (fun p => G (b.1,p)) (D b) b.2 := by
    have hin : HasFDerivAt (fun p : StackingFinitePhases n m × StackingHeightVariables n m => (b.1,p)) I b.2 :=
      (hasFDerivAt_const b.1 b.2).prodMk (hasFDerivAt_id b.2)
    exact (cdf.differentiableAt (by simp)).hasFDerivAt.comp b.2 hin
  have heq : D b = E.toContinuousLinearMap := hp.unique hE
  have hnb : ∀ᶠ L in 𝓝 (D b), L.IsInvertible := by
    rw [heq]
    exact E.nhds
  have hi := hc.eventually hnb
  have hc1 : ContDiffAt ℝ 1 G b := cdf.of_le (by simp)
  filter_upwards [hc1.eventually (by simp),hi] with t ht hinv
  obtain ⟨e,he⟩ := hinv
  refine ⟨e,?_⟩
  have hin : HasFDerivAt (fun p : StackingFinitePhases n m × StackingHeightVariables n m => (t.1,p)) I t.2 :=
    (hasFDerivAt_const t.1 t.2).prodMk (hasFDerivAt_id t.2)
  exact ((ht.differentiableAt (by norm_num)).hasFDerivAt.comp t.2 hin).congr_fderiv he.symm

/-- At any nearby nondegenerate solution, local uniqueness upgrades a
continuous solution to C-infinity for the actual geometric matching map. -/
theorem stackingFullImplicit_solution_contDiffAt (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (q : ℝ)
    (psi : (ℝ × StackingFinitePhases n m) → (StackingFinitePhases n m × StackingHeightVariables n m))
    (a : ℝ × StackingFinitePhases n m) (hc : ContinuousAt psi a)
    (delta : ℝ) (hd : 0 < delta) (hsep : stackingPhaseMetricSeparated n m v (psi a).1 delta)
    (hzero : stackingFullImplicitMap n m v q (a,psi a) = 0)
    (hsol : ∀ᶠ t in 𝓝 a, stackingFullImplicitMap n m v q (t,psi t) = 0)
    (E : (StackingFinitePhases n m × StackingHeightVariables n m) ≃L[ℝ]
      (StackingFinitePhases n m × ((i : Fin (m+1)) → Fin (n i.val+1) → ℝ)))
    (hE : HasFDerivAt (fun p => stackingFullImplicitMap n m v q (a,p)) E.toContinuousLinearMap (psi a)) :
    ContDiffAt ℝ ∞ psi a := by
  let G := stackingFullImplicitMap n m v q
  let b := (a,psi a)
  let I := ContinuousLinearMap.inr ℝ (ℝ × StackingFinitePhases n m)
    (StackingFinitePhases n m × StackingHeightVariables n m)
  have cdf : ContDiffAt ℝ ∞ G b := stackingFullImplicitMap_contDiffAt_separated n m v q b delta hd hsep
  have hp : HasFDerivAt (fun p => G (a,p)) ((fderiv ℝ G b).comp I) (psi a) := by
    have hin : HasFDerivAt (fun p : StackingFinitePhases n m × StackingHeightVariables n m => (a,p)) I (psi a) :=
      (hasFDerivAt_const a (psi a)).prodMk (hasFDerivAt_id (psi a))
    exact (cdf.differentiableAt (by simp)).hasFDerivAt.comp (psi a) hin
  have heq := hp.unique hE
  have inv : ((fderiv ℝ G b).comp I).IsInvertible := by
    rw [heq]
    exact ContinuousLinearMap.isInvertible_equiv
  let phi := cdf.implicitFunction (by simp) inv
  have huniq := cdf.eventually_apply_eq_iff_implicitFunction (by simp) inv
  have hpair : ContinuousAt (fun t => (t,psi t)) a := continuousAt_id.prodMk hc
  have hevent := hpair.eventually huniq
  have he : psi =ᶠ[𝓝 a] phi := by
    filter_upwards [hevent,hsol] with t ht hz
    exact ((ht.mp (hz.trans hzero.symm))).symm
  exact (cdf.contDiffAt_implicitFunction (by simp) inv).congr_of_eventuallyEq he


end SteklovLean.Realization.Finite
