module

public import SteklovLean.Realization.Finite.StackingPhaseImplicit

@[expose] public section

noncomputable section
open scoped BigOperators ContDiff Topology
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- The actual full source phase partial varies continuously in ratio
and all phases at the constructed limiting configuration. -/
theorem stackingFiniteRatioForce_phase_continuousAt (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (hinj : ∀ i, Function.Injective (v i))
    (hsep : ∀ i j k, v (i+1) j ≠ v i k) :
    ContinuousAt (fun p : ℝ × StackingFinitePhases n m =>
      (fderiv ℝ (stackingFiniteRatioForce n m v) p).comp
        (ContinuousLinearMap.inr ℝ ℝ (StackingFinitePhases n m))) 0 :=
  ((stackingFiniteRatioForce_contDiffAt n m v hinj hsep).continuousAt_fderiv
    (by simp)).clm_comp continuousAt_const

/-- Actual nondegeneracy persists for ALL nearby ratio/phase parameters.
Both existence of the full derivative and its phase inverse are proved. -/
theorem stackingFiniteRatioForce_eventually_nondegenerate (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (hinj : ∀ i, Function.Injective (v i))
    (hsep : ∀ i j k, v (i+1) j ≠ v i k) :
    ∀ᶠ p in 𝓝 (0 : ℝ × StackingFinitePhases n m),
      ContDiffAt ℝ 1 (stackingFiniteRatioForce n m v) p ∧
      ∃ e : StackingFinitePhases n m ≃L[ℝ] StackingFinitePhases n m,
        HasFDerivAt (fun x => stackingFiniteRatioForce n m v (p.1,x))
          e.toContinuousLinearMap p.2 := by
  let D (p : ℝ × StackingFinitePhases n m) :=
    (fderiv ℝ (stackingFiniteRatioForce n m v) p).comp
      (ContinuousLinearMap.inr ℝ ℝ (StackingFinitePhases n m))
  have hc : ContinuousAt D 0 := stackingFiniteRatioForce_phase_continuousAt n m v hinj hsep
  obtain ⟨e,he⟩ := stackingFiniteRatioForce_phase_isInvertible n m v hinj hsep
  change e.toContinuousLinearMap = D 0 at he
  have hnb : ∀ᶠ L in 𝓝 (D 0), L.IsInvertible := by
    change {L | L.IsInvertible} ∈ 𝓝 (D 0)
    rw [← he]
    exact e.nhds
  have hi : ∀ᶠ p in 𝓝 (0 : ℝ × StackingFinitePhases n m), (D p).IsInvertible :=
    hc.eventually hnb
  have hC1 : ContDiffAt ℝ 1 (stackingFiniteRatioForce n m v) 0 :=
    (stackingFiniteRatioForce_contDiffAt n m v hinj hsep).of_le (by simp)
  filter_upwards [hC1.eventually (by simp),hi] with p hp hinv
  obtain ⟨ep,hep⟩ := hinv
  refine ⟨hp,ep,?_⟩
  have hchart : HasFDerivAt (fun x : StackingFinitePhases n m => (p.1,x))
      (ContinuousLinearMap.inr ℝ ℝ (StackingFinitePhases n m)) p.2 := by
    convert! ((ContinuousLinearMap.inr ℝ ℝ (StackingFinitePhases n m)).hasFDerivAt
      (x := p.2)).const_add (p.1,0) using 1 <;> simp
  have hd := (hp.differentiableAt (by norm_num)).hasFDerivAt
  exact (hd.comp p.2 hchart).congr_fderiv hep.symm

/-- Genuine nondegeneracy persists along any continuous original phase
family through zero, without assuming a derivative or inverse there. -/
theorem stackingFiniteRatioForce_family_nondegenerate {P : Type*} [TopologicalSpace P]
    (z : P) (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (hinj : ∀ i, Function.Injective (v i))
    (hsep : ∀ i j k, v (i+1) j ≠ v i k)
    (q : P → ℝ) (psi : P → StackingFinitePhases n m)
    (hq : ContinuousAt q z) (hc : ContinuousAt psi z) (hq0 : q z=0) (hz : psi z=0) :
    ∀ᶠ p in 𝓝 z, ∃ e : StackingFinitePhases n m ≃L[ℝ] StackingFinitePhases n m,
      HasFDerivAt (fun x => stackingFiniteRatioForce n m v (q p,x))
        e.toContinuousLinearMap (psi p) := by
  have he : (q z,psi z) = (0 : ℝ × StackingFinitePhases n m) := by rw [hq0,hz]; rfl
  have hnear : ∀ᶠ y in 𝓝 (q z,psi z),
      ContDiffAt ℝ 1 (stackingFiniteRatioForce n m v) y ∧
      ∃ e : StackingFinitePhases n m ≃L[ℝ] StackingFinitePhases n m,
        HasFDerivAt (fun x => stackingFiniteRatioForce n m v (y.1,x))
          e.toContinuousLinearMap y.2 := by
    rw [he]
    exact stackingFiniteRatioForce_eventually_nondegenerate n m v hinj hsep
  exact ((hq.prodMk hc).eventually hnear).mono (fun p hp => hp.2)


end SteklovLean.Realization.Finite


