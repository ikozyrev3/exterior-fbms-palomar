module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import SteklovLean.Realization.Finite.StackingRatioForce

@[expose] public section

noncomputable section
open scoped BigOperators ContDiff Topology
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Original normalized ratio-force residual with arbitrary normalized
right-hand sides on exactly the source omitted-row coordinates. -/
def stackingFinitePrescribedResidual (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle)
    (p : (ℝ × StackingFinitePhases n m) × StackingFinitePhases n m) :
    StackingFinitePhases n m :=
  stackingFiniteRatioForce n m v (p.1.1,p.2)-p.1.2

theorem stackingFinitePrescribedResidual_contDiffAt (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (hinj : ∀ i, Function.Injective (v i))
    (hsep : ∀ i j k, v (i+1) j ≠ v i k) :
    ContDiffAt ℝ ∞ (stackingFinitePrescribedResidual n m v) 0 := by
  let A : ((ℝ × StackingFinitePhases n m) × StackingFinitePhases n m) →L[ℝ]
      (ℝ × StackingFinitePhases n m) :=
    ((ContinuousLinearMap.fst _ _ _).comp (ContinuousLinearMap.fst _ _ _)).prod
      (ContinuousLinearMap.snd _ _ _)
  let B : ((ℝ × StackingFinitePhases n m) × StackingFinitePhases n m) →L[ℝ]
      StackingFinitePhases n m :=
    (ContinuousLinearMap.snd _ _ _).comp (ContinuousLinearMap.fst _ _ _)
  have hd : ContDiffAt ℝ ∞ (stackingFiniteRatioForce n m v) (A 0) := by
    simpa only [map_zero] using stackingFiniteRatioForce_contDiffAt n m v hinj hsep
  exact (hd.comp 0 A.contDiff.contDiffAt).sub B.contDiff.contDiffAt

theorem stackingFinitePrescribedResidual_phase_isInvertible (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (hinj : ∀ i, Function.Injective (v i))
    (hsep : ∀ i j k, v (i+1) j ≠ v i k) :
    ((fderiv ℝ (stackingFinitePrescribedResidual n m v) 0).comp
      (ContinuousLinearMap.inr ℝ (ℝ × StackingFinitePhases n m) (StackingFinitePhases n m))).IsInvertible := by
  have hd := ((stackingFinitePrescribedResidual_contDiffAt n m v hinj hsep).differentiableAt
    (by simp)).hasFDerivAt
  have hpart : HasFDerivAt (fun x => stackingFiniteRatioForce n m v (0,x))
      ((fderiv ℝ (stackingFinitePrescribedResidual n m v) 0).comp
        (ContinuousLinearMap.inr ℝ (ℝ × StackingFinitePhases n m) (StackingFinitePhases n m))) 0 := by
    convert! hd.comp 0
      (ContinuousLinearMap.inr ℝ (ℝ × StackingFinitePhases n m) (StackingFinitePhases n m)).hasFDerivAt using 1
    funext x
    simp [stackingFinitePrescribedResidual]
  have he := hpart.unique (stackingFiniteRatioForce_phase_hasFDerivAt n m v hsep)
  rw [he]
  exact ContinuousLinearMap.isInvertible_equiv

/-- Actual Mathlib IFT with ratio AND all normalized prescribed forces as
parameters. No prescribed-force solvability is supplied as a hypothesis. -/
theorem stackingFiniteRatioForce_exists_prescribed_phases (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (hinj : ∀ i, Function.Injective (v i))
    (hsep : ∀ i j k, v (i+1) j ≠ v i k)
    (hforce : ∀ i j, (∑ k, deriv (boundaryArticleKernel (4/5))
      (Real.Angle.toReal (v (i+1) j)-Real.Angle.toReal (v i k))) = 0) :
    ∃ psi : (ℝ × StackingFinitePhases n m) → StackingFinitePhases n m,
      psi 0 = 0 ∧ ContDiffAt ℝ ∞ psi 0 ∧
      ∀ᶠ p in 𝓝 (0 : ℝ × StackingFinitePhases n m),
        stackingFiniteRatioForce n m v (p.1,psi p) = p.2 := by
  let cdf := stackingFinitePrescribedResidual_contDiffAt n m v hinj hsep
  let inv := stackingFinitePrescribedResidual_phase_isInvertible n m v hinj hsep
  let psi := cdf.implicitFunction (by simp) inv
  have hzero : stackingFinitePrescribedResidual n m v 0 = 0 := by
    change stackingFiniteRatioForce n m v (0,0)-0 = 0
    rw [sub_zero,stackingFiniteRatioForce_zero_ratio,stackingFiniteForce_zero n m v hforce]
  refine ⟨psi,?_,?_,?_⟩
  · exact cdf.implicitFunction_apply_self (by simp) inv
  · exact cdf.contDiffAt_implicitFunction (by simp) inv
  · have hh := cdf.eventually_apply_implicitFunction (by simp) inv
    change ∀ᶠ p in 𝓝 (0 : ℝ × StackingFinitePhases n m),
      stackingFinitePrescribedResidual n m v (p,psi p) = stackingFinitePrescribedResidual n m v 0 at hh
    filter_upwards [hh] with p hp
    rw [hzero] at hp
    exact sub_eq_zero.mp hp

/-- Projection of omitted-row force data onto the first interface only. -/
def stackingFiniteFirstForcing (n : ℕ → ℕ) (m : ℕ) :
    StackingFinitePhases n m →ₗ[ℝ] StackingFinitePhases n m where
  toFun f := ⟨fun i j => if i=0 then f.val i j else 0, by
    change (if (0 : Fin (m+1))=0 then f.val 0 0 else 0)=0
    have hf : f.val 0 0 = 0 := f.property
    simpa only [ite_true] using hf⟩
  map_add' f g := by
    apply Subtype.ext
    funext i j
    by_cases hi : i=0 <;> simp [hi]
  map_smul' a f := by
    apply Subtype.ext
    funext i j
    by_cases hi : i=0 <;> simp [hi]

/-- Exact source RHS normalization: original prescribed forces have factor
one on interface zero and q on every later interface. -/
def stackingFiniteScaledForcing (n : ℕ → ℕ) (m : ℕ)
    (p : ℝ × StackingFinitePhases n m) : StackingFinitePhases n m :=
  stackingFiniteFirstForcing n m p.2+p.1 • (p.2-stackingFiniteFirstForcing n m p.2)

theorem stackingFiniteScaledForcing_apply (n : ℕ → ℕ) (m : ℕ)
    (p : ℝ × StackingFinitePhases n m) (i : Fin (m+1)) (j : Fin (n i.val+1)) :
    (stackingFiniteScaledForcing n m p).val i j =
      if i=0 then p.2.val i j else p.1*p.2.val i j := by
  by_cases hi : i=0 <;> simp [stackingFiniteScaledForcing,stackingFiniteFirstForcing,hi]

theorem stackingFiniteScaledForcing_contDiffAt (n : ℕ → ℕ) (m : ℕ) :
    ContDiffAt ℝ ∞ (stackingFiniteScaledForcing n m) 0 := by
  let P := (stackingFiniteFirstForcing n m).toContinuousLinearMap
  let A : (ℝ × StackingFinitePhases n m) →L[ℝ] StackingFinitePhases n m :=
    P.comp (ContinuousLinearMap.snd _ _ _)
  have hf : ContDiffAt ℝ ∞ (fun p : ℝ × StackingFinitePhases n m => P p.2) 0 :=
    A.contDiff.contDiffAt
  exact hf.add (contDiffAt_fst.smul (contDiffAt_snd.sub hf))

/-- Smooth joint phase family for the ORIGINAL prescribed forces, with
all source normalization factors retained through the exact smooth map. -/
theorem stackingFiniteRatioForce_exists_original_prescribed_phases (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (hinj : ∀ i, Function.Injective (v i))
    (hsep : ∀ i j k, v (i+1) j ≠ v i k)
    (hforce : ∀ i j, (∑ k, deriv (boundaryArticleKernel (4/5))
      (Real.Angle.toReal (v (i+1) j)-Real.Angle.toReal (v i k))) = 0) :
    ∃ psi : (ℝ × StackingFinitePhases n m) → StackingFinitePhases n m,
      psi 0 = 0 ∧ ContDiffAt ℝ ∞ psi 0 ∧
      ∀ᶠ p in 𝓝 (0 : ℝ × StackingFinitePhases n m),
        stackingFiniteRatioForce n m v (p.1,psi p) = stackingFiniteScaledForcing n m p := by
  obtain ⟨psi,hpsi,hsmooth,hlocal⟩ :=
    stackingFiniteRatioForce_exists_prescribed_phases n m v hinj hsep hforce
  let T (p : ℝ × StackingFinitePhases n m) := (p.1,stackingFiniteScaledForcing n m p)
  have hT0 : T 0 = 0 := by simp [T,stackingFiniteScaledForcing]
  have hT : ContDiffAt ℝ ∞ T 0 :=
    contDiffAt_fst.prodMk (stackingFiniteScaledForcing_contDiffAt n m)
  have hs' : ContDiffAt ℝ ∞ psi (T 0) := by rw [hT0]; exact hsmooth
  refine ⟨psi ∘ T,?_,hs'.comp 0 hT,?_⟩
  · change psi (T 0)=0
    rw [hT0,hpsi]
  · have hl : ∀ᶠ p in 𝓝 (T 0), stackingFiniteRatioForce n m v (p.1,psi p) = p.2 := by
      rw [hT0]
      exact hlocal
    exact hT.continuousAt.eventually hl


end SteklovLean.Realization.Finite


