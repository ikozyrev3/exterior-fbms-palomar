module

public import SteklovLean.Realization.Analytic.NeckClosedPoissonMoments
public import SteklovLean.Realization.Analytic.NeckConjugateBoundarySuperposition

@[expose] public section

/-! Actual signed moments of the closed conjugate superposition and scalar mixed boundary correction. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set
local instance localInstance_43191222_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem halfCylinderConjugate_continuousMoment {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (q : Source (AddCircle (2*Real.pi)) α) (t : Ici (0 : ℝ)) (sine : Bool) {n : ℕ} (hn : 0 < n) :
    continuousAngularMomentCLM sine (n : ℤ) ((halfCylinderConjugate hα0 q).curry t) =
      Real.exp (-((n : ℝ)*t.val))*(if sine then 1 else (-1 : ℝ))*
        continuousAngularMomentCLM (!sine) (n : ℤ) (sourceToContinuousCLM α q) := by
  rw [← halfCylinderConjugate_eq_poisson,halfCylinderPoisson_continuousMoment]
  change Real.exp (-((n : ℝ)*t.val))*angularMoment (2*Real.pi) (circleConjugatePoissonBoundary hα0 q) sine (n : ℤ) =
    Real.exp (-((n : ℝ)*t.val))*(if sine then 1 else (-1 : ℝ))*angularMoment (2*Real.pi) (sourceToContinuousCLM α q) (!sine) (n : ℤ)
  rw [angularMoment_circleConjugatePoissonBoundary hα0 q sine hn]
  ring

theorem halfCylinderConjugate_continuousMoment_zero {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (q : Source (AddCircle (2*Real.pi)) α) (t : Ici (0 : ℝ)) (sine : Bool) :
    continuousAngularMomentCLM sine 0 ((halfCylinderConjugate hα0 q).curry t) = 0 := by
  rw [← halfCylinderConjugate_eq_poisson]
  change continuousAngularMomentCLM sine ((0 : ℕ) : ℤ) ((halfCylinderPoisson (circleConjugatePoissonBoundary hα0 q)).curry t) = 0
  rw [halfCylinderPoisson_continuousMoment]
  simp only [Nat.cast_zero,zero_mul,neg_zero,Real.exp_zero,one_mul]
  cases sine
  · change angularMoment (2*Real.pi) (circleConjugatePoissonBoundary hα0 q) false 0 = 0
    exact angularMoment_circleConjugatePoissonBoundary_mean hα0 q
  · change angularMoment (2*Real.pi) (circleConjugatePoissonBoundary hα0 q) true 0 = 0
    simp [angularMoment,realAngularMode,circleSine]

theorem neckConjugateBoundarySuperpositionCLM_moment (S : ℝ) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (d : CircleHolderMeanZeroPair α)
    (s : Icc (-S) S) (sine : Bool) {n : ℕ} (hn : 0 < n) :
    continuousAngularMomentCLM sine (n : ℤ)
      (cylinderCircleSliceAt (sourceToContinuousCLM α (neckConjugateBoundarySuperpositionCLM S hα0 hα1 d)) s) =
      (-(if sine then 1 else (-1 : ℝ))/(n : ℝ))*flatPoissonBlendFirst (n : ℝ) S
        (continuousAngularMomentCLM (!sine) (n : ℤ) (sourceToContinuousCLM α d.1.val))
        (continuousAngularMomentCLM (!sine) (n : ℤ) (sourceToContinuousCLM α d.2.val)) s.val := by
  have he : cylinderCircleSliceAt (sourceToContinuousCLM α (neckConjugateBoundarySuperpositionCLM S hα0 hα1 d)) s =
      (halfCylinderConjugate hα0 d.1.val).curry ⟨S+s.val,by change 0 ≤ S+s.val; linarith [s.property.1]⟩-
      (halfCylinderConjugate hα0 d.2.val).curry ⟨S-s.val,sub_nonneg.mpr s.property.2⟩ := by
    ext θ
    exact neckConjugateBoundarySuperpositionCLM_values S hα0 hα1 d (s,θ)
  rw [he,map_sub,halfCylinderConjugate_continuousMoment hα0 _ _ sine hn,
    halfCylinderConjugate_continuousMoment hα0 _ _ sine hn]
  dsimp only [Subtype.coe_mk,flatPoissonBlendFirst]
  rw [show S+s.val=s.val+S by ring]
  simp only [neg_mul]
  field_simp [ne_of_gt (show 0 < (n : ℝ) by exact_mod_cast hn)]
  ring

theorem neckConjugateBoundaryDirichlet_moment {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : CircleHolderMeanZeroPair α)
    (s : ℝ) (hs : s ∈ Ioo (-S) S) (sine : Bool) {n : ℕ} (hn : 0 < n) :
    continuousAngularMomentCLM sine (n : ℤ)
      (cylinderCircleSliceAt (sourceToContinuousCLM α
        (neckConjugateBoundarySuperpositionCLM S hα0 hα1 (neckBoundaryPoissonInverseCLM hS α q))) ⟨s,hs.1.le,hs.2.le⟩) =
      (-(if sine then 1 else (-1 : ℝ))/(n : ℝ))*flatBoundaryCorrectionFirst (n : ℝ) S
        (continuousAngularMomentCLM (!sine) (n : ℤ) (sourceToContinuousCLM α q.1.val))
        (continuousAngularMomentCLM (!sine) (n : ℤ) (sourceToContinuousCLM α q.2.val)) s := by
  let a := continuousAngularMomentCLM (!sine) (n : ℤ) (sourceToContinuousCLM α (neckBoundaryPoissonInverseCLM hS α q).1.val)
  let b := continuousAngularMomentCLM (!sine) (n : ℤ) (sourceToContinuousCLM α (neckBoundaryPoissonInverseCLM hS α q).2.val)
  let A := continuousAngularMomentCLM (!sine) (n : ℤ) (sourceToContinuousCLM α q.1.val)
  let B := continuousAngularMomentCLM (!sine) (n : ℤ) (sourceToContinuousCLM α q.2.val)
  have he (t : ℝ) (ht : t ∈ Icc (-S) S) : flatPoissonBlend (n : ℝ) S a b t = flatBoundaryCorrection (n : ℝ) S A B t := by
    have h0 := neckPoissonSuperpositionCLM_moment S hα1 (neckBoundaryPoissonInverseCLM hS α q) ⟨t,ht⟩ (!sine) n
    have h1 := neckClosedPoissonDirichletCLM_moment hS hα1 q ⟨t,ht⟩ (!sine) hn
    exact h0.symm.trans h1
  have hevent : flatBoundaryCorrection (n : ℝ) S A B =ᶠ[nhds s] flatPoissonBlend (n : ℝ) S a b := by
    filter_upwards [Icc_mem_nhds hs.1 hs.2] with t ht
    exact (he t ht).symm
  have hd := (hasDerivAt_flatPoissonBlend (n : ℝ) S a b s).congr_of_eventuallyEq hevent
  have hfirst := hd.unique (hasDerivAt_flatBoundaryCorrection (n : ℝ) S A B s)
  rw [neckConjugateBoundarySuperpositionCLM_moment S hα0 hα1 _ _ sine hn]
  change (-(if sine then 1 else (-1 : ℝ))/(n : ℝ))*flatPoissonBlendFirst (n : ℝ) S a b s =
    (-(if sine then 1 else (-1 : ℝ))/(n : ℝ))*flatBoundaryCorrectionFirst (n : ℝ) S A B s
  rw [hfirst]

end Steklov.Realization.Analytic.Neck
