module

public import SteklovLean.Realization.Analytic.Holder.CircleMomentExt
public import SteklovLean.Realization.Analytic.NeckC2HolderJetExt
public import SteklovLean.Realization.Analytic.NeckC2NormalTrace
public import SteklovLean.Realization.Analytic.NeckClosedFirstUniqueness
public import SteklovLean.Realization.Analytic.NeckClosedModeUniqueness
public import SteklovLean.Realization.Analytic.NeckCompatibleMomentEquation

@[expose] public section

/-! # General zero-data uniqueness for arbitrary compatible nonconstant neck jets
The original allowed first sources, zero first waist gauges, mean zero and
actual interior coordinate PDE are explicit. No canonical reconstruction is assumed.
-/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Interface Set MeasureTheory
local instance localInstance_be414e38_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem neckMomentContinuation_endpoint_zero {S : ℝ} {hS0 : 0 ≤ S} (hS : 0 < S) {α : ℝ≥0}
    (q : Source (AngularCylinder S) α) (right : Bool)
    (hzero : ∀ θ, values q (cylinderEndpoint hS right,θ) = 0) (sine : Bool) (n : ℤ) :
    neckMomentContinuation hS0 q sine n (cylinderEndpoint hS right).val = 0 := by
  rw [neckMomentContinuation_on_interval hS0 q sine n (cylinderEndpoint hS right)]
  simp only [angularMoment,hzero,mul_zero,integral_zero]

theorem compatibleProjected_first_coefficients_zero (χ : ForceProfileCutoff) {S : ℝ} {hS0 : 0 ≤ S}
    (hS : 1 < S) {α : ℝ≥0} (U : NeckC2HolderJet hS0 α) (a b : ℝ)
    (heq : ∀ t : Icc (-S) S, t.val ∈ Ioo (-S) S → ∀ θ,
      neckCompatibleJacobiSlice U t θ = fullCoreSource χ t.val*realCirclePair (2 * Real.pi) 1 a b θ)
    (hgauge : ∀ sine : Bool, neckMomentContinuation hS0 U.val.1 sine 1 0 = 0)
    (hl : ∀ θ, values U.val.1 (cylinderEndpoint (zero_lt_one.trans hS) false,θ) = 0)
    (hr : ∀ θ, values U.val.1 (cylinderEndpoint (zero_lt_one.trans hS) true,θ) = 0) :
    a = 0 ∧ b = 0 ∧ ∀ (sine : Bool) (t : ℝ), t ∈ Icc (-S) S → neckMomentContinuation hS0 U.val.1 sine 1 t = 0 := by
  have hm (sine : Bool) := closed_first_projected_zero_of_zero_data χ hS
    (continuous_neckMomentContinuation hS0 U.val.1 sine 1) (continuous_neckMomentContinuation hS0 U.val.2.1 sine 1)
    (fun t ht => neckC2HolderJet_moment_first U sine 1 ht)
    (fun t ht => neckC2HolderJet_moment_second U sine 1 ht) (if sine then b/2 else a/2)
    (by
      intro t ht
      let x : Icc (-S) S := ⟨t,ht.1.le,ht.2.le⟩
      have hJ := neckCompatibleJacobiSlice_moment U x sine 1
      have hP := neckCompatibleJacobiSlice_first_source_moment U x (fullCoreSource χ t) a b (heq x ht) sine
      norm_num only [Nat.cast_one,one_pow] at hJ
      rw [hP] at hJ
      change fullCoreSource χ t*(if sine then b/2 else a/2) = _ at hJ
      linarith only [hJ]) (hgauge sine)
    (neckMomentContinuation_endpoint_zero (zero_lt_one.trans hS) U.val.1 false hl sine 1)
    (neckMomentContinuation_endpoint_zero (zero_lt_one.trans hS) U.val.1 true hr sine 1)
  refine ⟨?_,?_,?_⟩
  · have h := (hm false).1
    simp only [Bool.false_eq_true,ite_false] at h
    linarith only [h]
  · have h := (hm true).1
    simp only [ite_true] at h
    linarith only [h]
  · intro sine t ht
    exact (hm sine).2 t ht

theorem compatibleProjected_higher_moment_zero (χ : ForceProfileCutoff) {S : ℝ} {hS0 : 0 ≤ S}
    (hS : 0 < S) {α : ℝ≥0} (U : NeckC2HolderJet hS0 α) (a b : ℝ)
    (heq : ∀ t : Icc (-S) S, t.val ∈ Ioo (-S) S → ∀ θ,
      neckCompatibleJacobiSlice U t θ = fullCoreSource χ t.val*realCirclePair (2 * Real.pi) 1 a b θ)
    (hl : ∀ θ, values U.val.1 (cylinderEndpoint hS false,θ) = 0)
    (hr : ∀ θ, values U.val.1 (cylinderEndpoint hS true,θ) = 0)
    (sine : Bool) {n : ℕ} (hn : 2 ≤ n) :
    ∀ t ∈ Icc (-S) S, neckMomentContinuation hS0 U.val.1 sine (n : ℤ) t = 0 := by
  apply closed_mode_zero_of_zero_boundary (k := (n : ℝ)) (by exact_mod_cast hn) hS
    (continuous_neckMomentContinuation hS0 U.val.1 sine (n : ℤ))
    (continuous_neckMomentContinuation hS0 U.val.2.1 sine (n : ℤ))
    (fun t ht => neckC2HolderJet_moment_first U sine (n : ℤ) ht)
    (fun t ht => neckC2HolderJet_moment_second U sine (n : ℤ) ht)
  · intro t ht
    let x : Icc (-S) S := ⟨t,ht.1.le,ht.2.le⟩
    have hJ := neckCompatibleJacobiSlice_moment U x sine n
    have hP := neckCompatibleJacobiSlice_higher_source_moment U x (fullCoreSource χ t) a b (heq x ht) sine hn
    rw [hP] at hJ
    exact hJ.symm
  · exact neckMomentContinuation_endpoint_zero hS U.val.1 false hl sine (n : ℤ)
  · exact neckMomentContinuation_endpoint_zero hS U.val.1 true hr sine (n : ℤ)

theorem compatibleProjected_zero_of_zero_boundary (χ : ForceProfileCutoff) {S : ℝ} {hS0 : 0 ≤ S}
    (hS : 1 < S) {α : ℝ≥0} (U : NeckC2HolderJet hS0 α) (a b : ℝ)
    (heq : ∀ t : Icc (-S) S, t.val ∈ Ioo (-S) S → ∀ θ,
      neckCompatibleJacobiSlice U t θ = fullCoreSource χ t.val*realCirclePair (2 * Real.pi) 1 a b θ)
    (hmean : ∀ t : Icc (-S) S, angularMoment (2 * Real.pi) (fun θ => values U.val.1 (t,θ)) false 0 = 0)
    (hgauge : ∀ sine : Bool, neckMomentContinuation hS0 U.val.1 sine 1 0 = 0)
    (hl : ∀ θ, values U.val.1 (cylinderEndpoint (zero_lt_one.trans hS) false,θ) = 0)
    (hr : ∀ θ, values U.val.1 (cylinderEndpoint (zero_lt_one.trans hS) true,θ) = 0) :
    a = 0 ∧ b = 0 ∧ U = 0 := by
  obtain ⟨ha,hb,hfirst⟩ := compatibleProjected_first_coefficients_zero χ hS U a b heq hgauge hl hr
  have hvalues (t : Icc (-S) S) : neckSourceAngularSliceCLM α t U.val.1 = 0 := by
    apply circleReal_eq_zero_of_angularMoments (2 * Real.pi)
    intro sine n
    by_cases hn : n < 2
    · interval_cases n
      · cases sine
        · exact hmean t
        · simp [angularMoment,realAngularMode,circleSine]
      · change angularMoment (2 * Real.pi) (fun θ => values U.val.1 (t,θ)) sine 1 = 0
        rw [← neckMomentContinuation_on_interval hS0 U.val.1 sine 1 t]
        exact hfirst sine t.val t.property
    · have hh := compatibleProjected_higher_moment_zero χ (zero_lt_one.trans hS) U a b heq hl hr sine (n := n) (by omega) t.val t.property
      rw [neckMomentContinuation_on_interval hS0 U.val.1 sine (n : ℤ) t] at hh
      exact hh
  refine ⟨ha,hb,?_⟩
  apply neckC2HolderJet_ext_value (zero_lt_one.trans hS)
  intro p
  exact congrArg (fun f : C(AddCircle (2 * Real.pi),ℝ) => f p.2) (hvalues p.1)

end Steklov.Realization.Analytic.Neck
