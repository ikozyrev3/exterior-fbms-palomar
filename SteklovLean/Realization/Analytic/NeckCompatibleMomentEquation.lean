module

public import SteklovLean.Realization.Analytic.NeckC2HolderJetDerivatives
public import SteklovLean.Realization.Analytic.NeckClassicalAngularGreen
public import SteklovLean.Realization.Analytic.NeckCompatibleMoments

@[expose] public section

/-! # Actual modal Jacobi equations of arbitrary compatible closed neck jets -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set MeasureTheory
local instance localInstance_a72e43d1_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def neckCompatibleJacobiSlice {S : ℝ} {hS : 0 ≤ S} {α : ℝ≥0}
    (U : NeckC2HolderJet hS α) (t : Icc (-S) S) : C(AddCircle (2 * Real.pi),ℝ) :=
  neckSourceAngularSliceCLM α t U.val.2.2.2.1 + neckSourceAngularSliceCLM α t U.val.2.2.2.2.2 +
    (2*neckPotential t.val) • neckSourceAngularSliceCLM α t U.val.1

theorem neckC2HolderJet_angular_second_moment {S : ℝ} {hS : 0 ≤ S} {α : ℝ≥0}
    (U : NeckC2HolderJet hS α) (t : Icc (-S) S) (sine : Bool) (n : ℕ) :
    angularMoment (2 * Real.pi) (fun θ => values U.val.2.2.2.2.2 (t,θ)) sine (n : ℤ) =
      -(n : ℝ)^2*angularMoment (2 * Real.pi) (fun θ => values U.val.1 (t,θ)) sine (n : ℤ) := by
  have h := circle_mode_second_green n 1 sine
    (neckSourceAngularSliceCLM α t U.val.1) (neckSourceAngularSliceCLM α t U.val.2.2.1)
    (neckSourceAngularSliceCLM α t U.val.2.2.2.2.2)
    (neckC2HolderJet_angular_hasDerivAt U t) (neckC2HolderJet_angular_first_angular_hasDerivAt U t)
  simpa only [one_mul,mul_assoc,integral_const_mul,angularMoment] using! h

theorem neckCompatibleJacobiSlice_moment {S : ℝ} {hS : 0 ≤ S} {α : ℝ≥0}
    (U : NeckC2HolderJet hS α) (t : Icc (-S) S) (sine : Bool) (n : ℕ) :
    continuousAngularMomentCLM sine (n : ℤ) (neckCompatibleJacobiSlice U t) =
      neckMomentContinuation hS U.val.2.2.2.1 sine (n : ℤ) t.val +
        (2*neckPotential t.val-(n : ℝ)^2)*neckMomentContinuation hS U.val.1 sine (n : ℤ) t.val := by
  change continuousAngularMomentCLM sine (n : ℤ)
    (neckSourceAngularSliceCLM α t U.val.2.2.2.1 + neckSourceAngularSliceCLM α t U.val.2.2.2.2.2 +
      (2*neckPotential t.val) • neckSourceAngularSliceCLM α t U.val.1) = _
  rw [map_add,map_add,map_smul,neckMomentContinuation_on_interval,neckMomentContinuation_on_interval]
  change angularMoment (2 * Real.pi) (fun θ => values U.val.2.2.2.1 (t,θ)) sine (n : ℤ) +
    angularMoment (2 * Real.pi) (fun θ => values U.val.2.2.2.2.2 (t,θ)) sine (n : ℤ) +
    (2*neckPotential t.val)*angularMoment (2 * Real.pi) (fun θ => values U.val.1 (t,θ)) sine (n : ℤ) = _
  rw [neckC2HolderJet_angular_second_moment U t sine n]
  ring

theorem neckCompatibleJacobiSlice_first_source_moment {S : ℝ} {hS : 0 ≤ S} {α : ℝ≥0}
    (U : NeckC2HolderJet hS α) (t : Icc (-S) S) (q a b : ℝ)
    (heq : ∀ θ, neckCompatibleJacobiSlice U t θ = q*realCirclePair (2 * Real.pi) 1 a b θ) (sine : Bool) :
    continuousAngularMomentCLM sine 1 (neckCompatibleJacobiSlice U t) = q*(if sine then b/2 else a/2) := by
  have he : neckCompatibleJacobiSlice U t = q •
      (⟨realCirclePair (2 * Real.pi) 1 a b,continuous_realCirclePair _ _ _ _⟩ : C(AddCircle (2 * Real.pi),ℝ)) := by
    ext θ
    exact heq θ
  rw [he,map_smul]
  change q*angularMoment (2 * Real.pi) (realCirclePair (2 * Real.pi) 1 a b) sine 1 = _
  have hp := realCirclePair_moment (2 * Real.pi) 1 1 (by norm_num) (by norm_num) a b sine
  simpa only [Nat.cast_one,ite_true] using congrArg (fun x : ℝ => q*x) hp

theorem neckCompatibleJacobiSlice_higher_source_moment {S : ℝ} {hS : 0 ≤ S} {α : ℝ≥0}
    (U : NeckC2HolderJet hS α) (t : Icc (-S) S) (q a b : ℝ)
    (heq : ∀ θ, neckCompatibleJacobiSlice U t θ = q*realCirclePair (2 * Real.pi) 1 a b θ)
    (sine : Bool) {n : ℕ} (hn : 2 ≤ n) :
    continuousAngularMomentCLM sine (n : ℤ) (neckCompatibleJacobiSlice U t) = 0 := by
  have he : neckCompatibleJacobiSlice U t = q •
      (⟨realCirclePair (2 * Real.pi) 1 a b,continuous_realCirclePair _ _ _ _⟩ : C(AddCircle (2 * Real.pi),ℝ)) := by
    ext θ
    exact heq θ
  rw [he,map_smul]
  change q*angularMoment (2 * Real.pi) (realCirclePair (2 * Real.pi) 1 a b) sine (n : ℤ) = 0
  have hp := realCirclePair_moment (2 * Real.pi) 1 n (by norm_num) (by omega) a b sine
  have hn1 : n ≠ 1 := by omega
  simp only [hn1,ite_false] at hp
  rw [hp,mul_zero]

end Steklov.Realization.Analytic.Neck
