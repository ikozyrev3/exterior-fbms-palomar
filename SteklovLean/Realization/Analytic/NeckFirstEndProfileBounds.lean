module

public import SteklovLean.Realization.Analytic.NeckFirstEndThirdDerivative

@[expose] public section

/-! # Uniform bounded Lipschitz radial coordinates of the actual first-mode solution -/
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Interface

def firstEndRadialProfile (χ : ForceProfileCutoff) (S a b : ℝ) (j : Fin 3) : C(ℝ,ℝ) :=
  if j = 0 then firstEndValueMap χ S a b else if j = 1 then firstEndRadialMap χ S a b else firstEndSecondMap χ S a b

def firstEndRadialNext (χ : ForceProfileCutoff) (S a b : ℝ) (j : Fin 3) (t : ℝ) : ℝ :=
  if j = 0 then firstEndSolutionDerivative χ S a b t else if j = 1 then firstEndSecondMap χ S a b t else firstEndThirdValue χ S a b t

theorem hasDerivAt_firstEndRadialProfile (χ : ForceProfileCutoff) (S a b : ℝ) (j : Fin 3) (t : ℝ) :
    HasDerivAt (firstEndRadialProfile χ S a b j) (firstEndRadialNext χ S a b j t) t := by
  fin_cases j
  · exact hasDerivAt_firstEndSolution χ S a b t
  · exact hasDerivAt_firstEndSolutionDerivative χ S a b t
  · exact hasDerivAt_firstEndSecondMap χ S a b t

theorem firstEndRadialProfile_pair_bound (χ : ForceProfileCutoff) {S : ℝ}
    (hS : firstDNThreshold ≤ S) (a b : ℝ) (j : Fin 3) (t : Set.Icc (-S) S) :
    |firstEndRadialProfile χ S a b j t.val|+|firstEndRadialNext χ S a b j t.val| ≤
      firstEndC3UniformConstant χ*(|a|+|b|) := by
  have h := firstEndSolution_c3_uniform χ hS a b t
  have h0 := abs_nonneg (firstEndSolution χ S a b t.val)
  have h1 := abs_nonneg (firstEndSolutionDerivative χ S a b t.val)
  have h2 := abs_nonneg (firstEndSecondMap χ S a b t.val)
  have h3 := abs_nonneg (firstEndThirdValue χ S a b t.val)
  fin_cases j
  · change |firstEndSolution χ S a b t.val|+|firstEndSolutionDerivative χ S a b t.val| ≤ _
    linarith only [h,h2,h3]
  · change |firstEndSolutionDerivative χ S a b t.val|+|firstEndSecondMap χ S a b t.val| ≤ _
    linarith only [h,h0,h3]
  · change |firstEndSecondMap χ S a b t.val|+|firstEndThirdValue χ S a b t.val| ≤ _
    linarith only [h,h0,h1]

theorem abs_firstEndRadialProfile_le (χ : ForceProfileCutoff) {S : ℝ}
    (hS : firstDNThreshold ≤ S) (a b : ℝ) (j : Fin 3) (t : Set.Icc (-S) S) :
    |firstEndRadialProfile χ S a b j t.val| ≤ firstEndC3UniformConstant χ*(|a|+|b|) := by
  have h := firstEndRadialProfile_pair_bound χ hS a b j t
  linarith [abs_nonneg (firstEndRadialNext χ S a b j t.val)]

theorem abs_deriv_firstEndRadialProfile_le (χ : ForceProfileCutoff) {S : ℝ}
    (hS : firstDNThreshold ≤ S) (a b : ℝ) (j : Fin 3) (t : Set.Icc (-S) S) :
    |deriv (firstEndRadialProfile χ S a b j) t.val| ≤ firstEndC3UniformConstant χ*(|a|+|b|) := by
  rw [(hasDerivAt_firstEndRadialProfile χ S a b j t.val).deriv]
  have h := firstEndRadialProfile_pair_bound χ hS a b j t
  linarith [abs_nonneg (firstEndRadialProfile χ S a b j t.val)]

theorem firstEndRadialProfile_lipschitz (χ : ForceProfileCutoff) {S : ℝ}
    (hS : firstDNThreshold ≤ S) (a b : ℝ) (j : Fin 3) (s t : Set.Icc (-S) S) :
    |firstEndRadialProfile χ S a b j t.val-firstEndRadialProfile χ S a b j s.val| ≤
      firstEndC3UniformConstant χ*(|a|+|b|)*|t.val-s.val| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x (_ : x ∈ Set.Icc (-S) S) => (hasDerivAt_firstEndRadialProfile χ S a b j x).differentiableAt)
    (fun x hx => abs_deriv_firstEndRadialProfile_le χ hS a b j ⟨x,hx⟩)
    (convex_Icc (-S) S) s.property t.property
  simpa only [Real.norm_eq_abs] using h

end Steklov.Realization.Analytic.Neck
