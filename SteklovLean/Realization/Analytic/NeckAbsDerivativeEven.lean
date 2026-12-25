module

public import SteklovLean.Realization.Analytic.NeckAbsDerivativeInverse
public import SteklovLean.Realization.Analytic.NeckConjugateBoundaryMoments
public import SteklovLean.Realization.Analytic.NeckHalfPrincipalFourier

@[expose] public section

/-! The original trace multiplier and its genuine inverse preserve the
reflection symmetry defining half-neck Neumann traces. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder
local instance localInstance_83330b2d_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem nonconstantAbsDerivativeCLM_mem_even {α : ℝ≥0}
    (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : EvenCircleC2Jet α) :
    nonconstantAbsDerivativeCLM hα0 hα1 f.val∈evenCircleC1Submodule α := by
  apply (mem_evenCircleC1Submodule_iff α _).mpr
  intro θ
  rw [nonconstantAbsDerivativeCLM_value,nonconstantAbsDerivativeCLM_value]
  exact nonconstantPrincipalBoundaryValue_even_reflection f θ

theorem absDerivative_eq_even_implies_even {α : ℝ≥0}
    (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (f : CircleC2Jet α) (g : EvenCircleC1Jet α)
    (he : nonconstantAbsDerivativeCLM hα0 hα1 f=g.val) :
    f∈evenCircleC2Submodule α := by
  have hg := (reflectionInvariant_iff_forbidden_moments_zero
    (sourceToContinuousCLM α g.val.val.1)).mp
      ((mem_evenCircleC1Submodule_iff α g.val).mp g.property)
  have hm (read : Bool) (n : ℕ) (hn : 0<n)
      (hz : continuousAngularMomentCLM read (n : ℤ)
        (sourceToContinuousCLM α g.val.val.1)=0) :
      continuousAngularMomentCLM read (n : ℤ) f.val.1=0 := by
    have h := nonconstantAbsDerivativeCLM_positive_moment hα0 hα1 f read hn
    rw [he,hz] at h
    have hnR : (n : ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hn)
    exact (mul_eq_zero.mp h.symm).resolve_left hnR
  apply (evenCircleC2_iff_forbidden_moments_zero f).mpr
  constructor
  · intro k
    exact hm false (2*k+1) (by omega) (hg.1 k)
  · intro k
    by_cases hk : k=0
    · subst k
      simp only [mul_zero,Nat.cast_zero]
      change angularMoment (2*Real.pi) f.val.1 true 0=0
      simp only [angularMoment,realAngularMode,ite_true,circleSine,fourier_zero,
        Complex.one_im,zero_mul,MeasureTheory.integral_zero]
    · exact hm true (2*k) (by omega) (hg.2 k)

theorem meanZeroAbsDerivativeEquiv_symm_mem_even {α : ℝ≥0}
    (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (g : CircleMeanZeroC1Jet α)
    (hg : g.val∈evenCircleC1Submodule α) :
    ((meanZeroAbsDerivativeEquiv hα0 hα1).symm g).val∈evenCircleC2Submodule α := by
  apply absDerivative_eq_even_implies_even hα0 hα1 _ ⟨g.val,hg⟩
  exact congrArg Subtype.val ((meanZeroAbsDerivativeEquiv hα0 hα1).apply_symm_apply g)

end Steklov.Realization.Analytic.Neck
