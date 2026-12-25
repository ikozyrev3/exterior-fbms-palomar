module

public import SteklovLean.Realization.Analytic.NeckCoreSource

@[expose] public section

/-! # A cutoff-only Lipschitz bound for the normalized core profile
The derivative is continuous with compact support. Its global bound is thus
independent of every neck parameter. No Hölder estimate is assumed as input.
-/

open scoped ContDiff
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Interface
variable (χ : ForceProfileCutoff)

theorem contDiff_fullCoreSource : ContDiff ℝ ∞ (fullCoreSource χ) := by
  have hfirst : ContDiff ℝ ∞ firstField :=
    Real.contDiff_cosh.inv (fun t => (Real.cosh_pos t).ne')
  exact (χ.smooth.mul hfirst).div_const _

theorem exists_fullCoreSource_deriv_bound :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t, |deriv (fullCoreSource χ) t| ≤ D := by
  have hc : Continuous (deriv (fullCoreSource χ)) :=
    (contDiff_fullCoreSource χ).continuous_deriv (by norm_num)
  have hs : HasCompactSupport (deriv (fullCoreSource χ)) :=
    (hasCompactSupport_fullCoreSource χ).deriv
  obtain ⟨D, hD⟩ := hc.abs.bddAbove_range_of_hasCompactSupport hs.abs
  have h0 : |deriv (fullCoreSource χ) 0| ≤ D := hD (Set.mem_range_self 0)
  exact ⟨D, (abs_nonneg _).trans h0, fun t => hD (Set.mem_range_self t)⟩

theorem fullCoreSource_sub_le {D : ℝ}
    (hD : ∀ t, |deriv (fullCoreSource χ) t| ≤ D) (x y : ℝ) :
    |fullCoreSource χ x - fullCoreSource χ y| ≤ D * |x - y| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t (_ : t ∈ Set.univ) => (contDiff_fullCoreSource χ).differentiable (by norm_num) t)
    (fun t (_ : t ∈ Set.univ) => hD t) (convex_univ : Convex ℝ (Set.univ : Set ℝ))
    (Set.mem_univ y) (Set.mem_univ x)
  simpa only [Real.norm_eq_abs] using h

end Steklov.Realization.Analytic.Neck
