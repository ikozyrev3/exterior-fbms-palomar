module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonAngularMoments
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonBoundaryKernelBounds
public import SteklovLean.Realization.Analytic.NeckContinuousMoments

@[expose] public section

/-! Exact moment response up to the boundary for the actual Hessian-data Poisson continuation. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set
local instance localInstance_e895abc9_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem halfCylinderPoisson_continuousMoment (F : C(AddCircle (2*Real.pi),ℝ))
    (t : Ici (0 : ℝ)) (sine : Bool) (n : ℕ) :
    continuousAngularMomentCLM sine (n : ℤ) ((halfCylinderPoisson F).curry t) =
      Real.exp (-((n : ℝ)*t.val))*continuousAngularMomentCLM sine (n : ℤ) F := by
  by_cases ht : t.val = 0
  · have ht' : t = ⟨0,by simp⟩ := Subtype.ext ht
    rw [ht']
    have he : (halfCylinderPoisson F).curry ⟨0,by simp⟩ = F := by
      ext θ
      exact halfCylinderPoisson_boundary F θ
    rw [he]
    simp only [mul_zero,neg_zero,Real.exp_zero,one_mul]
  · have htpos : 0 < t.val := lt_of_le_of_ne t.property (Ne.symm ht)
    have he : (halfCylinderPoisson F).curry t = circlePoissonFamily (Real.exp (-t.val)) F := by
      ext θ
      rfl
    rw [he]
    change angularMoment (2*Real.pi) (circlePoissonFamily (Real.exp (-t.val)) F) sine (n : ℤ) = _
    rw [angularMoment_circlePoissonFamily (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_neg_of_pos htpos)),← Real.exp_nat_mul]
    congr 2
    ring


end Steklov.Realization.Analytic.Neck
