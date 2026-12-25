module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Module.TransferInstance
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.PSeries
public import SteklovLean.Realization.Analytic.Holder.CircleMoments
public import SteklovLean.Realization.Analytic.NeckHigherUniqueness

@[expose] public section

/-! # Actual homogeneous angular modes with arbitrary two-end values
The classical cylinder operator and actual endpoint restrictions are used.
No infinite angular reconstruction or article Hölder DtN estimate is asserted.
-/
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder

theorem continuous_realAngularMode (sine : Bool) (n : ℤ) :
    Continuous (realAngularMode (2 * Real.pi) sine n) := by
  cases sine
  · exact continuous_circleCosine _ _
  · exact continuous_circleSine _ _

def harmonicDirichlet (n : ℕ) (S a b : ℝ) (sine : Bool) :
    C(ℝ × AddCircle (2 * Real.pi), ℝ) :=
  ⟨fun p => modeDirichlet (n : ℝ) S a b p.1 * realAngularMode (2 * Real.pi) sine (n : ℤ) p.2,
    ((contDiff_two_modeDirichlet _ _ _ _).continuous.comp continuous_fst).mul
      ((continuous_realAngularMode sine _).comp continuous_snd)⟩

def harmonicDirichletRadial (n : ℕ) (S a b : ℝ) (sine : Bool) :
    C(ℝ × AddCircle (2 * Real.pi), ℝ) :=
  ⟨fun p => modeDirichletDerivative (n : ℝ) S a b p.1 * realAngularMode (2 * Real.pi) sine (n : ℤ) p.2,
    ((continuous_iff_continuousAt.mpr fun t => (hasDerivAt_modeDirichletDerivative _ _ _ _ t).continuousAt).comp continuous_fst).mul
      ((continuous_realAngularMode sine _).comp continuous_snd)⟩

theorem harmonicDirichlet_radial (n : ℕ) (S a b : ℝ) (sine : Bool)
    (θ : AddCircle (2 * Real.pi)) (t : ℝ) :
    HasDerivAt (fun x : ℝ => harmonicDirichlet n S a b sine (x, θ))
      (harmonicDirichletRadial n S a b sine (t, θ)) t :=
  (hasDerivAt_modeDirichlet (n : ℝ) S a b t).mul_const
    (realAngularMode (2 * Real.pi) sine (n : ℤ) θ)


theorem harmonicDirichlet_left {n : ℕ} (hn : 2 ≤ n) {S : ℝ} (hS : 0 < S)
    (a b : ℝ) (sine : Bool) (θ : AddCircle (2 * Real.pi)) :
    harmonicDirichlet n S a b sine (-S, θ) = a * realAngularMode (2 * Real.pi) sine (n : ℤ) θ := by
  change modeDirichlet (n : ℝ) S a b (-S) * _ = _
  rw [modeDirichlet_left (by exact_mod_cast hn) hS]

theorem harmonicDirichlet_right {n : ℕ} (hn : 2 ≤ n) {S : ℝ} (hS : 0 < S)
    (a b : ℝ) (sine : Bool) (θ : AddCircle (2 * Real.pi)) :
    harmonicDirichlet n S a b sine (S, θ) = b * realAngularMode (2 * Real.pi) sine (n : ℤ) θ := by
  change modeDirichlet (n : ℝ) S a b S * _ = _
  rw [modeDirichlet_right (by exact_mod_cast hn) hS]


end Steklov.Realization.Analytic.Neck
