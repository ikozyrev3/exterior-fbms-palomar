module

public import SteklovLean.Realization.Analytic.NeckHarmonicDirichlet

@[expose] public section

/-! # Exact homogeneous cylinder solutions for finite trigonometric boundary data
Each endpoint coefficient is arbitrary, frequencies are genuinely higher, and
the equation uses the classical cylinder Jacobi operator on the real lift.
-/
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder

theorem contDiff_realAngularMode_two (sine : Bool) (n : ℤ) :
    ContDiff ℝ 2 (fun t : ℝ => realAngularMode (2 * Real.pi) sine n (t : AddCircle (2 * Real.pi))) := by
  have ho : ContDiff ℝ 2 (fun t : ℝ => (t : ℂ)) := Complex.ofRealCLM.contDiff
  cases sine
  · change ContDiff ℝ 2 (fun t : ℝ => circleCosine (2 * Real.pi) n (t : AddCircle (2 * Real.pi)))
    simp only [circleCosine, fourier_coe_apply]
    exact Complex.reCLM.contDiff.comp (by fun_prop)
  · change ContDiff ℝ 2 (fun t : ℝ => circleSine (2 * Real.pi) n (t : AddCircle (2 * Real.pi)))
    simp only [circleSine, fourier_coe_apply]
    exact Complex.imCLM.contDiff.comp (by fun_prop)


def finiteDirichletRadial {ι : Type*} (s : Finset ι) (n : ι → ℕ) (sine : ι → Bool)
    (S : ℝ) (a b : ι → ℝ) : C(ℝ × AddCircle (2 * Real.pi), ℝ) :=
  ∑ i ∈ s, harmonicDirichletRadial (n i) S (a i) (b i) (sine i)


end Steklov.Realization.Analytic.Neck
