module

public import SteklovLean.Realization.Analytic.FilledDoublingNativeJacobi
public import SteklovLean.Realization.Analytic.RotationalJacobiConjugation
public import SteklovLean.Realization.Analytic.SecondDirectionalLineDerivative

@[expose] public section

/-! The actual induced-metric Jacobi operator after inverse-radius collar
conjugation, for arbitrary scalar functions with local C2 regularity. -/
noncomputable section
open Manifold Bundle
open scoped ContDiff Manifold RealInnerProductSpace Bundle
namespace Steklov.Realization.Analytic
open Neck SteklovLean
open SteklovLean.ImmersionPullbackMetric SteklovLean.ImmersionLeviCivita

def filledDoublingNativeScalarJacobi {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (u : (ℝ × ℝ) → ℝ) (p : ℝ × ℝ) : ℝ :=
  let F := filledDoublingNativeImmersion hd0 hd
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : ℝ × ℝ => TangentSpace 𝓘(ℝ, ℝ × ℝ) q) := ⟨g.toRiemannianMetric⟩
  CovariantHessian.laplacian 𝓘(ℝ, ℝ × ℝ) (inducedLeviConnection F) u p+
    filledDoublingNativeSecondFundamentalNormSq hd0 hd p*u p

theorem filledDoublingNativeScalarJacobi_eq_cylinder {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    {u : (ℝ × ℝ) → ℝ} (p : ℝ × ℝ) (hu : ContDiffAt ℝ 2 u p) :
    (filledDoublingScale d p.1)^2*filledDoublingNativeScalarJacobi hd0 hd u p=
      rotationalCylinderJacobi (fun t => 2*neckPotential t) (fun t θ => u (t,θ)) p.1 p.2 := by
  have h := filledDoublingNativeImmersion_scaled_jacobi_at hd0 hd p hu
  change (filledDoublingScale d p.1)^2*filledDoublingNativeScalarJacobi hd0 hd u p=_ at h
  rw [second_fderiv_eq_radial_deriv p hu,second_fderiv_eq_angular_deriv p hu] at h
  exact h


end Steklov.Realization.Analytic
