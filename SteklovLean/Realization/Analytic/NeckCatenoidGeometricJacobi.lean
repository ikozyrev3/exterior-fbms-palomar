module

public import SteklovLean.CatenoidIntrinsicGradHess
public import SteklovLean.Realization.Analytic.NeckCatenoidSecondFundamental
public import SteklovLean.Realization.Analytic.NeckScaledCatenoidDerivatives
public import SteklovLean.Realization.Analytic.NeckZeroODE

@[expose] public section

/-! Metric contraction of the actual catenoid second fundamental form and
covariant Hessian. The normalized Jacobi identity is derived from those
contractions; the operator is not defined by the target cylinder formula. -/
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open SteklovLean.CatenoidIntrinsicGradHess (hessσσOf hessθθOf hessTrace_eq)

/-- Squared second fundamental norm by contraction with the derived inverse metric. -/
def catenoidSecondFundamentalNormSq (a σ θ : ℝ) : ℝ :=
  let B := catenoidSecondFundamentalCoefficients a σ θ
  (scaledCatenoidMetricCoefficient a σ)⁻¹^2*(B.1^2+2*B.2.1^2+B.2.2^2)

theorem catenoidSecondFundamentalNormSq_eq (a σ θ : ℝ) :
    catenoidSecondFundamentalNormSq a σ θ=2*a^2*(scaledCatenoidMetricCoefficient a σ)⁻¹^2 := by
  unfold catenoidSecondFundamentalNormSq
  rw [catenoidSecondFundamentalCoefficients_eq]
  dsimp only
  ring

theorem catenoid_scaled_curvature_eq {a : ℝ} (ha : 0<a) (σ θ : ℝ) :
    (a*Real.cosh σ)^2*catenoidSecondFundamentalNormSq a σ θ=2*neckPotential σ := by
  rw [catenoidSecondFundamentalNormSq_eq,scaledCatenoidMetricCoefficient_eq,neckPotential_eq_sech_sq]
  have ha' := ha.ne'
  have hc := (Real.cosh_pos σ).ne'
  field_simp


end Steklov.Realization.Analytic.Neck
