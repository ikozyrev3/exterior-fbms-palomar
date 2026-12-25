module

public import SteklovLean.ImmersionExtrinsicConnection
public import SteklovLean.Realization.Analytic.NeckCatenoidNativeSecondFundamental

@[expose] public section

/-! The genuine induced Levi-Civita connection in covering-plane coordinates. -/
noncomputable section
open Manifold
open scoped ContDiff Manifold RealInnerProductSpace Bundle
namespace Steklov.Realization.Analytic.Neck
open SteklovLean.ImmersionCoordinates (Ambient3)
open SteklovLean.CatenoidHarmonicEndData (catTangentσ catTangentθ)
open SteklovLean.ImmersionInducedMetric SteklovLean.ImmersionGaussFormula
open SteklovLean.ImmersionLeviCivita SteklovLean.ImmersionExtrinsicConnection
open SteklovLean.ImmersionPointwiseSecondFundamentalForm

theorem catenoidSecondRadial_gauss (a σ θ : ℝ) :
    catenoidSecondRadial a σ θ =
      Real.tanh σ • (a • catTangentσ σ θ) + (-a) • catenoidUnitNormal σ θ := by
  have hc := (Real.cosh_pos σ).ne'
  have hc2 : Real.cosh σ^2=Real.sinh σ^2+1 := by nlinarith [Real.cosh_sq_sub_sinh_sq σ]
  ext <;> simp [catenoidSecondRadial,catTangentσ,catenoidUnitNormal,
    Real.tanh_eq_sinh_div_cosh,Prod.smul_mk,smul_eq_mul] <;>
    field_simp <;> ring_nf <;> rw [hc2] <;> ring

theorem catenoidSecondMixed_gauss (a σ θ : ℝ) :
    catenoidSecondMixed a σ θ = Real.tanh σ • (a • catTangentθ σ θ) := by
  have hc := (Real.cosh_pos σ).ne'
  ext <;> simp [catenoidSecondMixed,catTangentθ,Real.tanh_eq_sinh_div_cosh,
    Prod.smul_mk,smul_eq_mul] <;> field_simp

theorem catenoidSecondAngular_gauss (a σ θ : ℝ) :
    catenoidSecondAngular a σ θ =
      (-Real.tanh σ) • (a • catTangentσ σ θ) + a • catenoidUnitNormal σ θ := by
  have hc := (Real.cosh_pos σ).ne'
  have hc2 : Real.cosh σ^2=Real.sinh σ^2+1 := by nlinarith [Real.cosh_sq_sub_sinh_sq σ]
  ext <;> simp [catenoidSecondAngular,catTangentσ,catenoidUnitNormal,
    Real.tanh_eq_sinh_div_cosh,Prod.smul_mk,smul_eq_mul] <;>
    field_simp <;> ring_nf <;> rw [hc2] <;> ring

theorem euclideanCatenoid_constantPushforward_gauss (a : ℝ) (p v w : ℝ × ℝ) :
    (v.1 • euclideanCatenoidRadialDifferential a p +
      v.2 • euclideanCatenoidAngularDifferential a p) w =
    euclideanCatenoidDifferential a p
      (Real.tanh p.1*(v.1*w.1-v.2*w.2),Real.tanh p.1*(v.1*w.2+v.2*w.1)) +
      (a*(v.2*w.2-v.1*w.1)) • euclideanCatenoidNormal p := by
  simp only [euclideanCatenoidRadialDifferential,euclideanCatenoidAngularDifferential,
    add_apply,smul_apply,ContinuousLinearMap.coprod_apply,
    ContinuousLinearMap.toSpanSingleton_apply]
  rw [catenoidSecondRadial_gauss,catenoidSecondMixed_gauss,catenoidSecondAngular_gauss]
  simp only [map_add,map_smul,euclideanCatenoidDifferential,
    ContinuousLinearMap.coprod_apply,ContinuousLinearMap.toSpanSingleton_apply,
    euclideanCatenoidRadial,euclideanCatenoidAngular,euclideanCatenoidNormal]
  module

/-- The native Levi-Civita derivative of every constant covering-coordinate field. -/
theorem euclideanCatenoidImmersion_inducedLeviConnection_const {a : ℝ} (ha : 0<a)
    (p v w : ℝ × ℝ) :
    inducedLeviConnection (euclideanCatenoidImmersion ha) (fun _ => v) p w =
      (Real.tanh p.1*(v.1*w.1-v.2*w.2),Real.tanh p.1*(v.1*w.2+v.2*w.1)) := by
  have hY := mdifferentiableAt_catenoidConstantSection p v
  have hPush := hasFDerivAt_catenoidConstantPushforward ha p v
  have hD : ambientPushforwardDifferential (euclideanCatenoidImmersion ha) (fun _ => v) p =
      v.1 • euclideanCatenoidRadialDifferential a p +
        v.2 • euclideanCatenoidAngularDifferential a p := by
    unfold ambientPushforwardDifferential mvfderiv
    simp only [mfderiv_eq_fderiv]
    exact hPush.fderiv
  have hII := secondFundamentalForm_apply_eq_pointwise_coe
    (euclideanCatenoidImmersion ha) p (fun _ => v) hY
    hPush.differentiableAt.mdifferentiableAt w
  rw [euclideanCatenoidImmersion_pointwiseSecondFundamentalForm] at hII
  have hG := ambientPushforwardDifferential_eq_inducedLevi_add_secondFundamentalForm
    (euclideanCatenoidImmersion ha) p (fun _ => v) hY w
  rw [hD,hII,euclideanCatenoidImmersion_ambientDifferential] at hG
  apply euclideanCatenoidDifferential_injective ha p
  exact add_right_cancel (hG.symm.trans (euclideanCatenoid_constantPushforward_gauss a p v w))


end Steklov.Realization.Analytic.Neck
