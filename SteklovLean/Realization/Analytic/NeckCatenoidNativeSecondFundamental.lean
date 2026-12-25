module

public import SteklovLean.ImmersionPointwiseSecondFundamentalForm
public import SteklovLean.Realization.Analytic.NeckCatenoidGeometricJacobi
public import SteklovLean.Realization.Analytic.NeckCatenoidNativeGeometry
public import SteklovLean.Realization.Analytic.NeckEuclideanSecondFundamental

@[expose] public section

/-! The native second fundamental form of the actual covering-plane catenoid. -/
noncomputable section
open Manifold
open scoped ContDiff Manifold RealInnerProductSpace Bundle
namespace Steklov.Realization.Analytic.Neck
open SteklovLean.ImmersionCoordinates (Ambient3)
open SteklovLean.ImmersionInducedMetric SteklovLean.ImmersionNormalProjection
open SteklovLean.ImmersionGaussFormula SteklovLean.ImmersionPointwiseSecondFundamentalForm

def euclideanCatenoidRadialDifferential (a : ℝ) (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] Ambient3 :=
  (ContinuousLinearMap.toSpanSingleton ℝ
    (neckEuclideanCoordinates (catenoidSecondRadial a p.1 p.2))).coprod
  (ContinuousLinearMap.toSpanSingleton ℝ
    (neckEuclideanCoordinates (catenoidSecondMixed a p.1 p.2)))

def euclideanCatenoidAngularDifferential (a : ℝ) (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] Ambient3 :=
  (ContinuousLinearMap.toSpanSingleton ℝ
    (neckEuclideanCoordinates (catenoidSecondMixed a p.1 p.2))).coprod
  (ContinuousLinearMap.toSpanSingleton ℝ
    (neckEuclideanCoordinates (catenoidSecondAngular a p.1 p.2)))

theorem hasFDerivAt_euclideanCatenoidRadial (a : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (euclideanCatenoidRadial a) (euclideanCatenoidRadialDifferential a p) p := by
  have h := hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := p)
    (f := fun x y => euclideanCatenoidRadial a (x,y))
    (f₁ := fun x y => ContinuousLinearMap.toSpanSingleton ℝ
      (neckEuclideanCoordinates (catenoidSecondRadial a x y)))
    (f₂ := fun x y => ContinuousLinearMap.toSpanSingleton ℝ
      (neckEuclideanCoordinates (catenoidSecondMixed a x y)))
    (Filter.Eventually.of_forall (fun q => (hasDerivAt_euclideanCatenoidRadial_radial a q).hasFDerivAt))
    (Filter.Eventually.of_forall (fun q => (hasDerivAt_euclideanCatenoidRadial_angular a q).hasFDerivAt))
    ?_ ?_
  · simpa only [Function.uncurry_def] using! h.hasFDerivAt
  · apply (ContinuousLinearMap.toSpanSingletonLIE ℝ Ambient3).continuous.continuousAt.comp
    apply neckEuclideanCoordinates.continuous.continuousAt.comp
    unfold catenoidSecondRadial
    fun_prop
  · apply (ContinuousLinearMap.toSpanSingletonLIE ℝ Ambient3).continuous.continuousAt.comp
    apply neckEuclideanCoordinates.continuous.continuousAt.comp
    unfold catenoidSecondMixed
    fun_prop

theorem hasFDerivAt_euclideanCatenoidAngular (a : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (euclideanCatenoidAngular a) (euclideanCatenoidAngularDifferential a p) p := by
  have h := hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := p)
    (f := fun x y => euclideanCatenoidAngular a (x,y))
    (f₁ := fun x y => ContinuousLinearMap.toSpanSingleton ℝ
      (neckEuclideanCoordinates (catenoidSecondMixed a x y)))
    (f₂ := fun x y => ContinuousLinearMap.toSpanSingleton ℝ
      (neckEuclideanCoordinates (catenoidSecondAngular a x y)))
    (Filter.Eventually.of_forall (fun q => (hasDerivAt_euclideanCatenoidAngular_radial a q).hasFDerivAt))
    (Filter.Eventually.of_forall (fun q => (hasDerivAt_euclideanCatenoidAngular_angular a q).hasFDerivAt))
    ?_ ?_
  · simpa only [Function.uncurry_def] using! h.hasFDerivAt
  · apply (ContinuousLinearMap.toSpanSingletonLIE ℝ Ambient3).continuous.continuousAt.comp
    apply neckEuclideanCoordinates.continuous.continuousAt.comp
    unfold catenoidSecondMixed
    fun_prop
  · apply (ContinuousLinearMap.toSpanSingletonLIE ℝ Ambient3).continuous.continuousAt.comp
    apply neckEuclideanCoordinates.continuous.continuousAt.comp
    unfold catenoidSecondAngular
    fun_prop

theorem mdifferentiableAt_catenoidConstantSection (p v : ℝ × ℝ) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ)).tangent
      (fun q : ℝ × ℝ => (⟨q,v⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) p := by
  have h : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ)).tangent 1
      (fun q : ℝ × ℝ => (⟨q,v⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) p := by
    erw [Bundle.contMDiffAt_section]
    simpa only [mfld_simps] using
      (contMDiffAt_const : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) 1
        (fun _ : ℝ × ℝ => v) p)
  exact h.mdifferentiableAt (by norm_num)

theorem euclideanCatenoidImmersion_constant_pushforward {a : ℝ} (ha : 0<a)
    (v : ℝ × ℝ) :
    ambientPushforward (euclideanCatenoidImmersion ha) (fun _ => v) =
      fun q => v.1 • euclideanCatenoidRadial a q + v.2 • euclideanCatenoidAngular a q := by
  funext q
  unfold ambientPushforward
  rw [euclideanCatenoidImmersion_ambientDifferential]
  rfl

theorem hasFDerivAt_catenoidConstantPushforward {a : ℝ} (ha : 0<a)
    (p v : ℝ × ℝ) :
    HasFDerivAt (ambientPushforward (euclideanCatenoidImmersion ha) (fun _ => v))
      (v.1 • euclideanCatenoidRadialDifferential a p +
        v.2 • euclideanCatenoidAngularDifferential a p) p := by
  rw [euclideanCatenoidImmersion_constant_pushforward]
  exact ((hasFDerivAt_euclideanCatenoidRadial a p).const_smul v.1).add
    ((hasFDerivAt_euclideanCatenoidAngular a p).const_smul v.2)

theorem euclideanCatenoidImmersion_pointwiseSecondFundamentalForm {a : ℝ} (ha : 0<a)
    (p v w : ℝ × ℝ) :
    (pointwiseSecondFundamentalForm (euclideanCatenoidImmersion ha) p v w : Ambient3) =
      (a * (v.2*w.2-v.1*w.1)) • euclideanCatenoidNormal p := by
  have hPush := hasFDerivAt_catenoidConstantPushforward ha p v
  rw [← secondFundamentalForm_apply_eq_pointwise_coe
    (euclideanCatenoidImmersion ha) p (fun _ => v)
    (mdifferentiableAt_catenoidConstantSection p v)
    (by exact hPush.differentiableAt.mdifferentiableAt) w]
  unfold secondFundamentalForm ambientPushforwardDifferential mvfderiv
  simp only [mfderiv_eq_fderiv]
  rw [hPush.fderiv]
  rw [euclideanCatenoidImmersion_normalComponent]
  change euclideanCatenoidNormalProjection a p
    ((v.1 • euclideanCatenoidRadialDifferential a p +
      v.2 • euclideanCatenoidAngularDifferential a p) w) = _
  simp only [add_apply, smul_apply,
    euclideanCatenoidRadialDifferential, euclideanCatenoidAngularDifferential,
    ContinuousLinearMap.coprod_apply, ContinuousLinearMap.toSpanSingleton_apply,
    map_add, map_smul]
  rw [euclideanCatenoid_radial_second_normalProjection ha,
    euclideanCatenoid_mixed_second_normalProjection ha,
    euclideanCatenoid_angular_second_normalProjection ha]
  simp only [smul_zero, zero_add, add_zero, smul_smul, ← add_smul]
  congr 1
  ring

/-- The scalar second form obtained from the native normal-valued bilinear form,
using precisely the oriented unit normal of the pinned article. -/
def catenoidNativeScalarSecondFundamental {a : ℝ} (ha : 0<a) (p v w : ℝ × ℝ) : ℝ :=
  ⟪euclideanCatenoidNormal p,
    (pointwiseSecondFundamentalForm (euclideanCatenoidImmersion ha) p v w : Ambient3)⟫

theorem catenoidNativeScalarSecondFundamental_eq {a : ℝ} (ha : 0<a) (p v w : ℝ × ℝ) :
    catenoidNativeScalarSecondFundamental ha p v w = a * (v.2*w.2-v.1*w.1) := by
  unfold catenoidNativeScalarSecondFundamental
  rw [euclideanCatenoidImmersion_pointwiseSecondFundamentalForm, inner_smul_right,
    inner_euclideanCatenoidNormal_self]
  ring

theorem catenoidNativeScalarSecondFundamental_coefficients {a : ℝ} (ha : 0<a)
    (p : ℝ × ℝ) :
    (catenoidNativeScalarSecondFundamental ha p (1,0) (1,0),
      catenoidNativeScalarSecondFundamental ha p (1,0) (0,1),
      catenoidNativeScalarSecondFundamental ha p (0,1) (0,1)) =
      catenoidSecondFundamentalCoefficients a p.1 p.2 := by
  rw [catenoidSecondFundamentalCoefficients_eq]
  simp only [catenoidNativeScalarSecondFundamental_eq]
  ring_nf

/-- Squared scalar II norm, contracted with the inverse of the proved diagonal
native first fundamental form in the two covering coordinates. -/
def catenoidNativeSecondFundamentalNormSq {a : ℝ} (ha : 0<a) (p : ℝ × ℝ) : ℝ :=
  (scaledCatenoidMetricCoefficient a p.1)⁻¹^2 *
    ((catenoidNativeScalarSecondFundamental ha p (1,0) (1,0))^2 +
      2*(catenoidNativeScalarSecondFundamental ha p (1,0) (0,1))^2 +
      (catenoidNativeScalarSecondFundamental ha p (0,1) (0,1))^2)

theorem catenoidNativeSecondFundamentalNormSq_eq {a : ℝ} (ha : 0<a) (p : ℝ × ℝ) :
    catenoidNativeSecondFundamentalNormSq ha p = catenoidSecondFundamentalNormSq a p.1 p.2 := by
  unfold catenoidNativeSecondFundamentalNormSq catenoidSecondFundamentalNormSq
  rw [← catenoidNativeScalarSecondFundamental_coefficients ha p]

theorem catenoidNative_scaled_curvature_eq {a : ℝ} (ha : 0<a) (p : ℝ × ℝ) :
    (a*Real.cosh p.1)^2*catenoidNativeSecondFundamentalNormSq ha p = 2*neckPotential p.1 := by
  rw [catenoidNativeSecondFundamentalNormSq_eq]
  exact catenoid_scaled_curvature_eq ha p.1 p.2


end Steklov.Realization.Analytic.Neck
