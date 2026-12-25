module

public import SteklovLean.Realization.Analytic.NeckEuclideanCoordinates
public import SteklovLean.Realization.Analytic.NeckPhysicalSurfaceMetric

@[expose] public section

/-! The actual Frechet differential in the general Euclidean ambient
carrier, its induced metric and injectivity at every catenoid point. -/
noncomputable section
open scoped RealInnerProductSpace
namespace Steklov.Realization.Analytic.Neck
open SteklovLean.ImmersionCoordinates (Ambient3)
open SteklovLean.CatenoidHarmonicEndData (catTangentσ catTangentθ)

theorem continuous_euclideanCatenoidRadial (a : ℝ) : Continuous (euclideanCatenoidRadial a) := by
  apply neckEuclideanCoordinates.continuous.comp
  unfold catTangentσ
  fun_prop

theorem continuous_euclideanCatenoidAngular (a : ℝ) : Continuous (euclideanCatenoidAngular a) := by
  apply neckEuclideanCoordinates.continuous.comp
  unfold catTangentθ
  fun_prop

theorem hasDerivAt_euclideanCatenoid_radial (a : ℝ) (p : ℝ × ℝ) :
    HasDerivAt (fun t => euclideanCatenoid a (t,p.2)) (euclideanCatenoidRadial a p) p.1 := by
  have h := neckEuclideanCoordinates.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt p.1
    (hasDerivAt_scaledCatenoidImmersion_radial a p.1 p.2)
  simpa only [Function.comp_def] using! h

theorem hasDerivAt_euclideanCatenoid_angular (a : ℝ) (p : ℝ × ℝ) :
    HasDerivAt (fun t => euclideanCatenoid a (p.1,t)) (euclideanCatenoidAngular a p) p.2 := by
  have h := neckEuclideanCoordinates.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt p.2
    (hasDerivAt_scaledCatenoidImmersion_angular a p.1 p.2)
  simpa only [Function.comp_def] using! h

def euclideanCatenoidDifferential (a : ℝ) (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] Ambient3 :=
  (ContinuousLinearMap.toSpanSingleton ℝ (euclideanCatenoidRadial a p)).coprod
    (ContinuousLinearMap.toSpanSingleton ℝ (euclideanCatenoidAngular a p))

theorem hasStrictFDerivAt_euclideanCatenoid (a : ℝ) (p : ℝ × ℝ) :
    HasStrictFDerivAt (euclideanCatenoid a) (euclideanCatenoidDifferential a p) p := by
  have h := hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := p)
    (f := fun x y => euclideanCatenoid a (x,y))
    (f₁ := fun x y => ContinuousLinearMap.toSpanSingleton ℝ (euclideanCatenoidRadial a (x,y)))
    (f₂ := fun x y => ContinuousLinearMap.toSpanSingleton ℝ (euclideanCatenoidAngular a (x,y)))
    (Filter.Eventually.of_forall (fun q => (hasDerivAt_euclideanCatenoid_radial a q).hasFDerivAt))
    (Filter.Eventually.of_forall (fun q => (hasDerivAt_euclideanCatenoid_angular a q).hasFDerivAt))
    ((ContinuousLinearMap.toSpanSingletonLIE ℝ Ambient3).continuous.continuousAt.comp
      (continuous_euclideanCatenoidRadial a).continuousAt)
    ((ContinuousLinearMap.toSpanSingletonLIE ℝ Ambient3).continuous.continuousAt.comp
      (continuous_euclideanCatenoidAngular a).continuousAt)
  simpa only [Function.uncurry_def] using! h

theorem euclideanCatenoidDifferential_energy (a : ℝ) (p v : ℝ × ℝ) :
    ⟪euclideanCatenoidDifferential a p v,euclideanCatenoidDifferential a p v⟫=
      scaledCatenoidMetricCoefficient a p.1*(v.1^2+v.2^2) := by
  have he : euclideanCatenoidDifferential a p v=neckEuclideanCoordinates
      (v.1 • (a • catTangentσ p.1 p.2)+v.2 • (a • catTangentθ p.1 p.2)) := by
    change v.1 • neckEuclideanCoordinates (a • catTangentσ p.1 p.2)+
      v.2 • neckEuclideanCoordinates (a • catTangentθ p.1 p.2)=_
    simp only [map_add,map_smul]
  rw [he,inner_neckEuclideanCoordinates,dot3_linear_combination_sq]
  have h := scaledCatenoid_first_fundamental_form a p.1 p.2
  dsimp only at h
  rw [h.1,h.2.1,h.2.2]
  ring

theorem euclideanCatenoidDifferential_eq_zero {a : ℝ} (ha : 0<a) (p v : ℝ × ℝ)
    (hv : euclideanCatenoidDifferential a p v=0) : v=0 := by
  have h := euclideanCatenoidDifferential_energy a p v
  rw [hv,inner_zero_left] at h
  have hs : v.1^2+v.2^2=0 := (mul_eq_zero.mp h.symm).resolve_left (scaledCatenoidMetricCoefficient_pos ha _).ne'
  apply Prod.ext <;> change _ = (0 : ℝ) <;> nlinarith [sq_nonneg v.1,sq_nonneg v.2]

theorem euclideanCatenoidDifferential_injective {a : ℝ} (ha : 0<a) (p : ℝ × ℝ) :
    Function.Injective (euclideanCatenoidDifferential a p) := by
  intro v w h
  have hz : euclideanCatenoidDifferential a p (v-w)=0 := by rw [map_sub,h,sub_self]
  exact sub_eq_zero.mp (euclideanCatenoidDifferential_eq_zero ha p (v-w) hz)

theorem inner_euclideanCatenoidNormal_differential (a : ℝ) (p v : ℝ × ℝ) :
    ⟪euclideanCatenoidNormal p,euclideanCatenoidDifferential a p v⟫=0 := by
  change ⟪euclideanCatenoidNormal p,v.1 • euclideanCatenoidRadial a p+v.2 • euclideanCatenoidAngular a p⟫=0
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,
    inner_euclideanCatenoidNormal_radial,inner_euclideanCatenoidNormal_angular]
  ring

end Steklov.Realization.Analytic.Neck
