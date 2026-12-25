module

public import SteklovLean.Realization.Analytic.NeckEuclideanNormalProjection

@[expose] public section

/-! Actual second coordinate derivatives in Ambient3 and their genuine
orthogonal normal projections. This connects the scalar coefficient
calculation to Hilbert-space second fundamental projections. -/
noncomputable section
open scoped RealInnerProductSpace
namespace Steklov.Realization.Analytic.Neck
open SteklovLean.CatenoidHarmonicEndData (dot3)

theorem hasDerivAt_euclideanCatenoidRadial_radial (a : ℝ) (p : ℝ × ℝ) :
    HasDerivAt (fun t => euclideanCatenoidRadial a (t,p.2))
      (neckEuclideanCoordinates (catenoidSecondRadial a p.1 p.2)) p.1 := by
  have h := neckEuclideanCoordinates.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt p.1
    (hasDerivAt_catenoidTangent_radial a p.1 p.2)
  simpa only [Function.comp_def] using! h

theorem hasDerivAt_euclideanCatenoidRadial_angular (a : ℝ) (p : ℝ × ℝ) :
    HasDerivAt (fun t => euclideanCatenoidRadial a (p.1,t))
      (neckEuclideanCoordinates (catenoidSecondMixed a p.1 p.2)) p.2 := by
  have h := neckEuclideanCoordinates.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt p.2
    (hasDerivAt_catenoidTangent_mixed a p.1 p.2)
  simpa only [Function.comp_def] using! h

theorem hasDerivAt_euclideanCatenoidAngular_radial (a : ℝ) (p : ℝ × ℝ) :
    HasDerivAt (fun t => euclideanCatenoidAngular a (t,p.2))
      (neckEuclideanCoordinates (catenoidSecondMixed a p.1 p.2)) p.1 := by
  have h := neckEuclideanCoordinates.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt p.1
    (hasDerivAt_catenoidAngularTangent_radial a p.1 p.2)
  simpa only [Function.comp_def] using! h

theorem hasDerivAt_euclideanCatenoidAngular_angular (a : ℝ) (p : ℝ × ℝ) :
    HasDerivAt (fun t => euclideanCatenoidAngular a (p.1,t))
      (neckEuclideanCoordinates (catenoidSecondAngular a p.1 p.2)) p.2 := by
  have h := neckEuclideanCoordinates.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt p.2
    (hasDerivAt_catenoidTangent_angular a p.1 p.2)
  simpa only [Function.comp_def] using! h

theorem euclideanCatenoid_radial_second_normalProjection {a : ℝ} (ha : 0<a) (p : ℝ × ℝ) :
    euclideanCatenoidNormalProjection a p (neckEuclideanCoordinates (catenoidSecondRadial a p.1 p.2))=
      (-a) • euclideanCatenoidNormal p := by
  rw [euclideanCatenoidNormalProjection_apply ha]
  have h := congrArg (fun B : ℝ × ℝ × ℝ => B.1) (catenoidSecondFundamentalCoefficients_eq a p.1 p.2)
  have hi : ⟪euclideanCatenoidNormal p,neckEuclideanCoordinates (catenoidSecondRadial a p.1 p.2)⟫ = -a :=
    (inner_neckEuclideanCoordinates _ _).trans h
  rw [hi]

theorem euclideanCatenoid_mixed_second_normalProjection {a : ℝ} (ha : 0<a) (p : ℝ × ℝ) :
    euclideanCatenoidNormalProjection a p (neckEuclideanCoordinates (catenoidSecondMixed a p.1 p.2))=0 := by
  rw [euclideanCatenoidNormalProjection_apply ha]
  have h := congrArg (fun B : ℝ × ℝ × ℝ => B.2.1) (catenoidSecondFundamentalCoefficients_eq a p.1 p.2)
  have hi : ⟪euclideanCatenoidNormal p,neckEuclideanCoordinates (catenoidSecondMixed a p.1 p.2)⟫ = 0 :=
    (inner_neckEuclideanCoordinates _ _).trans h
  rw [hi,zero_smul]

theorem euclideanCatenoid_angular_second_normalProjection {a : ℝ} (ha : 0<a) (p : ℝ × ℝ) :
    euclideanCatenoidNormalProjection a p (neckEuclideanCoordinates (catenoidSecondAngular a p.1 p.2))=
      a • euclideanCatenoidNormal p := by
  rw [euclideanCatenoidNormalProjection_apply ha]
  have h := congrArg (fun B : ℝ × ℝ × ℝ => B.2.2) (catenoidSecondFundamentalCoefficients_eq a p.1 p.2)
  have hi : ⟪euclideanCatenoidNormal p,neckEuclideanCoordinates (catenoidSecondAngular a p.1 p.2)⟫ = a :=
    (inner_neckEuclideanCoordinates _ _).trans h
  rw [hi]

end Steklov.Realization.Analytic.Neck
