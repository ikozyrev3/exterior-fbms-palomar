module

public import SteklovLean.ImmersionNormalProjection
public import SteklovLean.Realization.Analytic.NeckCatenoidSmoothChart
public import SteklovLean.Realization.Analytic.NeckEuclideanNormalProjection

@[expose] public section

/-! Exact adapters from the concrete covering-plane catenoid to the native
immersion differential and Hilbert-space normal projection. -/
noncomputable section
open Manifold
open scoped ContDiff Manifold RealInnerProductSpace
namespace Steklov.Realization.Analytic.Neck
open SteklovLean.ImmersionCoordinates (Ambient3)

theorem euclideanCatenoidImmersion_ambientDifferential {a : ℝ} (ha : 0<a) (p : ℝ × ℝ) :
    SteklovLean.ImmersionInducedMetric.ambientDifferential (euclideanCatenoidImmersion ha) p =
      euclideanCatenoidDifferential a p := by
  unfold SteklovLean.ImmersionInducedMetric.ambientDifferential mvfderiv
  simp only [mfderiv_eq_fderiv]
  exact (hasStrictFDerivAt_euclideanCatenoid a p).hasFDerivAt.fderiv

theorem euclideanCatenoidImmersion_tangentImage {a : ℝ} (ha : 0<a) (p : ℝ × ℝ) :
    SteklovLean.ImmersionNormalProjection.tangentImage (euclideanCatenoidImmersion ha) p =
      euclideanCatenoidTangentImage a p := by
  unfold SteklovLean.ImmersionNormalProjection.tangentImage euclideanCatenoidTangentImage
  rw [euclideanCatenoidImmersion_ambientDifferential]
  rfl

theorem euclideanCatenoidImmersion_normalComponent {a : ℝ} (ha : 0<a) (p : ℝ × ℝ) :
    SteklovLean.ImmersionNormalProjection.normalComponent (euclideanCatenoidImmersion ha) p =
      euclideanCatenoidNormalProjection a p := by
  exact congrArg (fun K : Submodule ℝ Ambient3 => K.orthogonal.starProjection)
    (euclideanCatenoidImmersion_tangentImage ha p)


theorem euclideanCatenoidImmersion_firstFundamentalForm {a : ℝ} (ha : 0<a)
    (p v w : ℝ × ℝ) :
    SteklovLean.ImmersionInducedMetric.firstFundamentalForm (euclideanCatenoidImmersion ha) p v w =
      scaledCatenoidMetricCoefficient a p.1 * (v.1*w.1+v.2*w.2) := by
  unfold SteklovLean.ImmersionInducedMetric.firstFundamentalForm
  rw [euclideanCatenoidImmersion_ambientDifferential]
  have hv := euclideanCatenoidDifferential_energy a p v
  have hw := euclideanCatenoidDifferential_energy a p w
  have hs := euclideanCatenoidDifferential_energy a p (v+w)
  simp only [map_add, inner_add_left, inner_add_right, Prod.fst_add, Prod.snd_add] at hs
  have hc := real_inner_comm (euclideanCatenoidDifferential a p w)
    (euclideanCatenoidDifferential a p v)
  linear_combination (hs - hv - hw + hc) / 2

end Steklov.Realization.Analytic.Neck
