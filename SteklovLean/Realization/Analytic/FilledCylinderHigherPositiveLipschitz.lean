module

public import SteklovLean.Realization.Analytic.FilledCylinderPositiveAngularDerivative
public import SteklovLean.Realization.Analytic.FilledCylinderPositiveRadialBoundary
public import SteklovLean.Realization.Analytic.Holder.CircleDerivativeHolderLift

@[expose] public section

/-! Actual all-positive-c higher Green synthesis; criticality is explicit.
All unchanged functions retain their original definitions. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Set Holder Neck
local instance localInstance_150da1e7_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem filledCylinderRadialDerivativeSum_bound_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hc : 0<c) (hcritical : d=1-2*c^2) (hδ : 0≤δ) (hδ1 : δ≤1)
    (f : FilledCylinderSource a α) (p : FilledCylinder a) :
    |filledCylinderRadialDerivativeSum hα c d δ f p|≤∑' n, filledCylinderDerivativeMajorant f n :=
  tsum_of_norm_bounded (summable_filledCylinderDerivativeMajorant hα f).hasSum
    (fun n => filledCylinderRadialDerivativeTerm_bound_positive hα hc hcritical hδ hδ1 f n p)

theorem filledCylinderAngularDerivativeSum_bound_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hc : 0<c) (hcritical : d=1-2*c^2) (hδ : 0≤δ) (hδ1 : δ≤1)
    (f : FilledCylinderSource a α) (p : FilledCylinder a) :
    |filledCylinderAngularDerivativeSum hα c d δ f p|≤∑' n, filledCylinderDerivativeMajorant f n :=
  tsum_of_norm_bounded (summable_filledCylinderDerivativeMajorant hα f).hasSum
    (fun n => filledCylinderAngularDerivativeTerm_bound_positive hα hc hcritical hδ hδ1 f n p)

theorem hasDerivWithinAt_filledCylinderWeightedContinuation_positive {a c d δ t : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hc : 0<c) (hcritical : d=1-2*c^2) (hδ : 0≤δ) (hδ1 : δ≤1)
    (f : FilledCylinderSource a α) (θ : AddCircle (2*Real.pi)) (ht : a≤t) :
    HasDerivWithinAt (filledCylinderWeightedContinuation hα c d δ f θ)
      (filledCylinderRadialContinuation hα c d δ f θ t) (Ici a) t := by
  rcases ht.eq_or_lt with he | he
  · subst t
    exact hasDerivWithinAt_filledCylinderWeightedContinuation_boundary_positive hα hc hcritical hδ hδ1 f θ
  · exact (hasDerivAt_filledCylinderWeightedContinuation_positive hα hc hcritical hδ hδ1 f θ he).hasDerivWithinAt

theorem filledCylinderHigherWeightedSum_radial_lipschitz_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hc : 0<c) (hcritical : d=1-2*c^2) (hδ : 0≤δ) (hδ1 : δ≤1)
    (f : FilledCylinderSource a α) (s t : Ici a) (θ : AddCircle (2*Real.pi)) :
    |filledCylinderHigherWeightedSum hα c d δ f (t,θ)-filledCylinderHigherWeightedSum hα c d δ f (s,θ)|≤
      (∑' n, filledCylinderDerivativeMajorant f n)*dist t s := by
  have hb := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => hasDerivWithinAt_filledCylinderWeightedContinuation_positive hα hc hcritical hδ hδ1 f θ hx)
    (fun x hx => by
      rw [Real.norm_eq_abs,filledCylinderRadialContinuation_eq_trace hα f θ hx]
      exact filledCylinderRadialDerivativeSum_bound_positive hα hc hcritical hδ hδ1 f _)
    (convex_Ici a) s.property t.property
  have hs : halfLineRetraction a s.val=s := Subtype.ext (halfLineRetraction_eq s.property)
  have ht : halfLineRetraction a t.val=t := Subtype.ext (halfLineRetraction_eq t.property)
  simpa only [filledCylinderWeightedContinuation,hs,ht,Real.norm_eq_abs,Subtype.dist_eq,Real.dist_eq] using hb

theorem filledCylinderHigherWeightedSum_angular_lipschitz_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hc : 0<c) (hcritical : d=1-2*c^2) (hδ : 0≤δ) (hδ1 : δ≤1)
    (f : FilledCylinderSource a α) (t : Ici a) (θ φ : AddCircle (2*Real.pi)) :
    |filledCylinderHigherWeightedSum hα c d δ f (t,θ)-filledCylinderHigherWeightedSum hα c d δ f (t,φ)|≤
      (∑' n, filledCylinderDerivativeMajorant f n)*dist θ φ := by
  let F : C(AddCircle (2*Real.pi),ℝ) := ⟨fun θ => filledCylinderHigherWeightedSum hα c d δ f (t,θ),
    (continuous_filledCylinderHigherWeightedSum_positive hα hc hcritical hδ hδ1 f).comp (continuous_const.prodMk continuous_id)⟩
  let G : C(AddCircle (2*Real.pi),ℝ) := ⟨fun θ => filledCylinderAngularDerivativeSum hα c d δ f (t,θ),
    (continuous_filledCylinderAngularDerivativeSum_positive hα hc hcritical hδ hδ1 f).comp (continuous_const.prodMk continuous_id)⟩
  have hD : 0≤∑' n, filledCylinderDerivativeMajorant f n :=
    tsum_nonneg (fun n => by unfold filledCylinderDerivativeMajorant; positivity)
  have hG : ‖G‖≤∑' n, filledCylinderDerivativeMajorant f n := by
    apply (ContinuousMap.norm_le _ hD).mpr
    intro θ
    exact filledCylinderAngularDerivativeSum_bound_positive hα hc hcritical hδ hδ1 f (t,θ)
  exact (circleCMap_lipschitz_of_hasDerivAt F G
    (fun x => hasDerivAt_filledCylinderAngularSum_positive hα hc hcritical hδ hδ1 f t x) θ φ).trans
      (mul_le_mul_of_nonneg_right hG dist_nonneg)

theorem filledCylinderHigherWeightedSum_lipschitz_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hc : 0<c) (hcritical : d=1-2*c^2) (hδ : 0≤δ) (hδ1 : δ≤1)
    (f : FilledCylinderSource a α) (p z : FilledCylinder a) :
    |filledCylinderHigherWeightedSum hα c d δ f p-filledCylinderHigherWeightedSum hα c d δ f z|≤
      (2*∑' n, filledCylinderDerivativeMajorant f n)*dist p z := by
  have hD : 0≤∑' n, filledCylinderDerivativeMajorant f n :=
    tsum_nonneg (fun n => by unfold filledCylinderDerivativeMajorant; positivity)
  have hr := (filledCylinderHigherWeightedSum_radial_lipschitz_positive hα hc hcritical hδ hδ1 f z.1 p.1 p.2).trans
    (mul_le_mul_of_nonneg_left (show dist p.1 z.1≤dist p z from le_max_left _ _) hD)
  have ht := (filledCylinderHigherWeightedSum_angular_lipschitz_positive hα hc hcritical hδ hδ1 f z.1 p.2 z.2).trans
    (mul_le_mul_of_nonneg_left (show dist p.2 z.2≤dist p z from le_max_right _ _) hD)
  have h := abs_sub_le (filledCylinderHigherWeightedSum hα c d δ f p)
    (filledCylinderHigherWeightedSum hα c d δ f (z.1,p.2)) (filledCylinderHigherWeightedSum hα c d δ f z)
  nlinarith only [hr,ht,h]


end Steklov.Realization.Analytic
