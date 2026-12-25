module

public import SteklovLean.Realization.Analytic.Holder.BoundedLipschitzLift
public import SteklovLean.Realization.Analytic.Holder.CircleDerivativeHolderLift
public import SteklovLean.Realization.Analytic.NeckAngularTangentialDerivative
public import SteklovLean.Realization.Analytic.NeckWeakTestClosure

@[expose] public section

/-! Joint same-exponent Hölder source representative of the original higher height. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set
local instance localInstance_9f6d232b_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem higherAngularRadialC1Constant_nonneg (α : ℝ≥0) : 0 ≤ higherAngularRadialC1Constant α := by
  unfold higherAngularRadialC1Constant
  positivity

theorem higherAngularTerm_radial_lipschitz {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (q : AngularSource S α) (n : ℕ) (θ : AddCircle (2 * Real.pi)) (s t : Icc (-S) S) :
    |higherAngularTerm (show 0 ≤ S by linarith) q n (t,θ) - higherAngularTerm (show 0 ≤ S by linarith) q n (s,θ)| ≤
      higherAngularDerivativeMajorant q n * |t.val-s.val| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (hasDerivAt_higherAngularRadialTerm (show 0 ≤ S by linarith) q n θ ⟨x,hx⟩).differentiableAt)
    (fun x hx => (show ‖deriv (higherAngularRadialTerm (show 0 ≤ S by linarith) q n θ) x‖ ≤ higherAngularDerivativeMajorant q n from by
      rw [(hasDerivAt_higherAngularRadialTerm (show 0 ≤ S by linarith) q n θ ⟨x,hx⟩).deriv]
      exact higherAngularRadialDerivativeTerm_bound hS q n (⟨x,hx⟩,θ)))
    (convex_Icc (-S) S) s.property t.property
  simpa only [Real.norm_eq_abs,higherAngularRadialTerm,higherAngularTerm] using! h

theorem higherAngularSum_radial_lipschitz {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (q : AngularSource S α) (θ : AddCircle (2 * Real.pi))
    (s t : Icc (-S) S) :
    |higherAngularSum (show 0 ≤ S by linarith) q (t,θ) - higherAngularSum (show 0 ≤ S by linarith) q (s,θ)| ≤
      higherAngularRadialC1Constant α * ‖q‖ * |t.val-s.val| := by
  have hs := summable_higherAngularTerm (show 0 < S by linarith) q (s,θ)
  have ht := summable_higherAngularTerm (show 0 < S by linarith) q (t,θ)
  have hbterm (n : ℕ) : ‖higherAngularTerm (show 0 ≤ S by linarith) q n (t,θ) -
      higherAngularTerm (show 0 ≤ S by linarith) q n (s,θ)‖ ≤ higherAngularDerivativeMajorant q n * |t.val-s.val| := by
    simpa only [Real.norm_eq_abs] using higherAngularTerm_radial_lipschitz hS q n θ s t
  have hb := tsum_of_norm_bounded
    ((summable_higherAngularDerivativeMajorant hα0 q).mul_right |t.val-s.val|).hasSum hbterm
  rw [tsum_mul_right,tsum_higherAngularDerivativeMajorant] at hb
  change |(∑' n, higherAngularTerm (show 0 ≤ S by linarith) q n (t,θ)) -
    (∑' n, higherAngularTerm (show 0 ≤ S by linarith) q n (s,θ))| ≤ _
  rw [← ht.tsum_sub hs]
  exact hb

theorem higherAngularSum_angular_lipschitz {S : ℝ} (hS : 0 < S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (q : AngularSource S α) (t : Icc (-S) S)
    (θ φ : AddCircle (2 * Real.pi)) :
    |higherAngularSum hS.le q (t,θ) - higherAngularSum hS.le q (t,φ)| ≤
      higherAngularRadialC1Constant α * ‖q‖ * dist θ φ := by
  let F : C(AddCircle (2 * Real.pi),ℝ) :=
    ⟨fun θ => higherAngularSum hS.le q (t,θ), (continuous_higherAngularSum hS q).comp (continuous_const.prodMk continuous_id)⟩
  let G : C(AddCircle (2 * Real.pi),ℝ) :=
    ⟨fun θ => higherAngularTangentialDerivativeSum hS.le q (t,θ),
      (continuous_higherAngularTangentialDerivativeSum hS hα0 q).comp (continuous_const.prodMk continuous_id)⟩
  have hn : ‖G‖ ≤ higherAngularRadialC1Constant α * ‖q‖ := by
    apply (ContinuousMap.norm_le _ (mul_nonneg (higherAngularRadialC1Constant_nonneg α) (norm_nonneg q))).mpr
    intro θ
    exact higherAngularTangentialDerivativeSum_uniform_bound hS hα0 q (t,θ)
  exact (circleCMap_lipschitz_of_hasDerivAt F G
    (hasDerivAt_higherAngularTangentialSum hS hα0 q t) θ φ).trans
    (mul_le_mul_of_nonneg_right hn dist_nonneg)

theorem higherAngularSum_joint_lipschitz {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (q : AngularSource S α) (p r : AngularCylinder S) :
    |higherAngularSum (show 0 ≤ S by linarith) q p - higherAngularSum (show 0 ≤ S by linarith) q r| ≤
      (2 * higherAngularRadialC1Constant α * ‖q‖) * dist p r := by
  have h0 := higherAngularSum_radial_lipschitz hS hα0 q p.2 r.1 p.1
  have h1 := higherAngularSum_angular_lipschitz (show 0 < S by linarith) hα0 q r.1 p.2 r.2
  have hd0 : |p.1.val-r.1.val| ≤ dist p r := le_max_left _ _
  have hd1 : dist p.2 r.2 ≤ dist p r := le_max_right _ _
  have hM := mul_nonneg (higherAngularRadialC1Constant_nonneg α) (norm_nonneg q)
  have h0' := h0.trans (mul_le_mul_of_nonneg_left hd0 hM)
  have h1' := h1.trans (mul_le_mul_of_nonneg_left hd1 hM)
  have ht := abs_sub_le (higherAngularSum (show 0 ≤ S by linarith) q p)
    (higherAngularSum (show 0 ≤ S by linarith) q (r.1,p.2)) (higherAngularSum (show 0 ≤ S by linarith) q r)
  nlinarith only [ht,h0',h1']

def higherAngularHeightSource {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (q : AngularSource S α) : Source (AngularCylinder S) α :=
  boundedLipschitzHolderSource hα1 (higherAngularHeightMap (show 0 < S by linarith) q)
    (higherAngularC0Constant * ‖q‖) (2 * higherAngularRadialC1Constant α * ‖q‖)
    (higherAngularSum_uniform_bound (show 0 < S by linarith) q)
    (by positivity [higherAngularRadialC1Constant_nonneg α]) (higherAngularSum_joint_lipschitz hS hα0 q)

@[simp] theorem higherAngularHeightSource_values {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (q : AngularSource S α) (p : AngularCylinder S) :
    values (higherAngularHeightSource hS hα0 hα1 q) p = higherAngularSum (show 0 ≤ S by linarith) q p := rfl

theorem norm_higherAngularHeightSource_le {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (q : AngularSource S α) :
    ‖higherAngularHeightSource hS hα0 hα1 q‖ ≤
      max (2 * higherAngularC0Constant) (2 * higherAngularRadialC1Constant α) * ‖q‖ := by
  apply (norm_boundedLipschitzHolderSource_le hα1 _ _ _
    (mul_nonneg higherAngularC0Constant_nonneg (norm_nonneg q)) _
    (by positivity [higherAngularRadialC1Constant_nonneg α]) _).trans_eq
  rw [max_mul_of_nonneg _ _ (norm_nonneg q)]
  congr 1; ring

end Steklov.Realization.Analytic.Neck
