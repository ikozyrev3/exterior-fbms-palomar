module

public import SteklovLean.Realization.Analytic.NeckHigherMixedRadialHolder

@[expose] public section

/-! Closed radial and joint Holder estimates for the actual mixed Hessian. -/
noncomputable section
open scoped NNReal BoundedContinuousFunction
namespace Steklov.Realization.Analytic.Neck
open Holder Set
local instance localInstance_10646f7a_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

theorem higherMixedContinuousCylinderField_radial_holder {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : AngularSource S α)
    (s t : Icc (-S) S) (θ : AddCircle (2*Real.pi)) :
    |higherMixedContinuousCylinderField hS hα0 hα1 q (t,θ)-higherMixedContinuousCylinderField hS hα0 hα1 q (s,θ)| ≤
      (2*(higherMixedCircleHolderConstant α*‖q‖)+‖higherClosedRadialHessianSource hS hα0 hα1 q‖)*
        |t.val-s.val|^(α : ℝ) := by
  obtain ⟨θ,rfl⟩ := QuotientAddGroup.mk_surjective θ
  let F : ℝ → ℝ := fun r => higherMixedContinuousCylinderField hS hα0 hα1 q
    (projIcc (-S) S (by linarith) r,(θ : AddCircle (2*Real.pi)))
  have hF : Continuous F :=
    (higherMixedContinuousCylinderField hS hα0 hα1 q).continuous.comp
      (continuous_projIcc.prodMk continuous_const)
  have hi (r : ℝ) (hr : r ∈ Ioo (-S) S) :
      F r = higherInteriorMixedLift hS hα0 hα1.le q (r,θ) := by
    dsimp only [F,higherMixedContinuousCylinderField]
    have hv := higherMixedCircleHolderSource_value_interior hS hα0 hα1 q
      (projIcc (-S) S (by linarith) r) (by simpa only [projIcc_of_mem _ ⟨hr.1.le,hr.2.le⟩] using hr)
      (θ : AddCircle (2*Real.pi))
    simpa only [projIcc_of_mem _ ⟨hr.1.le,hr.2.le⟩,higherInteriorMixedLift] using! hv
  have hb : ∀ p ∈ Ioo (-S) S ×ˢ Ioo (-S) S,
      |F p.2-F p.1| ≤
        (2*(higherMixedCircleHolderConstant α*‖q‖)+‖higherClosedRadialHessianSource hS hα0 hα1 q‖)*
          |p.2-p.1|^(α : ℝ) := by
    intro p hp
    rw [hi p.2 hp.2,hi p.1 hp.1]
    exact higherInteriorMixedLift_radial_holder hS hα0 hα1 q hp.1 hp.2 θ
  have hc : Continuous (fun p : ℝ × ℝ => |F p.2-F p.1|) :=
    ((hF.comp continuous_snd).sub (hF.comp continuous_fst)).abs
  have hd : Continuous (fun p : ℝ × ℝ =>
      (2*(higherMixedCircleHolderConstant α*‖q‖)+‖higherClosedRadialHessianSource hS hα0 hα1 q‖)*
        |p.2-p.1|^(α : ℝ)) :=
    continuous_const.mul ((Real.continuous_rpow_const α.property).comp
      ((continuous_snd.sub continuous_fst).abs))
  have hm : (s.val,t.val) ∈ closure (Ioo (-S) S ×ˢ Ioo (-S) S) := by
    rw [closure_prod_eq,closure_Ioo (show -S ≠ S by linarith)]
    exact ⟨s.property,t.property⟩
  have h := le_on_closure hb hc.continuousOn hd.continuousOn hm
  simpa only [F,projIcc_of_mem _ s.property,projIcc_of_mem _ t.property] using h

theorem higherMixedContinuousCylinderField_joint_holder {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : AngularSource S α)
    (p z : AngularCylinder S) :
    |higherMixedContinuousCylinderField hS hα0 hα1 q p-higherMixedContinuousCylinderField hS hα0 hα1 q z| ≤
      (3*(higherMixedCircleHolderConstant α*‖q‖)+‖higherClosedRadialHessianSource hS hα0 hα1 q‖)*
        dist p z^(α : ℝ) := by
  let M := higherMixedContinuousCylinderField hS hα0 hα1 q
  have hC : 0 ≤ higherMixedCircleHolderConstant α*‖q‖ :=
    (norm_nonneg _).trans (norm_higherMixedCircleHolderSource_le hS hα0 hα1 q p.1)
  have hr := higherMixedContinuousCylinderField_radial_holder hS hα0 hα1 q z.1 p.1 p.2
  have ha := higherMixedContinuousCylinderField_angular_holder hS hα0 hα1 q z.1 p.2 z.2
  have hrd : |p.1.val-z.1.val| ≤ dist p z := by
    change dist p.1 z.1 ≤ dist p z
    exact le_max_left _ _
  have had : dist p.2 z.2 ≤ dist p z := le_max_right _ _
  have hr' := hr.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (abs_nonneg _) hrd α.property) (by positivity))
  have ha' := ha.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow dist_nonneg had α.property) hC)
  calc
    |M p-M z| = |(M p-M (z.1,p.2))+(M (z.1,p.2)-M z)| := by congr 1; ring
    _ ≤ |M p-M (z.1,p.2)|+|M (z.1,p.2)-M z| := abs_add_le _ _
    _ ≤ (2*(higherMixedCircleHolderConstant α*‖q‖)+‖higherClosedRadialHessianSource hS hα0 hα1 q‖)*
          dist p z^(α : ℝ)+(higherMixedCircleHolderConstant α*‖q‖)*dist p z^(α : ℝ) := add_le_add hr' ha'
    _ = _ := by ring

/-- Actual closed mixed Hessian with its proved full Holder difference quotient. -/
def higherClosedMixedHessianSource {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : AngularSource S α) : AngularSource S α :=
  ofBounded (BoundedContinuousFunction.mkOfCompact (higherMixedContinuousCylinderField hS hα0 hα1 q))
    (3*(higherMixedCircleHolderConstant α*‖q‖)+‖higherClosedRadialHessianSource hS hα0 hα1 q‖)
    (higherMixedContinuousCylinderField_joint_holder hS hα0 hα1 q)


theorem norm_higherClosedMixedHessianSource_le {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : AngularSource S α) :
    ‖higherClosedMixedHessianSource hS hα0 hα1 q‖ ≤
      3*(higherMixedCircleHolderConstant α*‖q‖)+‖higherClosedRadialHessianSource hS hα0 hα1 q‖ := by
  have hC : 0 ≤ higherMixedCircleHolderConstant α*‖q‖ :=
    (norm_nonneg _).trans (norm_higherMixedCircleHolderSource_le hS hα0 hα1 q ⟨0,by linarith,by linarith⟩)
  have hC' : 0 ≤ 3*(higherMixedCircleHolderConstant α*‖q‖)+‖higherClosedRadialHessianSource hS hα0 hα1 q‖ := by positivity
  apply (norm_ofBounded_le _ hC' (higherMixedContinuousCylinderField_joint_holder hS hα0 hα1 q)).trans
  apply max_le _ le_rfl
  have hb : ‖BoundedContinuousFunction.mkOfCompact (higherMixedContinuousCylinderField hS hα0 hα1 q)‖ ≤
      higherMixedCircleHolderConstant α*‖q‖ := by
    exact (BoundedContinuousFunction.norm_le hC).mpr (fun p =>
      (abs_values_le_norm (higherMixedCircleHolderSource hS hα0 hα1 q p.1) p.2).trans
        (norm_higherMixedCircleHolderSource_le hS hα0 hα1 q p.1))
  linarith [norm_nonneg (higherClosedRadialHessianSource hS hα0 hα1 q)]


def higherMixedJointHolderConstant (α : ℝ≥0) : ℝ :=
  3*higherMixedCircleHolderConstant α+
    (max (globalPoissonDefectBound α) (globalPoissonJointHolderConstant α)+
      4*poissonJointHolderConstant α*(max (globalPoissonDefectBound α) (globalPoissonJointHolderConstant α)+1))*
      (14+8*max (2*higherAngularC0Constant) (2*higherAngularRadialC1Constant α))

theorem norm_higherClosedMixedHessianSource_uniform_le {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : AngularSource S α) :
    ‖higherClosedMixedHessianSource hS hα0 hα1 q‖ ≤ higherMixedJointHolderConstant α*‖q‖ := by
  have hr := norm_higherClosedRadialHessianSource_le hS hα0 hα1 q
  calc
    _ ≤ _ := norm_higherClosedMixedHessianSource_le hS hα0 hα1 q
    _ ≤ 3*(higherMixedCircleHolderConstant α*‖q‖)+
        ((max (globalPoissonDefectBound α) (globalPoissonJointHolderConstant α)+
          4*poissonJointHolderConstant α*(max (globalPoissonDefectBound α) (globalPoissonJointHolderConstant α)+1))*
          (14+8*max (2*higherAngularC0Constant) (2*higherAngularRadialC1Constant α)))*‖q‖ := add_le_add le_rfl hr
    _ = _ := by unfold higherMixedJointHolderConstant; ring

theorem higherClosedMixedHessianSource_value_interior {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : AngularSource S α) (p : AngularCylinder S)
    (hp : p.1.val ∈ Ioo (-S) S) :
    values (higherClosedMixedHessianSource hS hα0 hα1 q) p =
      globalFlatInteriorMixedContribution S (higherInteriorGlobalFlatSource hS hα0 hα1.le q) p.1.val p.2 :=
  higherMixedCircleHolderSource_value_interior hS hα0 hα1 q p.1 hp p.2

end Steklov.Realization.Analytic.Neck
