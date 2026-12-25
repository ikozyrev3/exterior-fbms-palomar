module

public import Mathlib.Analysis.Real.Pi.Bounds
public import SteklovLean.Realization.Analytic.Holder.BoundedLipschitzLift
public import SteklovLean.Realization.Analytic.Holder.CircleDerivativeHolderLift
public import SteklovLean.Realization.Analytic.Holder.CircleIntegral
public import SteklovLean.Realization.Analytic.NeckAngularC0

@[expose] public section

/-! Genuine joint Holder control reconstructed from actual radial and angular integral identities. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set
local instance localInstance_e031fbac_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

theorem closedCylinder_lipschitz_of_integrals {S : ℝ} (hS : 0 ≤ S)
    (F G H : C(AngularCylinder S,ℝ))
    (hr : ∀ θ (s t : Icc (-S) S), F (t,θ)-F (s,θ) =
      ∫ r in s.val..t.val, G (projIcc (-S) S (by linarith) r,θ))
    (ha : ∀ (r : Icc (-S) S) (θ : ℝ),
      F (r,(θ : AddCircle (2*Real.pi)))-F (r,0) = circleLiftIntegralCLM θ (H.curry r))
    (p z : AngularCylinder S) : |F p-F z| ≤ (‖G‖+‖H‖)*dist p z := by
  have hb : |F p-F (z.1,p.2)| ≤ ‖G‖*|p.1.val-z.1.val| := by
    rw [hr p.2 z.1 p.1]
    simpa only [Real.norm_eq_abs] using! intervalIntegral.norm_integral_le_of_norm_le_const
      (fun r (_ : r ∈ uIoc z.1.val p.1.val) => G.norm_coe_le_norm (projIcc (-S) S (by linarith) r,p.2))
  have hn : ‖H.curry z.1‖ ≤ ‖H‖ := by
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro θ
    exact H.norm_coe_le_norm (z.1,θ)
  have hab := (circleCMap_lipschitz_of_hasDerivAt (F.curry z.1) (H.curry z.1)
    (fun θ => hasDerivAt_circle_of_integral (F.curry z.1) (H.curry z.1) (ha z.1) θ) p.2 z.2).trans
      (mul_le_mul_of_nonneg_right hn dist_nonneg)
  have hr' := hb.trans (mul_le_mul_of_nonneg_left (show |p.1.val-z.1.val| ≤ dist p z from le_max_left _ _) (norm_nonneg G))
  have ha' := hab.trans (mul_le_mul_of_nonneg_left (show dist p.2 z.2 ≤ dist p z from le_max_right _ _) (norm_nonneg H))
  change |F (z.1,p.2)-F z| ≤ ‖H‖*dist p z at ha'
  have ht := abs_sub_le (F p) (F (z.1,p.2)) (F z)
  nlinarith only [hr',ha',ht]

/-- A genuine Holder Source of the original function, reconstructed from its integral identities. -/
def closedCylinderHolderSourceOfIntegrals {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (hα1 : (α : ℝ) ≤ 1) (F G H : C(AngularCylinder S,ℝ))
    (hr : ∀ θ (s t : Icc (-S) S), F (t,θ)-F (s,θ) =
      ∫ r in s.val..t.val, G (projIcc (-S) S (by linarith) r,θ))
    (ha : ∀ (r : Icc (-S) S) (θ : ℝ),
      F (r,(θ : AddCircle (2*Real.pi)))-F (r,0) = circleLiftIntegralCLM θ (H.curry r)) : AngularSource S α :=
  boundedLipschitzHolderSource hα1 F ‖F‖ (‖G‖+‖H‖)
    (fun p => by simpa only [Real.norm_eq_abs] using! F.norm_coe_le_norm p)
    (by positivity) (closedCylinder_lipschitz_of_integrals hS F G H hr ha)

theorem norm_closedCylinderHolderSourceOfIntegrals_le {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (hα1 : (α : ℝ) ≤ 1) (F G H : C(AngularCylinder S,ℝ))
    (hr : ∀ θ (s t : Icc (-S) S), F (t,θ)-F (s,θ) =
      ∫ r in s.val..t.val, G (projIcc (-S) S (by linarith) r,θ))
    (ha : ∀ (r : Icc (-S) S) (θ : ℝ),
      F (r,(θ : AddCircle (2*Real.pi)))-F (r,0) = circleLiftIntegralCLM θ (H.curry r)) :
    ‖closedCylinderHolderSourceOfIntegrals hS hα1 F G H hr ha‖ ≤ max (2*‖F‖) (‖G‖+‖H‖) :=
  norm_boundedLipschitzHolderSource_le hα1 F ‖F‖ (‖G‖+‖H‖) (norm_nonneg _) _ _ _

end Steklov.Realization.Analytic.Neck
