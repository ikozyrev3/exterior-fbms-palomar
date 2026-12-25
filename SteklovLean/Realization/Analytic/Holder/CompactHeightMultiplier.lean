module

public import Mathlib.Topology.MetricSpace.Snowflaking
public import SteklovLean.Realization.Analytic.Holder.BoundedLipschitzLift

@[expose] public section

/-! Actual C1 multipliers on a compact height interval give complete
Holder multipliers after clipping height. No uniform constant is asserted. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder

theorem exists_compactHeightMultiplier {X : Type*} [MetricSpace X] {α : ℝ≥0}
    (hα1 : (α : ℝ)≤1) (H : ℝ→ℝ) (hH : ContDiff ℝ 1 H) {a u : ℝ} (hau : a≤u)
    (φ : C(X,ℝ)) (hφ : LipschitzWith 1 φ) (ha : ∀ x, a≤φ x) :
    ∃ w : Source X α, ∀ x, values w x=H (min (φ x) u) := by
  obtain ⟨M,hM⟩ := (isCompact_Icc : IsCompact (Set.Icc a u)).exists_bound_of_continuousOn hH.continuous.continuousOn
  obtain ⟨L,hL⟩ := (isCompact_Icc : IsCompact (Set.Icc a u)).exists_bound_of_continuousOn hH.continuous_deriv_one.continuousOn
  have hmem (x : X) : min (φ x) u∈Set.Icc a u := ⟨le_min (ha x) hau,min_le_right _ _⟩
  let F : C(X,ℝ) := ⟨fun x ↦ H (min (φ x) u),hH.continuous.comp (φ.continuous.min continuous_const)⟩
  have hb (x : X) : |F x|≤max 0 M := (hM _ (hmem x)).trans (le_max_right _ _)
  have hl (x y : X) : |F x-F y|≤max 0 L*dist x y := by
    have he : |H (min (φ x) u)-H (min (φ y) u)|≤
        max 0 L*‖min (φ x) u-min (φ y) u‖ := by
      apply Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun t (_ : t∈Set.Icc a u) ↦ (hH.differentiable one_ne_zero t).hasDerivAt.hasDerivWithinAt)
        (fun t ht ↦ (hL t ht).trans (le_max_right _ _)) (convex_Icc a u) (hmem y) (hmem x)
    have hm : |min (φ x) u-min (φ y) u|≤dist x y := by
      have h := abs_min_sub_min_le_max (φ x) u (φ y) u
      have hd := hφ.dist_le_mul x y
      simp only [sub_self,abs_zero,max_eq_left (abs_nonneg (φ x-φ y))] at h
      simpa only [NNReal.coe_one,one_mul,Real.dist_eq] using h.trans hd
    exact he.trans (mul_le_mul_of_nonneg_left hm (le_max_left _ _))
  exact ⟨boundedLipschitzHolderSource hα1 F (max 0 M) (max 0 L) hb (le_max_left _ _) hl,fun _ ↦ rfl⟩

end Steklov.Realization.Analytic.Holder
