module

public import Mathlib.Topology.MetricSpace.Snowflaking
public import SteklovLean.Realization.Analytic.Holder.BoundedLipschitzLift

@[expose] public section

/-! A compact-height Holder multiplier with an explicit norm constant. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder

theorem exists_compactHeightMultiplier_norm_bound {X : Type*} [MetricSpace X] {α : ℝ≥0}
    (hα1 : (α : ℝ)≤1) (H : ℝ→ℝ) (hH : ContDiff ℝ 1 H) {a u M L : ℝ} (hau : a≤u)
    (hM0 : 0≤M) (hL0 : 0≤L)
    (hM : ∀ t∈Set.Icc a u, |H t|≤M) (hL : ∀ t∈Set.Icc a u, |deriv H t|≤L)
    (φ : C(X,ℝ)) (hφ : LipschitzWith 1 φ) (ha : ∀ x, a≤φ x) :
    ∃ w : Source X α, (∀ x, values w x=H (min (φ x) u)) ∧ ‖w‖≤max (2*M) L := by
  have hmem (x : X) : min (φ x) u∈Set.Icc a u := ⟨le_min (ha x) hau,min_le_right _ _⟩
  let F : C(X,ℝ) := ⟨fun x ↦ H (min (φ x) u),hH.continuous.comp (φ.continuous.min continuous_const)⟩
  have hb (x : X) : |F x|≤M := hM _ (hmem x)
  have hl (x y : X) : |F x-F y|≤L*dist x y := by
    have he : |H (min (φ x) u)-H (min (φ y) u)|≤
        L*‖min (φ x) u-min (φ y) u‖ := by
      apply Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun t (_ : t∈Set.Icc a u) ↦ (hH.differentiable one_ne_zero t).hasDerivAt.hasDerivWithinAt)
        (fun t ht ↦ hL t ht) (convex_Icc a u) (hmem y) (hmem x)
    have hm : |min (φ x) u-min (φ y) u|≤dist x y := by
      have h := abs_min_sub_min_le_max (φ x) u (φ y) u
      have hd := hφ.dist_le_mul x y
      simp only [sub_self,abs_zero,max_eq_left (abs_nonneg (φ x-φ y))] at h
      simpa only [NNReal.coe_one,one_mul,Real.dist_eq] using h.trans hd
    exact he.trans (mul_le_mul_of_nonneg_left hm hL0)
  refine ⟨boundedLipschitzHolderSource hα1 F M L hb hL0 hl,fun _ => rfl,?_⟩
  exact norm_boundedLipschitzHolderSource_le hα1 F M L hM0 hb hL0 hl

end Steklov.Realization.Analytic.Holder
