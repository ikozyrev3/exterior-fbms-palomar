module

public import SteklovLean.Realization.Analytic.RadialLocalGlobalHolder

@[expose] public section

/-! A compatible uniformly bounded family on all admissible radial scales
produces one genuine Source on the whole closed radial band. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Set

theorem exists_annular_source_family_gluing {S : Set ℂ} {R L M : ℝ}
    (hR : 0<R) (hRL : R≤L) (hM : 0≤M) {α : ℝ≥0} (hα : 0<(α : ℝ))
    (u : ∀ s : Icc R L, Source {z : ℂ // z∈S ∧ s.val≤‖z‖ ∧ ‖z‖≤2*s.val} α)
    (hn : ∀ s, ‖u s‖≤M)
    (hc : ∀ s t x y, x.val=y.val → values (u s) x=values (u t) y) :
    ∃ q : Source {z : ℂ // z∈S ∧ R≤‖z‖ ∧ ‖z‖≤2*L} α,
      (∀ s x, values q ⟨x.val,x.property.1,s.property.1.trans x.property.2.1,
          x.property.2.2.trans (mul_le_mul_of_nonneg_left s.property.2 (by norm_num))⟩=values (u s) x) ∧
      ‖q‖≤max M (max M (2*M/R^(α : ℝ))) := by
  classical
  let D := {z : ℂ | z∈S ∧ R≤‖z‖ ∧ ‖z‖≤2*L}
  have scale_mem (z : ℂ) (hz : z∈D) : max R (‖z‖/2)∈Icc R L :=
    ⟨le_max_left _ _,max_le hRL (by linarith [hz.2.2])⟩
  have point_mem (z : ℂ) (hz : z∈D) :
      z∈{z : ℂ | z∈S ∧ max R (‖z‖/2)≤‖z‖ ∧ ‖z‖≤2*max R (‖z‖/2)} := by
    refine ⟨hz.1,max_le hz.2.1 (by linarith [norm_nonneg z]),?_⟩
    have h := le_max_right R (‖z‖/2)
    linarith
  let F : ℂ → ℝ := fun z => if hz : z∈D then
    values (u ⟨max R (‖z‖/2),scale_mem z hz⟩) ⟨z,point_mem z hz⟩ else 0
  have exact_value (s : Icc R L)
      (x : {z : ℂ // z∈S ∧ s.val≤‖z‖ ∧ ‖z‖≤2*s.val}) : F x.val=values (u s) x := by
    have hx : x.val∈D := ⟨x.property.1,s.property.1.trans x.property.2.1,
      x.property.2.2.trans (mul_le_mul_of_nonneg_left s.property.2 (by norm_num))⟩
    simp only [F,dite_eq_left hx]
    exact hc _ _ _ _ rfl
  have hv : ∀ x∈S, R≤‖x‖ → ‖x‖≤2*L → |F x|≤M := by
    intro x hx hx0 hx1
    have hxD : x∈D := ⟨hx,hx0,hx1⟩
    rw [exact_value ⟨max R (‖x‖/2),scale_mem x hxD⟩ ⟨x,point_mem x hxD⟩]
    exact (abs_values_le_norm _ _).trans (hn _)
  have hl : ∀ s, R≤s → s≤L → ∀ x∈S, s≤‖x‖ → ‖x‖≤2*s →
      ∀ y∈S, s≤‖y‖ → ‖y‖≤2*s → |F x-F y|≤M*dist x y^(α : ℝ) := by
    intro s hs0 hs1 x hx hx0 hx1 y hy hy0 hy1
    rw [exact_value ⟨s,hs0,hs1⟩ ⟨x,hx,hx0,hx1⟩,
      exact_value ⟨s,hs0,hs1⟩ ⟨y,hy,hy0,hy1⟩]
    exact (values_holder_bound _ _ _).trans
      (mul_le_mul_of_nonneg_right (hn _) (Real.rpow_nonneg dist_nonneg _))
  obtain ⟨q,hq,hqn⟩ := exists_radial_local_global_source hR hRL hM hM hα F hv hl
  refine ⟨q,?_,hqn⟩
  intro s x
  exact (hq _).trans (exact_value s x)

end Steklov.Realization.Analytic
