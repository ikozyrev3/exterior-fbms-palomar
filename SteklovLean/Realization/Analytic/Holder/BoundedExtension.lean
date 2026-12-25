module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.MetricSpace.Snowflaking

@[expose] public section

/-! Genuine bounded real Holder extension from arbitrary metric subsets.
Snowflaking and real Lipschitz extension preserve the Holder constant;
clipping preserves both the source values and the supremum bound. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
open Set
variable {X : Type*} [MetricSpace X]

theorem exists_bounded_holder_extension {α : ℝ≥0}
    (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (D : Set X) (f : X → ℝ)
    {A K : ℝ} (hA : 0≤A) (hK : 0≤K)
    (hv : ∀ x∈D, |f x|≤A)
    (hh : ∀ x∈D, ∀ y∈D, |f x-f y|≤K*dist x y^(α : ℝ)) :
    ∃ g : X → ℝ, (∀ x∈D, g x=f x) ∧ (∀ x, |g x|≤A) ∧
      (∀ x y, |g x-g y|≤K*dist x y^(α : ℝ)) := by
  let Y := Metric.Snowflaking X (α : ℝ) hα0 hα1
  letI : PseudoEMetricSpace Y := (inferInstance : PseudoMetricSpace Y).toPseudoEMetricSpace
  let F : Y → ℝ := fun x => f x.val
  let T : Set Y := {x | x.val∈D}
  have hf : LipschitzOnWith ⟨K,hK⟩ F T := by
    have hD : ∀ x∈T, ∀ y∈T, dist (F x) (F y)≤(K : ℝ)*dist x y := by
      intro x hx y hy
      change |f x.val-f y.val|≤K*dist x.val y.val^(α : ℝ)
      exact hh x.val hx y.val hy
    simpa only using! (lipschitzOnWith_iff_dist_le_mul.mpr hD)
  obtain ⟨G,hG,he⟩ := hf.extend_real
  let H : Y → ℝ := fun x => max (-A) (min (G x) A)
  have hH : LipschitzWith ⟨K,hK⟩ H := (hG.min_const A).const_max (-A)
  refine ⟨fun x => H (Metric.Snowflaking.toSnowflaking x),?_,?_,?_⟩
  · intro x hx
    have heq : G (Metric.Snowflaking.toSnowflaking x)=f x :=
      (he (show (Metric.Snowflaking.toSnowflaking x : Y)∈T from hx)).symm
    dsimp [H]
    rw [heq,min_eq_left (abs_le.mp (hv x hx)).2,max_eq_right (abs_le.mp (hv x hx)).1]
  · intro x
    apply abs_le.mpr
    constructor
    · exact le_max_left _ _
    · exact max_le (by linarith) (min_le_right _ _)
  · intro x y
    simpa only [Real.dist_eq,Metric.Snowflaking.dist_toSnowflaking_toSnowflaking] using!
      hH.dist_le_mul (Metric.Snowflaking.toSnowflaking x) (Metric.Snowflaking.toSnowflaking y)

end Steklov.Realization.Analytic.Holder
