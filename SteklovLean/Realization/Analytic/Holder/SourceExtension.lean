module

public import SteklovLean.Realization.Analytic.Holder.BoundedExtension
public import SteklovLean.Realization.Analytic.Holder.SourceHolderNorm

@[expose] public section

/-! Actual bounded Holder sources extend from arbitrary subsets, preserving
both the value supremum and the genuine Holder seminorm separately. -/
noncomputable section
open scoped NNReal BoundedContinuousFunction
namespace Steklov.Realization.Analytic.Holder
open Set
variable {X : Type*} [MetricSpace X]

theorem exists_subset_source_extension {α : ℝ≥0}
    (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (D : Set X) (f : Source D α) :
    ∃ q : Source X α, (∀ x : D, values q x.val=values f x) ∧
      ‖values q‖≤‖values f‖ ∧ ‖quotient q‖≤‖quotient f‖ := by
  classical
  let F : X → ℝ := fun x => if hx : x∈D then values f ⟨x,hx⟩ else 0
  have hv : ∀ x∈D, |F x|≤‖values f‖ := by
    intro x hx
    simpa only [F,dite_eq_left hx,Real.norm_eq_abs] using (values f).norm_coe_le_norm ⟨x,hx⟩
  have hh : ∀ x∈D, ∀ y∈D, |F x-F y|≤‖quotient f‖*dist x y^(α : ℝ) := by
    intro x hx y hy
    simpa only [F,dite_eq_left hx,dite_eq_left hy,Subtype.dist_eq,Real.dist_eq] using!
      (source_values_holderWith_quotient f).dist_le ⟨x,hx⟩ ⟨y,hy⟩
  obtain ⟨g,he,hv,hh⟩ := exists_bounded_holder_extension hα0 hα1 D F
    (norm_nonneg _) (norm_nonneg _) hv hh
  have hg : HolderWith ‖quotient f‖₊ α g := holderWith_of_real_bound g hh
  have hc : Continuous g := hg.continuous (by exact_mod_cast hα0)
  let gB : X →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup g hc ‖values f‖
    (fun x => by simpa only [Real.norm_eq_abs] using hv x)
  let q : Source X α := ofBounded gB ‖quotient f‖ hh
  refine ⟨q,?_,?_,?_⟩
  · intro x
    change g x.val=values f x
    simpa only [F,dite_eq_left x.property] using he x.val x.property
  · apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
    intro x
    exact hv x
  · exact norm_quotient_le_holderConstant q hg

def sourceScaledHolderNorm {α : ℝ≥0} (R : ℝ) (f : Source X α) : ℝ :=
  ‖values f‖+R^(α : ℝ)*(nnHolderNorm α (values f) : ℝ)

theorem sourceScaledHolderNorm_eq {α : ℝ≥0} (R : ℝ) (f : Source X α) :
    sourceScaledHolderNorm R f=‖values f‖+R^(α : ℝ)*‖quotient f‖ := by
  rw [sourceScaledHolderNorm,norm_quotient_eq_nnHolderNorm]


end Steklov.Realization.Analytic.Holder
