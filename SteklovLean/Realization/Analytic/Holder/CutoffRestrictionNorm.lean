module

public import SteklovLean.Realization.Analytic.Holder.NonexpandingSourcePullback
public import SteklovLean.Realization.Analytic.Holder.SourceExtension
public import SteklovLean.Realization.Analytic.Holder.SourceProduct

@[expose] public section

/-! A supported product is controlled by the genuine restriction norm,
using the proved same-exponent Holder extension on arbitrary subsets. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
variable {X : Type*} [MetricSpace X]

def sourceRestriction {α : ℝ≥0} (D : Set X) (f : Source X α) : Source D α :=
  nonexpandingSourcePullback ⟨Subtype.val,continuous_subtype_val⟩
    (LipschitzWith.of_dist_le_mul (fun x y => by simp only [Subtype.dist_eq,NNReal.coe_one,one_mul]; exact le_rfl)) f

theorem sourceRestriction_values {α : ℝ≥0} (D : Set X) (f : Source X α) (x : D) :
    values (sourceRestriction D f) x=values f x.val := rfl

theorem norm_sourceProduct_le_restriction {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1)
    (D : Set X) (χ f : Source X α) (hχ : ∀ x, x∉D → values χ x=0) :
    ‖sourceProduct χ f‖≤2*‖χ‖*‖sourceRestriction D f‖ := by
  obtain ⟨g,he,hv,hq⟩ := exists_subset_source_extension hα hα1 D (sourceRestriction D f)
  have hn : ‖g‖≤‖sourceRestriction D f‖ := by
    rw [norm_source_eq,norm_source_eq]
    exact max_le_max hv hq
  have hprod : sourceProduct χ f=sourceProduct χ g := by
    apply source_ext
    intro x
    simp only [sourceProduct_values]
    by_cases hx : x∈D
    · have h := he ⟨x,hx⟩
      change values g x=values f x at h
      rw [h]
    · rw [hχ x hx,zero_mul,zero_mul]
  rw [hprod]
  exact (norm_sourceProduct_le _ _).trans (mul_le_mul_of_nonneg_left hn (by positivity))


end Steklov.Realization.Analytic.Holder
